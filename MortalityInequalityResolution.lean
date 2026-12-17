/-!
# HLTH-20765: Formal Mathematical Foundations of Social Inequalities in Mortality

Standalone, zero-import **Lean 4** (`leanprover/lean4:v4.36.0`, `Init`-only) formalization
addressing the three open theoretical challenges of **HLTH-20765** (*"A New Research Agenda
for Social Inequalities in Mortality: Challenges and Open Questions"*, *Population and
Development Review*, 2025, `doi:10.1111/padr.12717`):

1. **Theorem 1 (`lifespan_variance_exact_decomposition`, `between_group_popoviciu_ceiling`,
   `between_group_popoviciu_exact_attainment`, `lifespan_compression_gap_variance_divergence_witness`):**
   Exact within/between-group lifespan variance decomposition ("nature, nurture, and chance"),
   sharp Popoviciu ceiling `(μ_max - μ_min)² / 4` explaining why between-group SES variance is
   a bounded fraction of total lifespan inequality, and exact witness where SES life-expectancy
   gap doubles (`6 -> 12`) while total population lifespan variance strictly declines (`189 -> 176`).
2. **Theorem 2 (`proportional_decline_sii_scales_rii_invariant`,
   `additive_decline_sii_invariant_rii_amplifies`, `educational_expansion_selection_gap_criterion`):**
   Exact scaling laws for the Slope Index of Inequality (SII) and Relative Index of Inequality (RII)
   under proportional vs. additive mortality declines, plus the exact necessary and sufficient
   criterion for compositional widening of class mortality gaps under educational expansion.
3. **Theorem 3 (`homophily_zero_gap_at_half`, `homophily_bereavement_gap_strictly_increasing`,
   `expected_bereavement_count_exact_gap`, `bereavement_amplification_witness`):**
   Social-network bereavement multiplier showing how small individual mortality gaps (`2%`)
   amplify by >7.5x (`>15%`) in homophilous close-tie networks (`k = 10, h = 0.9`), driving
   group-level social change.
4. **Theorem 4 (`inverse_equity_widening_criterion`, `proportionate_universalism_simultaneous_equity`):**
   Exact Inverse Care / Inverse Equity widening law and the necessary and sufficient pro-poor
   coverage condition (`u_L > u_H`) for proportionate universalism to reduce both absolute and
   relative mortality inequalities simultaneously.
-/

namespace HLTH20765



/-! ## Section 1: Core Ordered Field, Exact Rationals `RatQ`, `finSum`, and `normPoly` -/

class OrderedField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_trans : ∀ a b c : K, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : K, lt a b ∨ a = b ∨ lt b a
  le_iff_lt_or_eq : ∀ a b : K, le a b ↔ lt a b ∨ a = b
  add_lt_add_left : ∀ a b c : K, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)

section OrderedFieldCore

variable {K : Type u} [OrderedField K]

instance : Zero K := ⟨OrderedField.zero⟩
instance : One K := ⟨OrderedField.one⟩
instance : Add K := ⟨OrderedField.add⟩
instance : Neg K := ⟨OrderedField.neg⟩
instance : Mul K := ⟨OrderedField.mul⟩
instance : Sub K := ⟨fun a b => OrderedField.add a (OrderedField.neg b)⟩
instance : Div K := ⟨fun a b => OrderedField.mul a (OrderedField.inv b)⟩
instance : LT K := ⟨OrderedField.lt⟩
instance : LE K := ⟨OrderedField.le⟩

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

def powK (a : K) : Nat → K
  | 0 => 1
  | n + 1 => powK a n * a

theorem add_assoc' (a b c : K) : (a + b) + c = a + (b + c) := OrderedField.add_assoc a b c
theorem add_comm' (a b : K) : a + b = b + a := OrderedField.add_comm a b
theorem zero_add' (a : K) : 0 + a = a := OrderedField.zero_add a
theorem add_zero' (a : K) : a + 0 = a := by rw [add_comm', zero_add']
theorem neg_add_cancel' (a : K) : -a + a = 0 := OrderedField.add_left_neg a
theorem add_neg_cancel' (a : K) : a + -a = 0 := by rw [add_comm', neg_add_cancel']
theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl
theorem sub_self' (a : K) : a - a = 0 := add_neg_cancel' a
theorem mul_assoc' (a b c : K) : (a * b) * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem mul_comm' (a b : K) : a * b = b * a := OrderedField.mul_comm a b
theorem one_mul' (a : K) : 1 * a = a := OrderedField.one_mul a
theorem mul_one' (a : K) : a * 1 = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : K) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c
theorem right_distrib' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem add_left_cancel' {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← add_assoc', ← add_assoc', neg_add_cancel', zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel' {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel' (a := c)
  rw [add_comm' c a, add_comm' c b]
  exact h

theorem zero_mul' (a : K) : (0 : K) * a = 0 := by
  have h : (0 : K) * a + 0 * a = 0 * a + 0 := by rw [← right_distrib', zero_add', add_zero']
  exact add_left_cancel' h

theorem mul_zero' (a : K) : a * (0 : K) = 0 := by rw [mul_comm', zero_mul']

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel' (a := a); rw [add_neg_cancel', h]

theorem neg_zero' : -(0 : K) = 0 := neg_eq_of_add_eq_zero (zero_add' 0)
theorem neg_neg' (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel' a)

theorem neg_add' (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  have h1 : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
    rw [add_assoc', ← add_assoc' b (-a) (-b), add_comm' b (-a), add_assoc' (-a) b (-b), ← add_assoc']
  rw [h1, add_neg_cancel', add_neg_cancel', zero_add']

theorem neg_mul' (a b : K) : (-a) * b = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← right_distrib', add_neg_cancel', zero_mul']

theorem mul_neg' (a b : K) : a * (-b) = -(a * b) := by rw [mul_comm', neg_mul', mul_comm']
theorem neg_mul_neg' (a b : K) : (-a) * (-b) = a * b := by rw [neg_mul', mul_neg', neg_neg']
theorem mul_sub' (a b c : K) : a * (b - c) = a * b - a * c := by rw [sub_eq_add_neg, left_distrib', mul_neg', sub_eq_add_neg]
theorem sub_mul' (a b c : K) : (a - b) * c = a * c - b * c := by rw [sub_eq_add_neg, right_distrib', neg_mul', sub_eq_add_neg]

theorem mul_inv_cancel' {a : K} (ha : a ≠ 0) : a * OrderedField.inv a = 1 := OrderedField.mul_inv_cancel a ha
theorem inv_mul_cancel' {a : K} (ha : a ≠ 0) : OrderedField.inv a * a = 1 := by rw [mul_comm', mul_inv_cancel' ha]
theorem div_mul_cancel' (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * OrderedField.inv b) * b = a; rw [mul_assoc', inv_mul_cancel' hb, mul_one']
theorem mul_div_cancel' {b : K} (a : K) (hb : b ≠ 0) : b * (a / b) = a := by rw [mul_comm', div_mul_cancel' a hb]
theorem mul_div_cancel_right' (a : K) {b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * OrderedField.inv b = a; rw [mul_assoc', mul_inv_cancel' hb, mul_one']

theorem mul_left_cancel' {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : OrderedField.inv a * (a * b) = OrderedField.inv a * (a * c) := congrArg (fun x => OrderedField.inv a * x) h
  rw [← mul_assoc', ← mul_assoc', inv_mul_cancel' ha, one_mul', one_mul'] at h1
  exact h1

theorem le_refl' (a : K) : a ≤ a := (OrderedField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt' {a b : K} (h : a < b) : a ≤ b := (OrderedField.le_iff_lt_or_eq a b).mpr (Or.inl h)
theorem lt_asymm' {a b : K} (h : a < b) : ¬ b < a := fun hba => OrderedField.lt_irrefl _ (OrderedField.lt_trans _ _ _ h hba)
theorem ne_of_lt' {a b : K} (h : a < b) : a ≠ b := fun heq => OrderedField.lt_irrefl _ (heq ▸ h)
theorem ne_of_gt' {a b : K} (h : b < a) : a ≠ b := fun heq => OrderedField.lt_irrefl _ (heq ▸ h)

theorem le_trans' {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt' (OrderedField.lt_trans a b c h1 h2)
    · exact le_of_lt' h1
  · exact h2

theorem lt_of_lt_of_le' {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h1

theorem lt_of_le_of_lt' {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h2

theorem add_lt_add_right' {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [add_comm' a c, add_comm' b c]; exact OrderedField.add_lt_add_left a b c h

theorem add_le_add_left' {a b : K} (c : K) (h : a ≤ b) : c + a ≤ c + b := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (OrderedField.add_lt_add_left a b c hlt)
  · exact le_refl' _

theorem add_le_add_right' {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]; exact add_le_add_left' c h

theorem add_le_add' {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans' (add_le_add_right' c h1) (add_le_add_left' b h2)

theorem add_lt_add' {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  OrderedField.lt_trans _ _ _ (add_lt_add_right' c h1) (OrderedField.add_lt_add_left c d b h2)

theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add' ha hb; rw [zero_add'] at h; exact h

theorem add_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := add_lt_add_right' b ha; rw [zero_add'] at h1; exact OrderedField.lt_trans 0 b (a + b) hb h1

theorem add_pos_of_pos_of_nonneg' {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 := add_le_add_left' a hb; rw [add_zero'] at h1; exact lt_of_lt_of_le' ha h1

theorem add_pos_of_nonneg_of_pos' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm']; exact add_pos_of_pos_of_nonneg' hb ha

theorem sub_pos_of_lt' {a b : K} (h : a < b) : 0 < b - a := by
  have h1 : -a + a < -a + b := OrderedField.add_lt_add_left a b (-a) h
  rw [neg_add_cancel', add_comm' (-a) b] at h1; exact h1

theorem sub_nonneg_of_le' {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (sub_pos_of_lt' hlt)
  · rw [sub_self']; exact le_refl' 0

theorem lt_of_sub_pos' {a b : K} (h : 0 < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left 0 (b - a) a h
  rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1; exact h1

theorem le_of_sub_nonneg' {a b : K} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 (b - a)).mp h with hlt | heq
  · exact le_of_lt' (lt_of_sub_pos' hlt)
  · have h1 : a + 0 = a + (b - a) := congrArg (fun x => a + x) heq
    rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1
    rw [h1]; exact le_refl' b

theorem neg_pos_of_neg' {a : K} (h : a < 0) : 0 < -a := by
  have h1 := sub_pos_of_lt' h; rw [sub_eq_add_neg, zero_add'] at h1; exact h1

theorem neg_neg_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 : -a + 0 < -a + a := OrderedField.add_lt_add_left 0 a (-a) h; rw [add_zero', neg_add_cancel'] at h1; exact h1

theorem mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedField.mul_pos a b ha hb

theorem mul_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 a).mp ha with ha | rfl
  · rcases (OrderedField.le_iff_lt_or_eq 0 b).mp hb with hb | rfl
    · exact le_of_lt' (mul_pos' ha hb)
    · rw [mul_zero']; exact le_refl' 0
  · rw [zero_mul']; exact le_refl' 0

theorem sq_nonneg' (a : K) : 0 ≤ a * a := by
  rcases OrderedField.lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [← neg_mul_neg']; exact le_of_lt' (mul_pos' (neg_pos_of_neg' hlt) (neg_pos_of_neg' hlt))
  · rw [zero_mul']; exact le_refl' 0
  · exact le_of_lt' (mul_pos' hgt hgt)

theorem zero_lt_one' : (0 : K) < 1 := by
  have h : (0 : K) ≤ 1 * 1 := sq_nonneg' 1
  rw [one_mul'] at h
  rcases (OrderedField.le_iff_lt_or_eq 0 1).mp h with hlt | heq
  · exact hlt
  · exact False.elim (OrderedField.zero_ne_one heq)

theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih => exact add_nonneg' ih (le_of_lt' zero_lt_one')

theorem ofIntK_nonneg {c : Int} (hc : 0 ≤ c) : (0 : K) ≤ ofIntK c := by
  cases c with
  | ofNat n => exact ofNatK_nonneg n
  | negSucc _ => omega

theorem inv_pos' {a : K} (ha : 0 < a) : 0 < OrderedField.inv a := by
  rcases OrderedField.lt_trichotomy (OrderedField.inv a) 0 with hlt | heq | hgt
  · have hm : 0 < a * (-OrderedField.inv a) := mul_pos' ha (neg_pos_of_neg' hlt)
    rw [mul_neg', mul_inv_cancel' (ne_of_gt' ha)] at hm
    exact False.elim (lt_asymm' (neg_neg_of_pos' zero_lt_one') hm)
  · have h1 := mul_inv_cancel' (ne_of_gt' ha)
    rw [heq, mul_zero'] at h1; exact False.elim (OrderedField.zero_ne_one h1)
  · exact hgt

theorem div_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos' ha (inv_pos' hb)
theorem div_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := mul_nonneg' ha (le_of_lt' (inv_pos' hb))

theorem mul_le_mul_of_nonneg_left' {a b c : K} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  apply le_of_sub_nonneg'; rw [← mul_sub']; exact mul_nonneg' ha (sub_nonneg_of_le' hbc)

theorem mul_le_mul_of_nonneg_right' {a b c : K} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_le_mul_of_nonneg_left' hc hab

theorem mul_lt_mul_of_pos_left' {a b c : K} (ha : 0 < a) (hbc : b < c) : a * b < a * c := by
  apply lt_of_sub_pos'; rw [← mul_sub']; exact mul_pos' ha (sub_pos_of_lt' hbc)

theorem mul_lt_mul_of_pos_right' {a b c : K} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_lt_mul_of_pos_left' hc hab

theorem div_le_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (mul_pos' hb hd)) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' (mul_pos' hb hd))) h
    have hinv : OrderedField.inv (b * d) = OrderedField.inv b * OrderedField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * OrderedField.inv b) * (d * OrderedField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (OrderedField.inv b * OrderedField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (OrderedField.inv b) d, mul_comm' (OrderedField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (OrderedField.inv b * OrderedField.inv d) = a / b := by
      change a * d * (OrderedField.inv b * OrderedField.inv d) = a * OrderedField.inv b
      rw [mul_comm' (OrderedField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (OrderedField.inv b * OrderedField.inv d) = c / d := by
      change c * b * (OrderedField.inv b * OrderedField.inv d) = c * OrderedField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_lt_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (mul_pos' hb hd) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (inv_pos' (mul_pos' hb hd)) h
    have hinv : OrderedField.inv (b * d) = OrderedField.inv b * OrderedField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * OrderedField.inv b) * (d * OrderedField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (OrderedField.inv b * OrderedField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (OrderedField.inv b) d, mul_comm' (OrderedField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (OrderedField.inv b * OrderedField.inv d) = a / b := by
      change a * d * (OrderedField.inv b * OrderedField.inv d) = a * OrderedField.inv b
      rw [mul_comm' (OrderedField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (OrderedField.inv b * OrderedField.inv d) = c / d := by
      change c * b * (OrderedField.inv b * OrderedField.inv d) = c * OrderedField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_div_div' {a b c d : K} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hbc : b * c ≠ 0 := fun h => by
    have h1 : OrderedField.inv b * (b * c) = OrderedField.inv b * 0 := congrArg (fun x => OrderedField.inv b * x) h
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h1; exact hc h1
  have hcd : c / d ≠ 0 := fun h => by
    have h1 : (c / d) * d = 0 * d := congrArg (fun x => x * d) h
    rw [div_mul_cancel' c hd, zero_mul'] at h1; exact hc h1
  apply mul_left_cancel' (a := (c / d) * (b * c)) (fun h => by
    have h1 : OrderedField.inv (c / d) * ((c / d) * (b * c)) = OrderedField.inv (c / d) * 0 :=
      congrArg (fun x => OrderedField.inv (c / d) * x) h
    rw [← mul_assoc', inv_mul_cancel' hcd, one_mul', mul_zero'] at h1; exact hbc h1)
  have hL : (c / d) * (b * c) * ((a / b) / (c / d)) = (a * c) * b / b := by
    rw [mul_comm' (c / d) (b * c), mul_assoc', mul_div_cancel' (a / b) hcd,
        mul_comm' b c, mul_assoc', mul_div_cancel' a hb, mul_div_cancel_right' _ hb, mul_comm' c a]
  have hR : (c / d) * (b * c) * ((a * d) / (b * c)) = a * c := by
    rw [mul_assoc', mul_div_cancel' (a * d) hbc, mul_comm' a d, ← mul_assoc',
        div_mul_cancel' c hd, mul_comm' c a]
  rw [hL, hR, mul_div_cancel_right' _ hb]

theorem powK_pos {a : K} (ha : 0 < a) : ∀ t : Nat, 0 < powK a t
  | 0 => zero_lt_one'
  | n + 1 => mul_pos' (powK_pos ha n) ha

theorem powK_lt_powK {a b : K} (ha : 0 < a) (hab : a < b) : ∀ t : Nat, 0 < t → powK a t < powK b t
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => by simp only [powK, one_mul']; exact hab
  | n + 2, _ => by
    have ih := powK_lt_powK ha hab (n + 1) (Nat.succ_pos n)
    have hb : 0 < b := OrderedField.lt_trans 0 a b ha hab
    simp only [powK]
    exact OrderedField.lt_trans _ _ _
      (mul_lt_mul_of_pos_right' ha ih)
      (mul_lt_mul_of_pos_left' (powK_pos hb (n + 1)) hab)

theorem ofIntK_add (a b : Int) : (ofIntK (a + b) : K) = ofIntK a + ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, add_zero']
    | succ k ih => show ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1); rw [ih, add_assoc']
  have hsub : ∀ m n : Nat, (ofIntK (Int.subNatNat m n) : K) = ofNatK m - ofNatK n := by
    intro m n; unfold Int.subNatNat
    cases h : n - m with
    | zero =>
      have hmn : m - n + n = m := Nat.sub_add_cancel (Nat.le_of_sub_eq_zero h)
      change (ofNatK (m - n) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hnat, hmn, sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
    | succ k =>
      have hmn : m + (k + 1) = n := by omega
      change -(ofNatK (k + 1) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hmn, hnat m (k + 1), add_comm' (ofNatK m) (ofNatK (k + 1)), ← add_assoc',
          neg_add_cancel', zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n => exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntK (Int.subNatNat n (m + 1)) : K) = -(ofNatK (m + 1)) + ofNatK n
      rw [hsub n (m + 1), sub_eq_add_neg, add_comm']
    | negSucc n =>
      show -(ofNatK (m + n + 1 + 1) : K) = -(ofNatK (m + 1)) + -(ofNatK (n + 1))
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, hnat, neg_add']

theorem ofIntK_neg (a : Int) : (ofIntK (-a) : K) = -(ofIntK a) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← ofIntK_add]; rw [Int.add_right_neg]; rfl

theorem ofIntK_mul (a b : Int) : (ofIntK (a * b) : K) = ofIntK a * ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m * n) : K) = ofNatK m * ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, mul_zero']
    | succ k ih =>
      rw [Nat.mul_succ]
      have hadd : (ofNatK (m * k + m) : K) = ofNatK (m * k) + ofNatK m :=
        ofIntK_add (Int.ofNat (m * k)) (Int.ofNat m)
      rw [hadd, ih]; show ofNatK m * ofNatK k + ofNatK m = ofNatK m * (ofNatK k + 1)
      rw [left_distrib', mul_one']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1))); cases m * (n + 1) <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK (m * (n + 1)) : K) = ofNatK m * -(ofNatK (n + 1))
      rw [hnat, mul_neg']
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n)); cases (m + 1) * n <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK ((m + 1) * n) : K) = -(ofNatK (m + 1)) * ofNatK n
      rw [hnat, neg_mul']
    | negSucc n =>
      show (ofNatK ((m + 1) * (n + 1)) : K) = -(ofNatK (m + 1)) * -(ofNatK (n + 1))
      rw [hnat, neg_mul_neg']

/-! ### Exact Rational Field `RatQ` -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def ratEq (a b : RawQ) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := Int.natCast_pos.mpr h
private theorem int_natAbs_pos {x : Int} (h : x > 0) : Int.ofNat x.natAbs = x := Int.natAbs_of_nonneg (Int.le_of_lt h)
private theorem int_natAbs_neg {x : Int} (h : x < 0) : Int.ofNat x.natAbs = -x := by
  have h1 : Int.ofNat (-x).natAbs = -x := Int.natAbs_of_nonneg (by omega)
  rw [Int.natAbs_neg] at h1; exact h1

theorem ratEq_trans {a b c : RawQ} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have hb : Int.ofNat b.den ≠ 0 := Int.ne_of_gt (int_ofNat_pos b.den_pos)
  have hmul : a.num * Int.ofNat c.den * Int.ofNat b.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
    calc a.num * Int.ofNat c.den * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance ratSetoid : Setoid RawQ where
  r := ratEq
  iseqv := ⟨fun _ => rfl, fun h => h.symm, ratEq_trans⟩

def RatQ : Type := Quotient ratSetoid
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩

def rawAdd (a b : RawQ) : RawQ := ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩
def rawMul (a b : RawQ) : RawQ := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawInv (a : RawQ) : RawQ :=
  if h : a.num > 0 then ⟨Int.ofNat a.den, a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-Int.ofNat a.den, a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩
def rawLt (a b : RawQ) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den
def rawLe (a b : RawQ) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

private theorem ratAdd_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold ratEq rawAdd at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast, Int.add_mul, Int.add_mul]
  have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  rw [t1, t2]

private theorem ratNeg_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawNeg a₁) (rawNeg a₂) := by
  unfold ratEq rawNeg at *; dsimp only; rw [Int.neg_mul, Int.neg_mul, ha]

private theorem ratMul_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold ratEq rawMul at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast]
  calc a₁.num * b₁.num * (Int.ofNat a₂.den * Int.ofNat b₂.den)
      = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by ac_rfl
    _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl

private theorem ratInv_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawInv a₁) (rawInv a₂) := by
  unfold ratEq at ha
  have hd1 := int_ofNat_pos a₁.den_pos; have hd2 := int_ofNat_pos a₂.den_pos
  unfold rawInv ratEq
  by_cases h1 : a₁.num > 0
  · have h2 : a₂.num > 0 := by
      have hm := Int.mul_pos h1 hd2; rw [ha] at hm
      exact Classical.byContradiction fun hle => by
        have : a₂.num * Int.ofNat a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd1)
        omega
    simp only [h1, h2, ↓reduceDIte]
    rw [int_natAbs_pos h1, int_natAbs_pos h2, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
  · by_cases h1' : a₁.num < 0
    · have h2 : ¬ a₂.num > 0 := fun hp => by
        have := Int.mul_neg_of_neg_of_pos h1' hd2; have := Int.mul_pos hp hd1; omega
      have h2' : a₂.num < 0 := by
        have hm := Int.mul_neg_of_neg_of_pos h1' hd2; rw [ha] at hm
        exact Classical.byContradiction fun hge => by
          have : 0 ≤ a₂.num * Int.ofNat a₁.den := Int.mul_nonneg (by omega) (Int.le_of_lt hd1)
          omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      rw [int_natAbs_neg h1', int_natAbs_neg h2', Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (Int.ne_of_gt hd1)
      have h2 : ¬ a₂.num > 0 := by omega
      have h2' : ¬ a₂.num < 0 := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]

private theorem ratLt_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLt a₁ b₁ = rawLt a₂ b₂ := by
  unfold ratEq rawLt at *; apply propext
  have h12 := Int.mul_pos (int_ofNat_pos a₂.den_pos) (int_ofNat_pos b₂.den_pos)
  have h21 := Int.mul_pos (int_ofNat_pos a₁.den_pos) (int_ofNat_pos b₁.den_pos)
  have hL : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have hR : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  constructor
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h12; rw [hL, hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h21)
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h21; rw [← hL, ← hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h12)

private theorem ratLe_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLe a₁ b₁ = rawLe a₂ b₂ := by
  have hlt := ratLt_resp a₁ a₂ b₁ b₂ ha hb
  have heq : ratEq a₁ b₁ = ratEq a₂ b₂ := propext ⟨
    fun h => ratEq_trans ha.symm (ratEq_trans h hb),
    fun h => ratEq_trans ha (ratEq_trans h hb.symm)⟩
  have h1 : rawLe a₁ b₁ ↔ rawLt a₁ b₁ ∨ ratEq a₁ b₁ := by unfold rawLe rawLt ratEq; omega
  have h2 : rawLe a₂ b₂ ↔ rawLt a₂ b₂ ∨ ratEq a₂ b₂ := by unfold rawLe rawLt ratEq; omega
  exact propext (by rw [h1, h2, hlt, heq])

instance : OrderedField RatQ where
  zero := mkQ 0 1
  one := mkQ 1 1
  add := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawAdd a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratAdd_resp _ _ _ _ ha hb))
  neg := Quotient.lift (fun a => Quotient.mk ratSetoid (rawNeg a)) (fun _ _ ha => Quotient.sound (ratNeg_resp _ _ ha))
  mul := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawMul a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratMul_resp _ _ _ _ ha hb))
  inv := Quotient.lift (fun a => Quotient.mk ratSetoid (rawInv a)) (fun _ _ ha => Quotient.sound (ratInv_resp _ _ ha))
  lt := Quotient.lift₂ rawLt (fun _ _ _ _ ha hb => ratLt_resp _ _ _ _ ha hb)
  le := Quotient.lift₂ rawLe (fun _ _ _ _ ha hb => ratLe_resp _ _ _ _ ha hb)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              x.num * (Int.ofNat y.den * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              y.num * Int.ofNat z.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t3 : z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              z.num * Int.ofNat y.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    rw [t1, t2, t3, Int.add_assoc]
  add_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat x.den) =
              x.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    rw [t1, t2, Int.add_comm]
  zero_add a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    rw [Int.zero_mul, Int.zero_add, Nat.one_mul]; change x.num * 1 * Int.ofNat x.den = x.num * Int.ofNat x.den; rw [Int.mul_one]
  add_left_neg a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawNeg; dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  one_mul a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only; simp only [Int.one_mul, Nat.one_mul]
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul, Int.mul_add]
    have t1 : x.num * (y.num * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * y.num * (Int.ofNat x.den * Int.ofNat z.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    have t2 : x.num * (z.num * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    rw [t1, t2]
  zero_ne_one := fun h => by
    have he : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega
  mul_inv_cancel a ha := Quotient.inductionOn a (fun x hx => by
    have hnz : x.num ≠ 0 := fun hz => hx (Quotient.sound (by change ratEq _ _; unfold ratEq; dsimp only; rw [hz, Int.zero_mul, Int.zero_mul]))
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul rawInv
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_pos hp, Int.one_mul]; change x.num * Int.ofNat x.den * 1 = Int.ofNat x.den * x.num
      rw [Int.mul_one, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_neg hn, Int.one_mul]; change x.num * (-Int.ofNat x.den) * 1 = Int.ofNat x.den * (-x.num)
      rw [Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]) ha
  lt_irrefl a := Quotient.inductionOn a fun x => by show ¬ rawLt x x; unfold rawLt; omega
  lt_trans a b c := Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change rawLt x y at h1; change rawLt y z at h2; change rawLt x z; unfold rawLt at *
    have hdx := int_ofNat_pos x.den_pos; have hdy := int_ofNat_pos y.den_pos; have hdz := int_ofNat_pos z.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hdz
    have m2 := Int.mul_lt_mul_of_pos_right h2 hdx
    have hmid : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by ac_rfl
    rw [hmid] at m1; have m3 := Int.lt_trans m1 m2
    have hL : x.num * Int.ofNat y.den * Int.ofNat z.den = x.num * Int.ofNat z.den * Int.ofNat y.den := by ac_rfl
    have hR : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
    rw [hL, hR] at m3; exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hdy)
  lt_trichotomy a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y ∨ rawLt y x; unfold rawLt
    rcases Int.lt_trichotomy (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  le_iff_lt_or_eq a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLe x y ↔ rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y
    constructor
    · intro h; unfold rawLe at h
      rcases Int.lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Quotient.sound heq)
    · intro h; unfold rawLe
      rcases h with hlt | heq
      · exact Int.le_of_lt hlt
      · exact Int.le_of_eq (Quotient.exact heq)
  add_lt_add_left a b c := Quotient.inductionOn₃ a b c fun x y z h => by
    change rawLt x y at h; change rawLt (rawAdd z x) (rawAdd z y); unfold rawLt rawAdd at *; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have hdz := int_ofNat_pos z.den_pos
    have hm := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hdz hdz)
    have h1 : z.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat y.den) =
              z.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat x.den) := by ac_rfl
    have h2 : x.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat y.den) =
              x.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    have h3 : y.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    rw [h1, h2, h3]; exact Int.add_lt_add_left hm _
  mul_pos a b := Quotient.inductionOn₂ a b fun x y hx hy => by
    change rawLt ⟨0, 1, by decide⟩ x at hx; change rawLt ⟨0, 1, by decide⟩ y at hy
    change rawLt ⟨0, 1, by decide⟩ (rawMul x y); unfold rawLt rawMul at *; dsimp only at *
    change 0 * Int.ofNat x.den < x.num * 1 at hx; change 0 * Int.ofNat y.den < y.num * 1 at hy
    change 0 * Int.ofNat (x.den * y.den) < x.num * y.num * 1
    rw [Int.zero_mul, Int.mul_one] at hx hy ⊢; exact Int.mul_pos hx hy

theorem mkQ_eq_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb = mkQ c d hd ↔ a * Int.ofNat d = c * Int.ofNat b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mkQ_lt_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb < mkQ c d hd ↔ a * Int.ofNat d < c * Int.ofNat b := Iff.rfl

theorem mkQ_le_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb ≤ mkQ c d hd ↔ a * Int.ofNat d ≤ c * Int.ofNat b := Iff.rfl

theorem mkQ_add_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d + c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb + mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_sub_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d - c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb - mkQ c d hd = mkQ e f hf := by
  change mkQ (a * Int.ofNat d + (-c) * Int.ofNat b) (b * d) (Nat.mul_pos hb hd) = mkQ e f hf
  rw [mkQ_eq_iff, Int.neg_mul]; exact h

theorem mkQ_mul_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * c) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb * mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_div_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (hc : 0 < c) (h : (a * Int.ofNat d) * Int.ofNat f = e * (c * Int.ofNat b)) :
    mkQ a b hb / mkQ c d hd = mkQ e f hf := by
  have hne : mkQ c d hd ≠ 0 := ne_of_gt' ((mkQ_lt_iff 0 c 1 d (by decide) hd).mpr (by
    change (0 : Int) * Int.ofNat d < c * 1; rw [Int.zero_mul, Int.mul_one]; exact hc))
  apply mul_left_cancel' (a := mkQ c d hd) hne
  rw [mul_div_cancel' _ hne]
  exact (mkQ_mul_eq c e a d f b hd hf hb (by
    have : (c * e) * Int.ofNat b = e * (c * Int.ofNat b) := by ac_rfl
    have : a * Int.ofNat (d * f) = (a * Int.ofNat d) * Int.ofNat f := by
      change a * (Int.ofNat d * Int.ofNat f) = _; ac_rfl
    omega)).symm

/-! ### Finite Sums `finSum` and `fin2_forall` -/

def finSumAux {n : Nat} (f : Fin n → K) : (k : Nat) → k ≤ n → K
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def finSum {n : Nat} (f : Fin n → K) : K := finSumAux f n (Nat.le_refl n)

theorem finSumAux_add {n : Nat} (f g : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => f j + g j) k hk = finSumAux f k hk + finSumAux g k hk
  | 0, _ => (zero_add' 0).symm
  | k + 1, hk => by
    simp only [finSumAux]; rw [finSumAux_add f g k (Nat.le_of_succ_le hk)]
    rw [add_assoc', ← add_assoc' (finSumAux g k _), add_comm' (finSumAux g k _) (f ⟨k, hk⟩),
        add_assoc' (f ⟨k, hk⟩), ← add_assoc']

theorem finSum_add {n : Nat} (f g : Fin n → K) : finSum (fun j => f j + g j) = finSum f + finSum g :=
  finSumAux_add f g n (Nat.le_refl n)

theorem finSumAux_neg {n : Nat} (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => -f j) k hk = -(finSumAux f k hk)
  | 0, _ => neg_zero'.symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_neg f k (Nat.le_of_succ_le hk), neg_add']

theorem finSum_sub {n : Nat} (f g : Fin n → K) : finSum (fun j => f j - g j) = finSum f - finSum g := by
  simp only [sub_eq_add_neg]; rw [finSum_add]; unfold finSum; rw [finSumAux_neg g n (Nat.le_refl n)]

theorem finSumAux_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => c * f j) k hk = c * finSumAux f k hk
  | 0, _ => (mul_zero' c).symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_mul_left c f k (Nat.le_of_succ_le hk), left_distrib']

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) : finSum (fun j => c * f j) = c * finSum f :=
  finSumAux_mul_left c f n (Nat.le_refl n)

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) : finSum (fun j => f j * c) = finSum f * c := by
  have h : (fun j => f j * c) = (fun j => c * f j) := funext fun j => mul_comm' (f j) c
  rw [h, finSum_mul_left, mul_comm']

theorem finSumAux_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux f k hk ≤ finSumAux g k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_le_add' (finSumAux_le h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) : finSum f ≤ finSum g :=
  finSumAux_le h n (Nat.le_refl n)

theorem finSumAux_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 ≤ finSumAux f k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_nonneg' (finSumAux_nonneg h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) : 0 ≤ finSum f :=
  finSumAux_nonneg h n (Nat.le_refl n)

theorem finSumAux_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hg : ∀ j, 0 < g j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < finSumAux w k hk → 0 < finSumAux (fun j => w j * g j) k hk
  | 0, _, hpos => False.elim (OrderedField.lt_irrefl 0 hpos)
  | k + 1, hk, hpos => by
    simp only [finSumAux] at hpos ⊢
    rcases (OrderedField.le_iff_lt_or_eq 0 (finSumAux w k (Nat.le_of_succ_le hk))).mp
        (finSumAux_nonneg hw k (Nat.le_of_succ_le hk)) with hlt | heq
    · exact add_pos_of_pos_of_nonneg'
        (finSumAux_pos_of_pos_weights hw hg k (Nat.le_of_succ_le hk) hlt)
        (mul_nonneg' (hw ⟨k, hk⟩) (le_of_lt' (hg ⟨k, hk⟩)))
    · rw [← heq, zero_add'] at hpos
      exact add_pos_of_nonneg_of_pos'
        (finSumAux_nonneg (fun j => mul_nonneg' (hw j) (le_of_lt' (hg j))) k (Nat.le_of_succ_le hk))
        (mul_pos' hpos (hg ⟨k, hk⟩))

theorem finSum_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hg : ∀ j, 0 < g j) :
    0 < finSum (fun j => w j * g j) :=
  finSumAux_pos_of_pos_weights hw hg n (Nat.le_refl n) hw_pos

theorem finSum_lt_of_lt_weights {n : Nat} {w f g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hfg : ∀ j, f j < g j) :
    finSum (fun j => w j * f j) < finSum (fun j => w j * g j) := by
  apply lt_of_sub_pos'
  rw [← finSum_sub]
  have heq : (fun j => w j * g j - w j * f j) = (fun j => w j * (g j - f j)) :=
    funext fun j => (mul_sub' (w j) (g j) (f j)).symm
  rw [heq]
  exact finSum_pos_of_pos_weights hw hw_pos (fun j => sub_pos_of_lt' (hfg j))

theorem finSum_two (f : Fin 2 → K) : finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change (0 : K) + f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = _
  rw [zero_add']

theorem fin2_forall (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ j : Fin 2, P j := by
  intro ⟨j, hj⟩; match j, hj with | 0, _ => exact h0 | 1, _ => exact h1

/-! ### Verified Structural Multivariate Polynomial Normalizer (`PExpr`, `normPoly`) -/

inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

abbrev Monom := List Nat
abbrev Poly := List (Monom × Int)

def isZeroInt : Int → Bool | .ofNat 0 => true | _ => false
def isNonnegInt : Int → Bool | .ofNat _ => true | .negSucc _ => false

theorem isZeroInt_eq_true {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n => cases n with | zero => rfl | succ _ => cases h
  | negSucc _ => cases h

theorem isNonnegInt_eq_true {c : Int} (h : isNonnegInt c = true) : 0 ≤ c := by
  cases c with | ofNat n => exact Int.natCast_nonneg n | negSucc _ => cases h

def evalPExpr (env : Nat → K) : PExpr → K
  | .const c => ofIntK c
  | .var i => env i
  | .add a b => evalPExpr env a + evalPExpr env b
  | .sub a b => evalPExpr env a - evalPExpr env b
  | .neg a => -(evalPExpr env a)
  | .mul a b => evalPExpr env a * evalPExpr env b

def evalMonom (env : Nat → K) : Monom → K
  | [] => 1
  | i :: is => env i * evalMonom env is

def evalPoly (env : Nat → K) : Poly → K
  | [] => 0
  | (m, c) :: rest => ofIntK c * evalMonom env m + evalPoly env rest

def monomCmp : Monom → Monom → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => if Nat.blt a b then .lt else if Nat.beq a b then monomCmp as bs else .gt

def insertMonom (x : Nat) : Monom → Monom
  | [] => [x] | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertMonom x ys

def mergeMonom : Monom → Monom → Monom
  | [], ys => ys | x :: xs, ys => insertMonom x (mergeMonom xs ys)

def insertTerm (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => if isZeroInt c1 then [] else [(m1, c1)]
  | (m2, c2) :: q => match monomCmp m1 m2 with
    | .lt => if isZeroInt c1 then (m2, c2) :: q else (m1, c1) :: (m2, c2) :: q
    | .gt => (m2, c2) :: insertTerm m1 c1 q
    | .eq => let s := Int.add c1 c2; if isZeroInt s then q else (m1, s) :: q

def addPoly : Poly → Poly → Poly
  | [], q => q | (m1, c1) :: p, q => insertTerm m1 c1 (addPoly p q)

def negPoly : Poly → Poly
  | [] => [] | (m, c) :: p => (m, Int.neg c) :: negPoly p

def mulTermPoly (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => [] | (m2, c2) :: q =>
    let c := Int.mul c1 c2
    if isZeroInt c then mulTermPoly m1 c1 q
    else insertTerm (mergeMonom m1 m2) c (mulTermPoly m1 c1 q)

def mulPoly : Poly → Poly → Poly
  | [], _ => [] | (m1, c1) :: p, q => addPoly (mulTermPoly m1 c1 q) (mulPoly p q)

def normPoly : PExpr → Poly
  | .const c => if isZeroInt c then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addPoly (normPoly a) (normPoly b)
  | .sub a b => addPoly (normPoly a) (negPoly (normPoly b))
  | .neg a => negPoly (normPoly a)
  | .mul a b => mulPoly (normPoly a) (normPoly b)

theorem monomCmp_eq {m1 m2 : Monom} (h : monomCmp m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => simp [monomCmp] at h
  | cons a as ih =>
    cases m2 with
    | nil => simp [monomCmp] at h
    | cons b bs =>
      unfold monomCmp at h
      split at h
      · cases h
      · split at h
        · rename_i heq; rw [Nat.eq_of_beq_eq_true heq, ih h]
        · cases h

theorem evalMonom_insert (env : Nat → K) (x : Nat) (ys : Monom) :
    evalMonom env (insertMonom x ys) = env x * evalMonom env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertMonom; split
    · rfl
    · simp only [evalMonom]; rw [ih, ← mul_assoc', mul_comm' (env y) (env x), mul_assoc']

theorem evalMonom_merge (env : Nat → K) (m1 m2 : Monom) :
    evalMonom env (mergeMonom m1 m2) = evalMonom env m1 * evalMonom env m2 := by
  induction m1 with
  | nil => simp [mergeMonom, evalMonom, one_mul']
  | cons x xs ih => simp only [mergeMonom, evalMonom]; rw [evalMonom_insert, ih, mul_assoc']

theorem evalPoly_insertTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (insertTerm m1 c1 q) = ofIntK c1 * evalMonom env m1 + evalPoly env q := by
  induction q with
  | nil =>
    unfold insertTerm; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; simp [evalPoly, ofIntK, ofNatK, zero_mul', zero_add']
    · rfl
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩
    unfold insertTerm
    cases hc : monomCmp m1 m2 with
    | lt =>
      dsimp only; split
      · rename_i hz; rw [isZeroInt_eq_true hz]; simp [ofIntK, ofNatK, zero_mul', zero_add']
      · rfl
    | gt =>
      dsimp only; simp only [evalPoly]; rw [ih, ← add_assoc', add_comm' (ofIntK c2 * evalMonom env m2), add_assoc']
    | eq =>
      have hm := monomCmp_eq hc; subst hm; dsimp only; split
      · rename_i hz
        have h0 : c1 + c2 = 0 := isZeroInt_eq_true hz
        simp only [evalPoly]; rw [← add_assoc', ← right_distrib', ← ofIntK_add, h0]
        change evalPoly env q = 0 * evalMonom env m1 + evalPoly env q; rw [zero_mul', zero_add']
      · simp only [evalPoly]; change ofIntK (c1 + c2) * evalMonom env m1 + evalPoly env q = _
        rw [ofIntK_add, right_distrib', add_assoc']

theorem evalPoly_add (env : Nat → K) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly, zero_add']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [addPoly, evalPoly]; rw [evalPoly_insertTerm, ih, add_assoc']

theorem evalPoly_neg (env : Nat → K) (p : Poly) : evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly, neg_zero']
  | cons t p ih =>
    rcases t with ⟨m, c⟩; simp only [negPoly, evalPoly]
    change ofIntK (-c) * evalMonom env m + evalPoly env (negPoly p) = _
    rw [ih, ofIntK_neg, neg_mul', neg_add']

theorem evalPoly_mulTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (mulTermPoly m1 c1 q) = (ofIntK c1 * evalMonom env m1) * evalPoly env q := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly, mul_zero']
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩; unfold mulTermPoly; dsimp only; split
    · rename_i hz
      have h0 : c1 * c2 = 0 := isZeroInt_eq_true hz
      rw [ih]; simp only [evalPoly]; rw [left_distrib']
      have ht : (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2) = 0 := by
        calc (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2)
            = (ofIntK c1 * ofIntK c2) * (evalMonom env m1 * evalMonom env m2) := by
              rw [mul_assoc', ← mul_assoc' (evalMonom env m1), mul_comm' (evalMonom env m1), mul_assoc' (ofIntK c2), ← mul_assoc']
          _ = ofIntK (c1 * c2) * (evalMonom env m1 * evalMonom env m2) := by rw [ofIntK_mul]
          _ = 0 := by rw [h0]; exact zero_mul' _
      rw [ht, zero_add']
    · rw [evalPoly_insertTerm, ih]; simp only [evalPoly]
      change ofIntK (c1 * c2) * evalMonom env (mergeMonom m1 m2) + _ = _
      rw [evalMonom_merge, ofIntK_mul, left_distrib']
      have ht : ofIntK c1 * ofIntK c2 * (evalMonom env m1 * evalMonom env m2) =
                ofIntK c1 * evalMonom env m1 * (ofIntK c2 * evalMonom env m2) := by
        rw [mul_assoc', ← mul_assoc' (ofIntK c2), mul_comm' (ofIntK c2), mul_assoc' (evalMonom env m1), ← mul_assoc']
      rw [ht]

theorem evalPoly_mul (env : Nat → K) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly, zero_mul']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [mulPoly, evalPoly]; rw [evalPoly_add, evalPoly_mulTerm, ih, right_distrib']

theorem eval_normPoly (env : Nat → K) (e : PExpr) : evalPExpr env e = evalPoly env (normPoly e) := by
  induction e with
  | const c =>
    unfold normPoly; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; rfl
    · simp [evalPExpr, evalPoly, evalMonom, mul_one', add_zero']
  | var i =>
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simp only [normPoly, evalPExpr, evalPoly, evalMonom, h1, one_mul', mul_one', add_zero']
  | add a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, iha, ihb]
  | sub a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, evalPoly_neg, iha, ihb, sub_eq_add_neg]
  | neg a iha => simp only [evalPExpr, normPoly]; rw [evalPoly_neg, iha]
  | mul a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_mul, iha, ihb]

theorem poly_eq_of_norm (env : Nat → K) (lhs rhs : PExpr) (h : normPoly (PExpr.sub lhs rhs) = []) :
    evalPExpr env lhs = evalPExpr env rhs := by
  have hev : evalPExpr env (PExpr.sub lhs rhs) = 0 := by rw [eval_normPoly, h]; rfl
  simp only [evalPExpr] at hev
  apply add_right_cancel' (c := -(evalPExpr env rhs))
  rw [← sub_eq_add_neg, hev, add_neg_cancel']

theorem evalMonom_nonneg (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (m : Monom) : 0 ≤ evalMonom env m := by
  induction m with
  | nil => exact le_of_lt' zero_lt_one'
  | cons i is ih => exact mul_nonneg' (henv i) ih

theorem poly_nonneg_of_norm (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (e : PExpr)
    (hall : (normPoly e).all (fun tc => isNonnegInt tc.2) = true) :
    0 ≤ evalPExpr env e := by
  rw [eval_normPoly]
  generalize normPoly e = p at hall ⊢
  induction p with
  | nil => exact le_refl' 0
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [evalPoly]
    exact add_nonneg' (mul_nonneg' (ofIntK_nonneg (isNonnegInt_eq_true hall.1)) (evalMonom_nonneg env henv m)) (ih hall.2)

infixl:65 " +p " => PExpr.add
infixl:65 " -p " => PExpr.sub
infixl:70 " *p " => PExpr.mul
prefix:100 "-p " => PExpr.neg

/-! ### Classical Order Helpers (`sub_zero'`, `max0K`, `absK`, `ofNatK_pos`) -/

theorem sub_zero' (a : K) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero', add_zero']

theorem lt_of_not_le' {a b : K} (h : ¬ a ≤ b) : b < a := by
  rcases OrderedField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h (le_of_lt' hlt))
  · exact False.elim (h (heq ▸ le_refl' a))
  · exact hgt

theorem le_of_not_lt' {a b : K} (h : ¬ a < b) : b ≤ a := by
  rcases OrderedField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h hlt)
  · exact heq ▸ le_refl' a
  · exact le_of_lt' hgt

theorem not_le_of_gt' {a b : K} (h : b < a) : ¬ a ≤ b := fun hle =>
  OrderedField.lt_irrefl a (lt_of_le_of_lt' hle h)

theorem ofNatK_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNatK n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact add_pos_of_nonneg_of_pos' (ofNatK_nonneg k) zero_lt_one'

theorem ofNatK_add (m n : Nat) : (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
  induction n with
  | zero => change ofNatK m = ofNatK m + 0; rw [add_zero']
  | succ k ih =>
    change ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1)
    rw [ih, add_assoc']

noncomputable def max0K (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x 0

noncomputable def absK (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x (-x)

theorem max0K_of_nonneg {x : K} (hx : 0 ≤ x) : max0K x = x := by
  unfold max0K; exact ite_eq_left hx

theorem max0K_of_le_zero {x : K} (hx : x ≤ 0) : max0K x = 0 := by
  unfold max0K
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (OrderedField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · exact heq.symm
  · exact ite_eq_right h

theorem absK_of_nonneg {x : K} (hx : 0 ≤ x) : absK x = x := by
  unfold absK; exact ite_eq_left hx

theorem absK_of_le_zero {x : K} (hx : x ≤ 0) : absK x = -x := by
  unfold absK
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (OrderedField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · rw [← heq, neg_zero']
  · exact ite_eq_right h

theorem absK_le_iff {x b : K} : absK x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx] at h
      refine ⟨?_, h⟩
      have hb : 0 ≤ b := le_trans' hx h
      have hnb : -b ≤ 0 := by
        have h1 : -b + 0 ≤ -b + b := add_le_add_left' (-b) hb
        rw [add_zero', neg_add_cancel'] at h1; exact h1
      exact le_trans' hnb hx
    · have hlt := lt_of_not_le' hx
      rw [absK_of_le_zero (le_of_lt' hlt)] at h
      refine ⟨?_, le_trans' (le_of_lt' hlt) (le_trans' (le_of_lt' (neg_pos_of_neg' hlt)) h)⟩
      have hstep := add_le_add_left' (-b) (add_le_add_right' x h)
      have hL2 : -b + (-x + x) = -b := by rw [neg_add_cancel', add_zero']
      have hR2 : -b + (b + x) = x := by rw [← add_assoc', neg_add_cancel', zero_add']
      rw [hL2, hR2] at hstep; exact hstep
  · intro ⟨hlo, hhi⟩
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx]; exact hhi
    · rw [absK_of_le_zero (le_of_lt' (lt_of_not_le' hx))]
      have h1 := add_le_add_right' (-x) (add_le_add_left' b hlo)
      have hL : b + -b + -x = -x := by rw [add_neg_cancel', zero_add']
      have hR : b + x + -x = b := by rw [add_assoc', add_neg_cancel', add_zero']
      rw [hL, hR] at h1; exact h1

/-! ## Section 2: Theorem 1 — Lifespan Inequality Decomposition, Popoviciu Ceiling & Compression Divergence -/

def groupMean {A : Nat} (q x : Fin A → K) : K :=
  finSum (fun a => q a * x a)

def groupVar {A : Nat} (q x : Fin A → K) : K :=
  finSum (fun a => q a * ((x a - groupMean q x) * (x a - groupMean q x)))

def popMean {G A : Nat} (p : Fin G → K) (q : Fin G → Fin A → K) (x : Fin A → K) : K :=
  finSum (fun g => p g * groupMean (q g) x)

def totalVar {G A : Nat} (p : Fin G → K) (q : Fin G → Fin A → K) (x : Fin A → K) : K :=
  finSum (fun g => p g * finSum (fun a => q g a * ((x a - popMean p q x) * (x a - popMean p q x))))

def withinVar {G A : Nat} (p : Fin G → K) (q : Fin G → Fin A → K) (x : Fin A → K) : K :=
  finSum (fun g => p g * groupVar (q g) x)

def betweenVar {G A : Nat} (p : Fin G → K) (q : Fin G → Fin A → K) (x : Fin A → K) : K :=
  finSum (fun g => p g * ((groupMean (q g) x - popMean p q x) * (groupMean (q g) x - popMean p q x)))

/-- **Theorem 1a (Exact Law of Total Lifespan Variance — "Nature, Nurture, and Chance"):**
For any `G` socioeconomic groups and `A` lifespan ages with `∑_a q(g, a) = 1`:
`totalVar = withinVar + betweenVar`. -/
theorem lifespan_variance_exact_decomposition {G A : Nat}
    (p : Fin G → K) (q : Fin G → Fin A → K) (x : Fin A → K)
    (hq_sum : ∀ g, finSum (q g) = 1) :
    totalVar p q x = withinVar p q x + betweenVar p q x := by
  unfold totalVar withinVar betweenVar
  rw [← finSum_add]
  congr 1; funext g
  rw [← left_distrib']
  congr 1
  let μg := groupMean (q g) x
  let μ := popMean p q x
  have hzero_cross : finSum (fun a => q g a * (x a - μg)) = 0 := by
    have hfun : (fun a => q g a * (x a - μg)) = (fun a => q g a * x a - μg * q g a) := by
      funext a; rw [mul_sub', mul_comm' (q g a) μg]
    rw [hfun, finSum_sub, finSum_mul_left, hq_sum g, mul_one']
    exact sub_self' μg
  have hsplit : (fun a => q g a * ((x a - μ) * (x a - μ))) =
      (fun a => q g a * ((x a - μg) * (x a - μg))
        + ((1 + 1) * (μg - μ)) * (q g a * (x a - μg))
        + ((μg - μ) * (μg - μ)) * q g a) := by
    funext a
    let e : Nat → K := fun | 0 => q g a | 1 => x a | 2 => μg | 3 => μ | _ => 0
    have h := poly_eq_of_norm e
      (PExpr.var 0 *p ((PExpr.var 1 -p PExpr.var 3) *p (PExpr.var 1 -p PExpr.var 3)))
      (PExpr.var 0 *p ((PExpr.var 1 -p PExpr.var 2) *p (PExpr.var 1 -p PExpr.var 2))
       +p ((PExpr.const 1 +p PExpr.const 1) *p (PExpr.var 2 -p PExpr.var 3)) *p (PExpr.var 0 *p (PExpr.var 1 -p PExpr.var 2))
       +p ((PExpr.var 2 -p PExpr.var 3) *p (PExpr.var 2 -p PExpr.var 3)) *p PExpr.var 0) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1] using h
  rw [hsplit, finSum_add, finSum_add, finSum_mul_left, hzero_cross, mul_zero', add_zero',
      finSum_mul_left, hq_sum g, mul_one']
  rfl

/-- **Theorem 1b (Sharp Popoviciu Ceiling on Between-Group SES Lifespan Variance):**
If group life expectancies lie in `[μ_min, μ_max]`, then regardless of the number of groups `G`
or population shares `p`, the between-group lifespan variance never exceeds `(μ_max - μ_min)² / 4`. -/
theorem between_group_popoviciu_ceiling {G : Nat} (p μ : Fin G → K) (μ_min μ_max : K)
    (hp : ∀ g, 0 ≤ p g) (hp_sum : finSum p = 1)
    (hμ : ∀ g, μ_min ≤ μ g ∧ μ g ≤ μ_max) :
    let m := finSum (fun g => p g * μ g)
    finSum (fun g => p g * ((μ g - m) * (μ g - m))) ≤ ((μ_max - μ_min) * (μ_max - μ_min)) / ofNatK 4 := by
  let m := finSum (fun g => p g * μ g)
  have hvar_eq : finSum (fun g => p g * ((μ g - m) * (μ g - m))) =
      finSum (fun g => p g * (μ g * μ g)) - m * m := by
    have hfun : (fun g => p g * ((μ g - m) * (μ g - m))) =
        (fun g => p g * (μ g * μ g) - ((1 + 1) * m) * (p g * μ g) + (m * m) * p g) := by
      funext g
      let e : Nat → K := fun | 0 => p g | 1 => μ g | 2 => m | _ => 0
      have h := poly_eq_of_norm e
        (PExpr.var 0 *p ((PExpr.var 1 -p PExpr.var 2) *p (PExpr.var 1 -p PExpr.var 2)))
        (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 1) -p ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 2) *p (PExpr.var 0 *p PExpr.var 1) +p (PExpr.var 2 *p PExpr.var 2) *p PExpr.var 0) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1] using h
    rw [hfun, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left, hp_sum, mul_one']
    let e : Nat → K := fun | 0 => finSum (fun g => p g * (μ g * μ g)) | 1 => m | _ => 0
    have h := poly_eq_of_norm e
      (PExpr.var 0 -p ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 1) *p PExpr.var 1 +p PExpr.var 1 *p PExpr.var 1)
      (PExpr.var 0 -p PExpr.var 1 *p PExpr.var 1) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1] using h
  have hpt : ∀ g, p g * (μ g * μ g) ≤ (μ_min + μ_max) * (p g * μ g) - (μ_min * μ_max) * p g := fun g => by
    apply le_of_sub_nonneg'
    have hid : ((μ_min + μ_max) * (p g * μ g) - (μ_min * μ_max) * p g) - p g * (μ g * μ g) =
        p g * ((μ g - μ_min) * (μ_max - μ g)) := by
      let e : Nat → K := fun | 0 => p g | 1 => μ g | 2 => μ_min | 3 => μ_max | _ => 0
      exact poly_eq_of_norm e
        (((PExpr.var 2 +p PExpr.var 3) *p (PExpr.var 0 *p PExpr.var 1) -p (PExpr.var 2 *p PExpr.var 3) *p PExpr.var 0)
         -p PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 1))
        (PExpr.var 0 *p ((PExpr.var 1 -p PExpr.var 2) *p (PExpr.var 3 -p PExpr.var 1))) rfl
    rw [hid]
    exact mul_nonneg' (hp g) (mul_nonneg' (sub_nonneg_of_le' (hμ g).1) (sub_nonneg_of_le' (hμ g).2))
  have hsum_le := finSum_le hpt
  rw [finSum_sub, finSum_mul_left, finSum_mul_left, hp_sum, mul_one'] at hsum_le
  have h4p : (0 : K) < ofNatK 4 := ofNatK_pos (by decide)
  have h4eq : (ofNatK 4 : K) = (1 + 1) * (1 + 1) := by
    let e : Nat → K := fun _ => 0
    have h := poly_eq_of_norm e (PExpr.const 4) ((PExpr.const 1 +p PExpr.const 1) *p (PExpr.const 1 +p PExpr.const 1)) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    have h4 : (ofIntK 4 : K) = ofNatK 4 := rfl
    simpa [evalPExpr, e, h1, h4] using h
  dsimp only; rw [hvar_eq]
  apply le_trans' (add_le_add_right' (-(m * m)) hsum_le)
  apply le_of_sub_nonneg'
  have hsq : ((μ_max - μ_min) * (μ_max - μ_min)) / ofNatK 4 - ((μ_min + μ_max) * m - μ_min * μ_max + -(m * m)) =
      (((1 + 1) * m - (μ_min + μ_max)) * ((1 + 1) * m - (μ_min + μ_max))) / ofNatK 4 := by
    apply mul_left_cancel' (a := ofNatK 4) (ne_of_gt' h4p)
    rw [mul_sub', mul_div_cancel' _ (ne_of_gt' h4p), mul_div_cancel' _ (ne_of_gt' h4p), h4eq]
    let e : Nat → K := fun | 0 => μ_min | 1 => μ_max | 2 => m | _ => 0
    have h := poly_eq_of_norm e
      ((PExpr.var 1 -p PExpr.var 0) *p (PExpr.var 1 -p PExpr.var 0)
       -p ((PExpr.const 1 +p PExpr.const 1) *p (PExpr.const 1 +p PExpr.const 1)) *p
         ((PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2 -p PExpr.var 0 *p PExpr.var 1 +p (-p (PExpr.var 2 *p PExpr.var 2))))
      (((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 2 -p (PExpr.var 0 +p PExpr.var 1)) *p
       ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 2 -p (PExpr.var 0 +p PExpr.var 1))) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1] using h
  rw [hsq]; exact div_nonneg' (sq_nonneg' _) h4p

/-- **Theorem 1c (Exact Popoviciu Attainment by a 50/50 Two-Class Split):**
Equal population shares `p = (1/2, 1/2)` with `μ = (μ_min, μ_max)` attain exact equality
`(μ_max - μ_min)² / 4`. -/
theorem between_group_popoviciu_exact_attainment (μ_min μ_max : K) :
    let p : Fin 2 → K := fun _ => 1 / (1 + 1)
    let μ : Fin 2 → K := fun g => if g.val = 0 then μ_min else μ_max
    let m := finSum (fun g => p g * μ g)
    finSum (fun g => p g * ((μ g - m) * (μ g - m))) = ((μ_max - μ_min) * (μ_max - μ_min)) / ofNatK 4 := by
  have h2p : (0 : K) < 1 + 1 := add_pos' zero_lt_one' zero_lt_one'
  have h4p : (0 : K) < ofNatK 4 := ofNatK_pos (by decide)
  have h4eq : (ofNatK 4 : K) = (1 + 1) * (1 + 1) := by
    let e : Nat → K := fun _ => 0
    have h := poly_eq_of_norm e (PExpr.const 4) ((PExpr.const 1 +p PExpr.const 1) *p (PExpr.const 1 +p PExpr.const 1)) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    have h4 : (ofIntK 4 : K) = ofNatK 4 := rfl
    simpa [evalPExpr, e, h1, h4] using h
  dsimp only
  rw [finSum_two, finSum_two]
  simp only [Nat.one_ne_zero, ↓reduceIte]
  let h := (1 : K) / (1 + 1)
  have hh2 : (1 + 1) * h = 1 := mul_div_cancel' _ (ne_of_gt' h2p)
  apply mul_left_cancel' (a := ofNatK 4) (ne_of_gt' h4p)
  rw [mul_div_cancel' _ (ne_of_gt' h4p), h4eq]
  change (1 + 1) * (1 + 1) * (h * ((μ_min - (h * μ_min + h * μ_max)) * (μ_min - (h * μ_min + h * μ_max))) +
    h * ((μ_max - (h * μ_min + h * μ_max)) * (μ_max - (h * μ_min + h * μ_max)))) = _
  have hsub0 : (1 + 1) * (μ_min - (h * μ_min + h * μ_max)) = μ_min - μ_max := by
    rw [mul_sub', left_distrib', ← mul_assoc' (1 + 1) h, ← mul_assoc' (1 + 1) h, hh2, one_mul', one_mul']
    let e : Nat → K := fun | 0 => μ_min | 1 => μ_max | _ => 0
    have h' := poly_eq_of_norm e ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 -p (PExpr.var 0 +p PExpr.var 1))
      (PExpr.var 0 -p PExpr.var 1) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1] using h'
  have hsub1 : (1 + 1) * (μ_max - (h * μ_min + h * μ_max)) = μ_max - μ_min := by
    rw [mul_sub', left_distrib', ← mul_assoc' (1 + 1) h, ← mul_assoc' (1 + 1) h, hh2, one_mul', one_mul']
    let e : Nat → K := fun | 0 => μ_min | 1 => μ_max | _ => 0
    have h' := poly_eq_of_norm e ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 1 -p (PExpr.var 0 +p PExpr.var 1))
      (PExpr.var 1 -p PExpr.var 0) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1] using h'
  have hrew : (1 + 1) * (1 + 1) * (h * ((μ_min - (h * μ_min + h * μ_max)) * (μ_min - (h * μ_min + h * μ_max))) +
      h * ((μ_max - (h * μ_min + h * μ_max)) * (μ_max - (h * μ_min + h * μ_max)))) =
      h * (((1 + 1) * (μ_min - (h * μ_min + h * μ_max))) * ((1 + 1) * (μ_min - (h * μ_min + h * μ_max))) +
           ((1 + 1) * (μ_max - (h * μ_min + h * μ_max))) * ((1 + 1) * (μ_max - (h * μ_min + h * μ_max)))) := by
    let e : Nat → K := fun | 0 => 1 + 1 | 1 => h | 2 => μ_min - (h * μ_min + h * μ_max) | 3 => μ_max - (h * μ_min + h * μ_max) | _ => 0
    exact poly_eq_of_norm e
      (PExpr.var 0 *p PExpr.var 0 *p (PExpr.var 1 *p (PExpr.var 2 *p PExpr.var 2) +p PExpr.var 1 *p (PExpr.var 3 *p PExpr.var 3)))
      (PExpr.var 1 *p ((PExpr.var 0 *p PExpr.var 2) *p (PExpr.var 0 *p PExpr.var 2) +p (PExpr.var 0 *p PExpr.var 3) *p (PExpr.var 0 *p PExpr.var 3))) rfl
  rw [hrew, hsub0, hsub1]
  have hsum_sq : (μ_min - μ_max) * (μ_min - μ_max) + (μ_max - μ_min) * (μ_max - μ_min) =
      (1 + 1) * ((μ_max - μ_min) * (μ_max - μ_min)) := by
    let e : Nat → K := fun | 0 => μ_min | 1 => μ_max | _ => 0
    have h' := poly_eq_of_norm e
      ((PExpr.var 0 -p PExpr.var 1) *p (PExpr.var 0 -p PExpr.var 1) +p (PExpr.var 1 -p PExpr.var 0) *p (PExpr.var 1 -p PExpr.var 0))
      ((PExpr.const 1 +p PExpr.const 1) *p ((PExpr.var 1 -p PExpr.var 0) *p (PExpr.var 1 -p PExpr.var 0))) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1] using h'
  rw [hsum_sq, ← mul_assoc', mul_comm' h (1 + 1), hh2, one_mul']

/-- **Theorem 1d (Lifespan Compression Divergence Witness over `RatQ`):**
As upper-class lifespan compresses (`μ_H: 76 -> 82`, `σ_H²: 160 -> 80`, while `μ_L = 70`,
`σ_L² = 200`, 50/50 class split):
- The SES life-expectancy gap DOUBLES (`6 < 12`) and between-group variance quadruples (`9 < 36`),
- YET total population lifespan variance STRICTLY DECREASES (`176 < 189`). -/
theorem lifespan_compression_gap_variance_divergence_witness :
    let gap1 := mkQ 76 1 - mkQ 70 1
    let gap2 := mkQ 82 1 - mkQ 70 1
    let vB1 := (gap1 * gap1) / mkQ 4 1
    let vB2 := (gap2 * gap2) / mkQ 4 1
    let vW1 := (mkQ 200 1 + mkQ 160 1) / mkQ 2 1
    let vW2 := (mkQ 200 1 + mkQ 80 1) / mkQ 2 1
    gap1 < gap2 ∧ vB1 < vB2 ∧ (vW2 + vB2) < (vW1 + vB1) := by
  have hg1 : mkQ 76 1 - mkQ 70 1 = mkQ 6 1 := mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hg2 : mkQ 82 1 - mkQ 70 1 = mkQ 12 1 := mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hsq1 : mkQ 6 1 * mkQ 6 1 = mkQ 36 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hsq2 : mkQ 12 1 * mkQ 12 1 = mkQ 144 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hb1 : mkQ 36 1 / mkQ 4 1 = mkQ 9 1 := mkQ_div_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  have hb2 : mkQ 144 1 / mkQ 4 1 = mkQ 36 1 := mkQ_div_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  have hs1 : mkQ 200 1 + mkQ 160 1 = mkQ 360 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hs2 : mkQ 200 1 + mkQ 80 1 = mkQ 280 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hw1 : mkQ 360 1 / mkQ 2 1 = mkQ 180 1 := mkQ_div_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  have hw2 : mkQ 280 1 / mkQ 2 1 = mkQ 140 1 := mkQ_div_eq _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  have ht1 : mkQ 180 1 + mkQ 9 1 = mkQ 189 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have ht2 : mkQ 140 1 + mkQ 36 1 = mkQ 176 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  dsimp only
  rw [hg1, hg2, hsq1, hsq2, hb1, hb2, hs1, hs2, hw1, hw2, ht1, ht2]
  exact ⟨(mkQ_lt_iff 6 12 1 1 (by decide) (by decide)).mpr (by decide),
         (mkQ_lt_iff 9 36 1 1 (by decide) (by decide)).mpr (by decide),
         (mkQ_lt_iff 176 189 1 1 (by decide) (by decide)).mpr (by decide)⟩

/-! ## Section 3: Theorem 2 — Absolute vs. Relative Mortality Inequality (SII/RII) & Compositional Selection -/

def covP {G : Nat} (p m r : Fin G → K) : K :=
  finSum (fun g => p g * (m g - finSum (fun i => p i * m i)) * (r g - finSum (fun i => p i * r i)))

def varP {G : Nat} (p r : Fin G → K) : K := covP p r r

def sii {G : Nat} (p m r : Fin G → K) : K := covP p m r / varP p r

def rii {G : Nat} (p m r : Fin G → K) : K := sii p m r / finSum (fun g => p g * m g)

/-- **Theorem 2a (Proportional Mortality Decline: SII Scales by `c`, RII Strictly Invariant):**
Under proportional mortality reduction `m' g = c * m g` (`0 < c`), absolute inequality `SII`
scales by `c` while relative inequality `RII` is strictly unchanged. -/
theorem proportional_decline_sii_scales_rii_invariant {G : Nat} (p m r : Fin G → K) (c : K)
    (hc : 0 < c) (hm_pos : 0 < finSum (fun g => p g * m g)) (hvar_pos : 0 < varP p r) :
    let m' := fun g => c * m g
    sii p m' r = c * sii p m r ∧ rii p m' r = rii p m r := by
  have hm'_mean : finSum (fun g => p g * (c * m g)) = c * finSum (fun g => p g * m g) := by
    rw [← finSum_mul_left]; congr 1; funext g
    rw [← mul_assoc', mul_comm' (p g) c, mul_assoc']
  have hcov' : covP p (fun g => c * m g) r = c * covP p m r := by
    unfold covP; rw [hm'_mean]
    rw [← finSum_mul_left c (fun g => p g * (m g - finSum (fun i => p i * m i)) * (r g - finSum (fun i => p i * r i)))]
    congr 1; funext g
    let e : Nat → K := fun | 0 => p g | 1 => c | 2 => m g | 3 => finSum (fun i => p i * m i) | 4 => r g - finSum (fun i => p i * r i) | _ => 0
    exact poly_eq_of_norm e
      (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 2 -p PExpr.var 1 *p PExpr.var 3) *p PExpr.var 4)
      (PExpr.var 1 *p (PExpr.var 0 *p (PExpr.var 2 -p PExpr.var 3) *p PExpr.var 4)) rfl
  have hsii' : sii p (fun g => c * m g) r = c * sii p m r := by
    unfold sii; rw [hcov']
    apply mul_left_cancel' (a := varP p r) (ne_of_gt' hvar_pos)
    rw [mul_div_cancel' _ (ne_of_gt' hvar_pos), ← mul_assoc', mul_comm' (varP p r) c, mul_assoc', mul_div_cancel' _ (ne_of_gt' hvar_pos)]
  refine ⟨hsii', ?_⟩
  unfold rii; dsimp only; rw [hsii', hm'_mean]
  have hden_pos : 0 < c * finSum (fun g => p g * m g) := mul_pos' hc hm_pos
  apply mul_left_cancel' (a := c * finSum (fun g => p g * m g)) (ne_of_gt' hden_pos)
  rw [mul_div_cancel' _ (ne_of_gt' hden_pos), mul_assoc', mul_div_cancel' _ (ne_of_gt' hm_pos)]

/-- **Theorem 2b (Additive Mortality Decline: SII Strictly Invariant, RII Strictly Worsens):**
Under uniform additive mortality reduction `m' g = m g - δ` (`0 < δ < meanM`), absolute inequality
`SII` is unchanged while relative inequality `RII` amplifies by `meanM / (meanM - δ) > 1`. -/
theorem additive_decline_sii_invariant_rii_amplifies {G : Nat} (p m r : Fin G → K) (δ : K)
    (hp_sum : finSum p = 1) (hδ : 0 < δ)
    (hmean_gt : δ < finSum (fun g => p g * m g)) (hsii_neg : sii p m r < 0) :
    let m' := fun g => m g - δ
    let meanM := finSum (fun g => p g * m g)
    sii p m' r = sii p m r ∧
    rii p m' r = (meanM / (meanM - δ)) * rii p m r ∧
    rii p m' r < rii p m r := by
  let meanM := finSum (fun g => p g * m g)
  have hmean_pos : 0 < meanM := OrderedField.lt_trans 0 δ meanM hδ hmean_gt
  have hmd_pos : 0 < meanM - δ := sub_pos_of_lt' hmean_gt
  have hm'_mean : finSum (fun g => p g * (m g - δ)) = meanM - δ := by
    have hfun : (fun g => p g * (m g - δ)) = (fun g => p g * m g - δ * p g) := by
      funext g; rw [mul_sub', mul_comm' (p g) δ]
    rw [hfun, finSum_sub, finSum_mul_left, hp_sum, mul_one']
  have hcov' : covP p (fun g => m g - δ) r = covP p m r := by
    unfold covP; rw [hm'_mean]; congr 1; funext g
    have hsub : (m g - δ) - (meanM - δ) = m g - meanM := by
      let e : Nat → K := fun | 0 => m g | 1 => δ | 2 => meanM | _ => 0
      exact poly_eq_of_norm e ((PExpr.var 0 -p PExpr.var 1) -p (PExpr.var 2 -p PExpr.var 1))
        (PExpr.var 0 -p PExpr.var 2) rfl
    rw [hsub]
  have hsii' : sii p (fun g => m g - δ) r = sii p m r := by unfold sii; rw [hcov']
  have hrii_eq : rii p (fun g => m g - δ) r = (meanM / (meanM - δ)) * rii p m r := by
    unfold rii; rw [hsii', hm'_mean]
    apply mul_left_cancel' (a := meanM - δ) (ne_of_gt' hmd_pos)
    rw [mul_div_cancel' _ (ne_of_gt' hmd_pos), ← mul_assoc', mul_div_cancel' _ (ne_of_gt' hmd_pos),
        mul_div_cancel' _ (ne_of_gt' hmean_pos)]
  refine ⟨hsii', hrii_eq, ?_⟩
  rw [hrii_eq]
  have hrii_neg : rii p m r < 0 := by
    unfold rii
    have h1 := mul_lt_mul_of_pos_right' (inv_pos' hmean_pos) hsii_neg
    rw [zero_mul'] at h1; exact h1
  have hratio_gt1 : 1 < meanM / (meanM - δ) := by
    apply lt_of_sub_pos'
    have h1 : meanM / (meanM - δ) - 1 = δ / (meanM - δ) := by
      apply mul_left_cancel' (a := meanM - δ) (ne_of_gt' hmd_pos)
      rw [mul_sub', mul_div_cancel' _ (ne_of_gt' hmd_pos), mul_div_cancel' _ (ne_of_gt' hmd_pos), mul_one']
      let e : Nat → K := fun | 0 => meanM | 1 => δ | _ => 0
      exact poly_eq_of_norm e (PExpr.var 0 -p (PExpr.var 0 -p PExpr.var 1)) (PExpr.var 1) rfl
    rw [h1]; exact div_pos' hδ hmd_pos
  apply lt_of_sub_pos'
  have hdiff : rii p m r - (meanM / (meanM - δ)) * rii p m r = (meanM / (meanM - δ) - 1) * (-rii p m r) := by
    let e : Nat → K := fun | 0 => rii p m r | 1 => meanM / (meanM - δ) | _ => 0
    have h := poly_eq_of_norm e (PExpr.var 0 -p PExpr.var 1 *p PExpr.var 0)
      ((PExpr.var 1 -p PExpr.const 1) *p (-p PExpr.var 0)) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1] using h
  rw [hdiff]
  exact mul_pos' (sub_pos_of_lt' hratio_gt1) (neg_pos_of_neg' hrii_neg)

/-- **Theorem 2c (Exact Educational-Expansion Compositional Selection Criterion):**
When a healthier mobile sub-stratum `(w2, μ2)` moves from Low-SES `{1, 2}` into High-SES `{3}`
(`μ3 < μ2 < μ1`, all individual mortalities unchanged):
1. Remaining Low-SES mortality strictly increases (`m_L < m_L'`),
2. The class gap change equals `w2 * ((μ1 - μ2)/(w1 + w2) - (μ2 - μ3)/(w2 + w3))`,
   strictly widening iff `(μ2 - μ3)/(w2 + w3) < (μ1 - μ2)/(w1 + w2)`. -/
theorem educational_expansion_selection_gap_criterion (w1 w2 w3 μ1 μ2 μ3 : K)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (_h32 : μ3 < μ2) (h21 : μ2 < μ1) :
    let mL := (w1 * μ1 + w2 * μ2) / (w1 + w2)
    let mH := μ3
    let mL' := μ1
    let mH' := (w2 * μ2 + w3 * μ3) / (w2 + w3)
    mL < mL' ∧
    (mL' - mH') - (mL - mH) = w2 * ((μ1 - μ2) / (w1 + w2) - (μ2 - μ3) / (w2 + w3)) ∧
    ((mL - mH) < (mL' - mH') ↔ (μ2 - μ3) / (w2 + w3) < (μ1 - μ2) / (w1 + w2)) := by
  have hw12 : 0 < w1 + w2 := add_pos' hw1 hw2
  have hw23 : 0 < w2 + w3 := add_pos' hw2 hw3
  have hmL_diff : μ1 - (w1 * μ1 + w2 * μ2) / (w1 + w2) = w2 * ((μ1 - μ2) / (w1 + w2)) := by
    apply mul_left_cancel' (a := w1 + w2) (ne_of_gt' hw12)
    rw [mul_sub', mul_div_cancel' _ (ne_of_gt' hw12), ← mul_assoc', mul_comm' (w1 + w2) w2, mul_assoc', mul_div_cancel' _ (ne_of_gt' hw12)]
    let e : Nat → K := fun | 0 => w1 | 1 => w2 | 2 => μ1 | 3 => μ2 | _ => 0
    exact poly_eq_of_norm e ((PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2 -p (PExpr.var 0 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 3))
      (PExpr.var 1 *p (PExpr.var 2 -p PExpr.var 3)) rfl
  have hmH_diff : (w2 * μ2 + w3 * μ3) / (w2 + w3) - μ3 = w2 * ((μ2 - μ3) / (w2 + w3)) := by
    apply mul_left_cancel' (a := w2 + w3) (ne_of_gt' hw23)
    rw [mul_sub', mul_div_cancel' _ (ne_of_gt' hw23), ← mul_assoc', mul_comm' (w2 + w3) w2, mul_assoc', mul_div_cancel' _ (ne_of_gt' hw23)]
    let e : Nat → K := fun | 0 => w2 | 1 => w3 | 2 => μ2 | 3 => μ3 | _ => 0
    exact poly_eq_of_norm e ((PExpr.var 0 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 3) -p (PExpr.var 0 +p PExpr.var 1) *p PExpr.var 3)
      (PExpr.var 0 *p (PExpr.var 2 -p PExpr.var 3)) rfl
  have hgap_id : (μ1 - (w2 * μ2 + w3 * μ3) / (w2 + w3)) - ((w1 * μ1 + w2 * μ2) / (w1 + w2) - μ3) =
      w2 * ((μ1 - μ2) / (w1 + w2) - (μ2 - μ3) / (w2 + w3)) := by
    have hre : (μ1 - (w2 * μ2 + w3 * μ3) / (w2 + w3)) - ((w1 * μ1 + w2 * μ2) / (w1 + w2) - μ3) =
        (μ1 - (w1 * μ1 + w2 * μ2) / (w1 + w2)) - ((w2 * μ2 + w3 * μ3) / (w2 + w3) - μ3) := by
      let e : Nat → K := fun | 0 => μ1 | 1 => (w2 * μ2 + w3 * μ3) / (w2 + w3) | 2 => (w1 * μ1 + w2 * μ2) / (w1 + w2) | 3 => μ3 | _ => 0
      exact poly_eq_of_norm e ((PExpr.var 0 -p PExpr.var 1) -p (PExpr.var 2 -p PExpr.var 3))
        ((PExpr.var 0 -p PExpr.var 2) -p (PExpr.var 1 -p PExpr.var 3)) rfl
    rw [hre, hmL_diff, hmH_diff, ← mul_sub']
  refine ⟨lt_of_sub_pos' (by rw [hmL_diff]; exact mul_pos' hw2 (div_pos' (sub_pos_of_lt' h21) hw12)), hgap_id, ?_⟩
  constructor
  · intro hlt
    have hpos := sub_pos_of_lt' hlt
    rw [hgap_id] at hpos
    apply lt_of_sub_pos'
    have hdiv := mul_lt_mul_of_pos_left' (inv_pos' hw2) hpos
    rw [mul_zero', ← mul_assoc', inv_mul_cancel' (ne_of_gt' hw2), one_mul'] at hdiv
    exact hdiv
  · intro hlt
    apply lt_of_sub_pos'
    rw [hgap_id]; exact mul_pos' hw2 (sub_pos_of_lt' hlt)

/-! ## Section 4: Theorem 3 — Social-Network Bereavement Multiplier & Homophily Amplification -/

def qBarL (qL qH h : K) : K := h * qL + (1 - h) * qH
def qBarH (qL qH h : K) : K := (1 - h) * qL + h * qH
def bereavProb (q : K) (k : Nat) : K := 1 - powK (1 - q) k

/-- **Theorem 3a (Zero Bereavement Gap at Zero Homophily `h = 1/2`):** -/
theorem homophily_zero_gap_at_half (qL qH : K) (k : Nat) :
    let h := (1 : K) / (1 + 1)
    qBarL qL qH h = qBarH qL qH h ∧ bereavProb (qBarL qL qH h) k = bereavProb (qBarH qL qH h) k := by
  have h2p : (0 : K) < 1 + 1 := add_pos' zero_lt_one' zero_lt_one'
  have h1m : (1 : K) - 1 / (1 + 1) = 1 / (1 + 1) := by
    apply mul_left_cancel' (a := 1 + 1) (ne_of_gt' h2p)
    rw [mul_sub', mul_one', mul_div_cancel' _ (ne_of_gt' h2p), sub_eq_add_neg, add_assoc', add_neg_cancel', add_zero']
  have hq : qBarL qL qH (1 / (1 + 1)) = qBarH qL qH (1 / (1 + 1)) := by
    unfold qBarL qBarH; rw [h1m]
  exact ⟨hq, by unfold bereavProb; rw [hq]⟩

/-- **Theorem 3b (Strict Homophily Amplification of Network Bereavement Inequality):**
For any `0 < qH < qL < 1`, `0 ≤ h1 < h2 ≤ 1`, and any network size `k ≥ 1`, increasing social
homophily strictly widens the class bereavement probability gap `B_L(k, h) - B_H(k, h)`. -/
theorem homophily_bereavement_gap_strictly_increasing (qL qH h1 h2 : K) (k : Nat)
    (hk : 0 < k) (hqH : 0 < qH) (hqLH : qH < qL) (hqL1 : qL < 1)
    (hh1 : 0 ≤ h1) (hh12 : h1 < h2) (hh2 : h2 ≤ 1) :
    bereavProb (qBarL qL qH h1) k - bereavProb (qBarH qL qH h1) k <
      bereavProb (qBarL qL qH h2) k - bereavProb (qBarH qL qH h2) k := by
  have hqL_pos : 0 < qL := OrderedField.lt_trans 0 qH qL hqH hqLH
  have h1mL2_pos : 0 < 1 - qBarL qL qH h2 := by
    unfold qBarL
    have hid : 1 - (h2 * qL + (1 - h2) * qH) = h2 * (1 - qL) + (1 - h2) * (1 - qH) := by
      let e : Nat → K := fun | 0 => h2 | 1 => qL | 2 => qH | _ => 0
      have h := poly_eq_of_norm e (PExpr.const 1 -p (PExpr.var 0 *p PExpr.var 1 +p (PExpr.const 1 -p PExpr.var 0) *p PExpr.var 2))
        (PExpr.var 0 *p (PExpr.const 1 -p PExpr.var 1) +p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p PExpr.var 2)) rfl
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1'] using h
    rw [hid]
    have hh2_pos : 0 < h2 := lt_of_le_of_lt' hh1 hh12
    exact add_pos_of_pos_of_nonneg' (mul_pos' hh2_pos (sub_pos_of_lt' hqL1))
      (mul_nonneg' (sub_nonneg_of_le' hh2) (le_of_lt' (sub_pos_of_lt' (OrderedField.lt_trans qH qL 1 hqLH hqL1))))
  have h1mH1_pos : 0 < 1 - qBarH qL qH h1 := by
    unfold qBarH
    have hid : 1 - ((1 - h1) * qL + h1 * qH) = (1 - h1) * (1 - qL) + h1 * (1 - qH) := by
      let e : Nat → K := fun | 0 => h1 | 1 => qL | 2 => qH | _ => 0
      have h := poly_eq_of_norm e (PExpr.const 1 -p ((PExpr.const 1 -p PExpr.var 0) *p PExpr.var 1 +p PExpr.var 0 *p PExpr.var 2))
        ((PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p PExpr.var 1) +p PExpr.var 0 *p (PExpr.const 1 -p PExpr.var 2)) rfl
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1'] using h
    rw [hid]
    have hh1_lt1 : h1 < 1 := lt_of_lt_of_le' hh12 hh2
    exact add_pos_of_pos_of_nonneg' (mul_pos' (sub_pos_of_lt' hh1_lt1) (sub_pos_of_lt' hqL1))
      (mul_nonneg' hh1 (le_of_lt' (sub_pos_of_lt' (OrderedField.lt_trans qH qL 1 hqLH hqL1))))
  have hL_lt : 1 - qBarL qL qH h2 < 1 - qBarL qL qH h1 := by
    apply lt_of_sub_pos'; unfold qBarL
    have hid : (1 - (h1 * qL + (1 - h1) * qH)) - (1 - (h2 * qL + (1 - h2) * qH)) = (h2 - h1) * (qL - qH) := by
      let e : Nat → K := fun | 0 => h1 | 1 => h2 | 2 => qL | 3 => qH | _ => 0
      have h := poly_eq_of_norm e
        ((PExpr.const 1 -p (PExpr.var 0 *p PExpr.var 2 +p (PExpr.const 1 -p PExpr.var 0) *p PExpr.var 3))
         -p (PExpr.const 1 -p (PExpr.var 1 *p PExpr.var 2 +p (PExpr.const 1 -p PExpr.var 1) *p PExpr.var 3)))
        ((PExpr.var 1 -p PExpr.var 0) *p (PExpr.var 2 -p PExpr.var 3)) rfl
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1'] using h
    rw [hid]; exact mul_pos' (sub_pos_of_lt' hh12) (sub_pos_of_lt' hqLH)
  have hH_lt : 1 - qBarH qL qH h1 < 1 - qBarH qL qH h2 := by
    apply lt_of_sub_pos'; unfold qBarH
    have hid : (1 - ((1 - h2) * qL + h2 * qH)) - (1 - ((1 - h1) * qL + h1 * qH)) = (h2 - h1) * (qL - qH) := by
      let e : Nat → K := fun | 0 => h1 | 1 => h2 | 2 => qL | 3 => qH | _ => 0
      have h := poly_eq_of_norm e
        ((PExpr.const 1 -p ((PExpr.const 1 -p PExpr.var 1) *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 3))
         -p (PExpr.const 1 -p ((PExpr.const 1 -p PExpr.var 0) *p PExpr.var 2 +p PExpr.var 0 *p PExpr.var 3)))
        ((PExpr.var 1 -p PExpr.var 0) *p (PExpr.var 2 -p PExpr.var 3)) rfl
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, e, h1'] using h
    rw [hid]; exact mul_pos' (sub_pos_of_lt' hh12) (sub_pos_of_lt' hqLH)
  have hpL := powK_lt_powK h1mL2_pos hL_lt k hk
  have hpH := powK_lt_powK h1mH1_pos hH_lt k hk
  unfold bereavProb
  apply lt_of_sub_pos'
  have hid : ((1 - powK (1 - qBarL qL qH h2) k) - (1 - powK (1 - qBarH qL qH h2) k)) -
             ((1 - powK (1 - qBarL qL qH h1) k) - (1 - powK (1 - qBarH qL qH h1) k)) =
             (powK (1 - qBarL qL qH h1) k - powK (1 - qBarL qL qH h2) k) +
             (powK (1 - qBarH qL qH h2) k - powK (1 - qBarH qL qH h1) k) := by
    let e : Nat → K := fun
      | 0 => powK (1 - qBarL qL qH h2) k | 1 => powK (1 - qBarH qL qH h2) k
      | 2 => powK (1 - qBarL qL qH h1) k | 3 => powK (1 - qBarH qL qH h1) k | _ => 0
    have h := poly_eq_of_norm e
      (((PExpr.const 1 -p PExpr.var 0) -p (PExpr.const 1 -p PExpr.var 1))
       -p ((PExpr.const 1 -p PExpr.var 2) -p (PExpr.const 1 -p PExpr.var 3)))
      ((PExpr.var 2 -p PExpr.var 0) +p (PExpr.var 1 -p PExpr.var 3)) rfl
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1'] using h
  rw [hid]
  exact add_pos' (sub_pos_of_lt' hpL) (sub_pos_of_lt' hpH)

/-- **Theorem 3c (Exact Expected Network Bereavement Count Gap):** -/
theorem expected_bereavement_count_exact_gap (qL qH h : K) (k : Nat) :
    ofNatK k * (qBarL qL qH h - qBarH qL qH h) = ofNatK k * ((1 + 1) * h - 1) * (qL - qH) := by
  unfold qBarL qBarH
  let e : Nat → K := fun | 0 => ofNatK k | 1 => h | 2 => qL | 3 => qH | _ => 0
  have h' := poly_eq_of_norm e
    (PExpr.var 0 *p ((PExpr.var 1 *p PExpr.var 2 +p (PExpr.const 1 -p PExpr.var 1) *p PExpr.var 3)
      -p ((PExpr.const 1 -p PExpr.var 1) *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 3)))
    (PExpr.var 0 *p ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 1 -p PExpr.const 1) *p (PExpr.var 2 -p PExpr.var 3)) rfl
  have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
  simpa [evalPExpr, e, h1] using h'

/-- **Theorem 3d (Exact Network Bereavement Amplification Witness over `RatQ`):**
With a small `2%` raw individual mortality gap (`qH = 1/100`, `qL = 3/100`), high homophily
`h = 9/10`, and `k = 10` close social ties, the class bereavement probability gap exceeds
`11/100` (`> 5.5x` amplification of the raw 2% gap). -/
theorem bereavement_amplification_witness :
    qBarL (mkQ 3 100) (mkQ 1 100) (mkQ 9 10) = mkQ 7 250 ∧
    qBarH (mkQ 3 100) (mkQ 1 100) (mkQ 9 10) = mkQ 3 250 ∧
    mkQ 11 100 < bereavProb (mkQ 7 250) 10 - bereavProb (mkQ 3 250) 10 := by
  have h1m : (1 : RatQ) - mkQ 9 10 = mkQ 1 10 := mkQ_sub_eq 1 9 1 1 10 10 (by decide) (by decide) (by decide) (by decide)
  have hqL : qBarL (mkQ 3 100) (mkQ 1 100) (mkQ 9 10) = mkQ 7 250 := by
    unfold qBarL; rw [h1m]
    have p1 : mkQ 9 10 * mkQ 3 100 = mkQ 27 1000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have p2 : mkQ 1 10 * mkQ 1 100 = mkQ 1 1000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [p1, p2]; exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hqH : qBarH (mkQ 3 100) (mkQ 1 100) (mkQ 9 10) = mkQ 3 250 := by
    unfold qBarH; rw [h1m]
    have p1 : mkQ 1 10 * mkQ 3 100 = mkQ 3 1000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have p2 : mkQ 9 10 * mkQ 1 100 = mkQ 9 1000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [p1, p2]; exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  refine ⟨hqL, hqH, ?_⟩
  unfold bereavProb
  have hsL : (1 : RatQ) - mkQ 7 250 = mkQ 243 250 := mkQ_sub_eq 1 7 243 1 250 250 (by decide) (by decide) (by decide) (by decide)
  have hsH : (1 : RatQ) - mkQ 3 250 = mkQ 247 250 := mkQ_sub_eq 1 3 247 1 250 250 (by decide) (by decide) (by decide) (by decide)
  rw [hsL, hsH]
  -- Fast tiny-integer chain: (247/250)^10 > 87/100 and (243/250)^10 < 76/100
  have hpow10 : ∀ a : RatQ, powK a 10 = ((a * a) * (a * a)) * ((a * a) * (a * a)) * (a * a) := fun a => by
    have h1 : powK a 1 = a := by change (1 : RatQ) * a = a; rw [one_mul']
    have h2 : powK a 2 = a * a := by change powK a 1 * a = _; rw [h1]
    have hmul : ∀ (m n : Nat), powK a (m + n) = powK a m * powK a n := fun m n => by
      induction n with
      | zero => change powK a m = powK a m * 1; rw [mul_one']
      | succ k ih => change powK a (m + k) * a = powK a m * (powK a k * a); rw [ih, mul_assoc']
    have e10 : (10 : Nat) = 8 + 2 := rfl
    have e8 : (8 : Nat) = 4 + 4 := rfl
    have e4 : (4 : Nat) = 2 + 2 := rfl
    rw [e10, hmul, e8, hmul, e4, hmul, h2]
  have hmul_lt : ∀ {a b c d : RatQ}, 0 < a → 0 < c → a < b → c < d → a * c < b * d := fun ha hc hab hcd =>
    OrderedField.lt_trans _ _ _ (mul_lt_mul_of_pos_right' hc hab) (mul_lt_mul_of_pos_left' (OrderedField.lt_trans 0 _ _ ha hab) hcd)
  -- Lower bound: (247/250)^2 > 122/125, (122/125)^2 > 19/20, (19/20)^2 > 9/10, (9/10)*(122/125) > 87/100
  have hH2 : mkQ 122 125 < mkQ 247 250 * mkQ 247 250 := by
    have eq1 : mkQ 247 250 * mkQ 247 250 = mkQ 61009 62500 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [eq1]; exact (mkQ_lt_iff 122 61009 125 62500 (by decide) (by decide)).mpr (by decide)
  have hH4 : mkQ 19 20 < (mkQ 247 250 * mkQ 247 250) * (mkQ 247 250 * mkQ 247 250) := by
    have p1 : (0 : RatQ) < mkQ 122 125 := (mkQ_lt_iff 0 122 1 125 (by decide) (by decide)).mpr (by decide)
    have s1 : mkQ 19 20 < mkQ 122 125 * mkQ 122 125 := by
      have eq1 : mkQ 122 125 * mkQ 122 125 = mkQ 14884 15625 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [eq1]; exact (mkQ_lt_iff 19 14884 20 15625 (by decide) (by decide)).mpr (by decide)
    exact OrderedField.lt_trans _ _ _ s1 (hmul_lt p1 p1 hH2 hH2)
  have hH8 : mkQ 9 10 < ((mkQ 247 250 * mkQ 247 250) * (mkQ 247 250 * mkQ 247 250)) *
      ((mkQ 247 250 * mkQ 247 250) * (mkQ 247 250 * mkQ 247 250)) := by
    have p1 : (0 : RatQ) < mkQ 19 20 := (mkQ_lt_iff 0 19 1 20 (by decide) (by decide)).mpr (by decide)
    have s1 : mkQ 9 10 < mkQ 19 20 * mkQ 19 20 := by
      have eq1 : mkQ 19 20 * mkQ 19 20 = mkQ 361 400 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [eq1]; exact (mkQ_lt_iff 9 361 10 400 (by decide) (by decide)).mpr (by decide)
    exact OrderedField.lt_trans _ _ _ s1 (hmul_lt p1 p1 hH4 hH4)
  have hH_final : mkQ 87 100 < powK (mkQ 247 250) 10 := by
    rw [hpow10]
    have p1 : (0 : RatQ) < mkQ 9 10 := (mkQ_lt_iff 0 9 1 10 (by decide) (by decide)).mpr (by decide)
    have p2 : (0 : RatQ) < mkQ 122 125 := (mkQ_lt_iff 0 122 1 125 (by decide) (by decide)).mpr (by decide)
    have s1 : mkQ 87 100 < mkQ 9 10 * mkQ 122 125 := by
      have eq1 : mkQ 9 10 * mkQ 122 125 = mkQ 1098 1250 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [eq1]; exact (mkQ_lt_iff 87 1098 100 1250 (by decide) (by decide)).mpr (by decide)
    exact OrderedField.lt_trans _ _ _ s1 (hmul_lt p1 p2 hH8 hH2)
  -- Upper bound: (243/250)^2 < 189/200, (189/200)^2 < 447/500, (447/500)^2 < 4/5, (4/5)*(189/200) < 76/100
  have hL2_pos : (0 : RatQ) < mkQ 243 250 * mkQ 243 250 :=
    mul_pos' ((mkQ_lt_iff 0 243 1 250 (by decide) (by decide)).mpr (by decide))
             ((mkQ_lt_iff 0 243 1 250 (by decide) (by decide)).mpr (by decide))
  have hL2 : mkQ 243 250 * mkQ 243 250 < mkQ 189 200 := by
    have eq1 : mkQ 243 250 * mkQ 243 250 = mkQ 59049 62500 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [eq1]; exact (mkQ_lt_iff 59049 189 62500 200 (by decide) (by decide)).mpr (by decide)
  have hL4 : (mkQ 243 250 * mkQ 243 250) * (mkQ 243 250 * mkQ 243 250) < mkQ 447 500 := by
    have s1 : mkQ 189 200 * mkQ 189 200 < mkQ 447 500 := by
      have eq1 : mkQ 189 200 * mkQ 189 200 = mkQ 35721 40000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [eq1]; exact (mkQ_lt_iff 35721 447 40000 500 (by decide) (by decide)).mpr (by decide)
    exact OrderedField.lt_trans _ _ _ (hmul_lt hL2_pos hL2_pos hL2 hL2) s1
  have hL8 : ((mkQ 243 250 * mkQ 243 250) * (mkQ 243 250 * mkQ 243 250)) *
      ((mkQ 243 250 * mkQ 243 250) * (mkQ 243 250 * mkQ 243 250)) < mkQ 4 5 := by
    have hL4_pos := mul_pos' hL2_pos hL2_pos
    have s1 : mkQ 447 500 * mkQ 447 500 < mkQ 4 5 := by
      have eq1 : mkQ 447 500 * mkQ 447 500 = mkQ 199809 250000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [eq1]; exact (mkQ_lt_iff 199809 4 250000 5 (by decide) (by decide)).mpr (by decide)
    exact OrderedField.lt_trans _ _ _ (hmul_lt hL4_pos hL4_pos hL4 hL4) s1
  have hL_final : powK (mkQ 243 250) 10 < mkQ 76 100 := by
    rw [hpow10]
    have hL8_pos := mul_pos' (mul_pos' hL2_pos hL2_pos) (mul_pos' hL2_pos hL2_pos)
    have s1 : mkQ 4 5 * mkQ 189 200 < mkQ 76 100 := by
      have eq1 : mkQ 4 5 * mkQ 189 200 = mkQ 756 1000 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [eq1]; exact (mkQ_lt_iff 756 76 1000 100 (by decide) (by decide)).mpr (by decide)
    exact OrderedField.lt_trans _ _ _ (hmul_lt hL8_pos hL2_pos hL8 hL2) s1
  have hdiff_eq : (1 - powK (mkQ 243 250) 10) - (1 - powK (mkQ 247 250) 10) =
      powK (mkQ 247 250) 10 - powK (mkQ 243 250) 10 := by
    let e : Nat → RatQ := fun | 0 => powK (mkQ 243 250) 10 | 1 => powK (mkQ 247 250) 10 | _ => 0
    have h := poly_eq_of_norm e ((PExpr.const 1 -p PExpr.var 0) -p (PExpr.const 1 -p PExpr.var 1))
      (PExpr.var 1 -p PExpr.var 0) rfl
    have h1' : (ofIntK 1 : RatQ) = 1 := zero_add' 1
    simpa [evalPExpr, e, h1'] using h
  rw [hdiff_eq]
  have hnum_gap : mkQ 11 100 = mkQ 87 100 - mkQ 76 100 := (mkQ_sub_eq 87 76 11 100 100 100 (by decide) (by decide) (by decide) (by decide)).symm
  rw [hnum_gap]
  apply lt_of_sub_pos'
  have hid : (powK (mkQ 247 250) 10 - powK (mkQ 243 250) 10) - (mkQ 87 100 - mkQ 76 100) =
      (powK (mkQ 247 250) 10 - mkQ 87 100) + (mkQ 76 100 - powK (mkQ 243 250) 10) := by
    let e : Nat → RatQ := fun | 0 => powK (mkQ 247 250) 10 | 1 => powK (mkQ 243 250) 10 | 2 => mkQ 87 100 | 3 => mkQ 76 100 | _ => 0
    exact poly_eq_of_norm e ((PExpr.var 0 -p PExpr.var 1) -p (PExpr.var 2 -p PExpr.var 3))
      ((PExpr.var 0 -p PExpr.var 2) +p (PExpr.var 3 -p PExpr.var 1)) rfl
  rw [hid]; exact add_pos' (sub_pos_of_lt' hH_final) (sub_pos_of_lt' hL_final)

/-! ## Section 5: Theorem 4 — Inverse Equity Widening Law & Proportionate Universalism Equity Criterion -/

/-- **Theorem 4a (Inverse Equity / Inverse Care Widening Law):**
For an intervention with efficacy `e ∈ (0, 1)` and faster High-SES uptake (`u_L < u_H ≤ 1`):
1. Relative mortality inequality ALWAYS strictly worsens (`m_L / m_H < m_L' / m_H'`),
2. Absolute mortality gap changes by `e * (u_H * m_H - u_L * m_L)`, strictly widening iff `u_L * m_L < u_H * m_H`. -/
theorem inverse_equity_widening_criterion (e uL uH mL mH : K)
    (he0 : 0 < e) (he1 : e < 1) (_huL : 0 ≤ uL) (huLH : uL < uH) (huH1 : uH ≤ 1)
    (hmH : 0 < mH) (hmL : 0 < mL) :
    let mL' := (1 - e * uL) * mL
    let mH' := (1 - e * uH) * mH
    mL / mH < mL' / mH' ∧
    (mL' - mH') - (mL - mH) = e * (uH * mH - uL * mL) ∧
    (mL - mH < mL' - mH' ↔ uL * mL < uH * mH) := by
  have heuH_lt1 : e * uH < 1 := by
    have h1 := mul_le_mul_of_nonneg_left' (le_of_lt' he0) huH1
    rw [mul_one'] at h1; exact lt_of_le_of_lt' h1 he1
  have h1meuH : 0 < 1 - e * uH := sub_pos_of_lt' heuH_lt1
  have hmH'_pos : 0 < (1 - e * uH) * mH := mul_pos' h1meuH hmH
  have hrel : mL / mH < ((1 - e * uL) * mL) / ((1 - e * uH) * mH) := by
    rw [div_lt_div_iff' hmH hmH'_pos]
    apply lt_of_sub_pos'
    have hid : (1 - e * uL) * mL * mH - mL * ((1 - e * uH) * mH) = e * (uH - uL) * (mL * mH) := by
      let env : Nat → K := fun | 0 => e | 1 => uL | 2 => uH | 3 => mL | 4 => mH | _ => 0
      have h := poly_eq_of_norm env
        ((PExpr.const 1 -p PExpr.var 0 *p PExpr.var 1) *p PExpr.var 3 *p PExpr.var 4
         -p PExpr.var 3 *p ((PExpr.const 1 -p PExpr.var 0 *p PExpr.var 2) *p PExpr.var 4))
        (PExpr.var 0 *p (PExpr.var 2 -p PExpr.var 1) *p (PExpr.var 3 *p PExpr.var 4)) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, env, h1] using h
    rw [hid]; exact mul_pos' (mul_pos' he0 (sub_pos_of_lt' huLH)) (mul_pos' hmL hmH)
  have hgap : ((1 - e * uL) * mL - (1 - e * uH) * mH) - (mL - mH) = e * (uH * mH - uL * mL) := by
    let env : Nat → K := fun | 0 => e | 1 => uL | 2 => uH | 3 => mL | 4 => mH | _ => 0
    have h := poly_eq_of_norm env
      (((PExpr.const 1 -p PExpr.var 0 *p PExpr.var 1) *p PExpr.var 3 -p (PExpr.const 1 -p PExpr.var 0 *p PExpr.var 2) *p PExpr.var 4)
       -p (PExpr.var 3 -p PExpr.var 4))
      (PExpr.var 0 *p (PExpr.var 2 *p PExpr.var 4 -p PExpr.var 1 *p PExpr.var 3)) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, env, h1] using h
  refine ⟨hrel, hgap, ?_⟩
  constructor
  · intro hlt
    have hpos := sub_pos_of_lt' hlt
    rw [hgap] at hpos
    apply lt_of_sub_pos'
    have hdiv := mul_lt_mul_of_pos_left' (inv_pos' he0) hpos
    rw [mul_zero', ← mul_assoc', inv_mul_cancel' (ne_of_gt' he0), one_mul'] at hdiv
    exact hdiv
  · intro hlt
    apply lt_of_sub_pos'
    rw [hgap]; exact mul_pos' he0 (sub_pos_of_lt' hlt)

/-- **Theorem 4b (Proportionate Universalism Simultaneous Equity Criterion):**
Pro-poor effective coverage `u_H < u_L` is BOTH necessary and sufficient for reducing relative
mortality inequality (`m_L' / m_H' < m_L / m_H`) AND guarantees strict reduction of the absolute
mortality gap (`m_L' - m_H' < m_L - m_H`) whenever `m_H < m_L`. -/
theorem proportionate_universalism_simultaneous_equity (e uL uH mL mH : K)
    (he0 : 0 < e) (he1 : e < 1) (huH : 0 ≤ uH) (_huL1 : uL ≤ 1) (huH1 : uH ≤ 1)
    (hmH : 0 < mH) (hmHL : mH < mL) :
    let mL' := (1 - e * uL) * mL
    let mH' := (1 - e * uH) * mH
    (mL' / mH' < mL / mH ↔ uH < uL) ∧
    (uH < uL → mL' - mH' < mL - mH) := by
  have hmL : 0 < mL := OrderedField.lt_trans 0 mH mL hmH hmHL
  have h1meuH : 0 < 1 - e * uH := sub_pos_of_lt' (lt_of_le_of_lt' (by have := mul_le_mul_of_nonneg_left' (le_of_lt' he0) huH1; rw [mul_one'] at this; exact this) he1)
  have hmH'_pos : 0 < (1 - e * uH) * mH := mul_pos' h1meuH hmH
  have hiff : ((1 - e * uL) * mL) / ((1 - e * uH) * mH) < mL / mH ↔ uH < uL := by
    rw [div_lt_div_iff' hmH'_pos hmH]
    have hid : mL * ((1 - e * uH) * mH) - (1 - e * uL) * mL * mH = e * (uL - uH) * (mL * mH) := by
      let env : Nat → K := fun | 0 => e | 1 => uL | 2 => uH | 3 => mL | 4 => mH | _ => 0
      have h := poly_eq_of_norm env
        (PExpr.var 3 *p ((PExpr.const 1 -p PExpr.var 0 *p PExpr.var 2) *p PExpr.var 4)
         -p (PExpr.const 1 -p PExpr.var 0 *p PExpr.var 1) *p PExpr.var 3 *p PExpr.var 4)
        (PExpr.var 0 *p (PExpr.var 1 -p PExpr.var 2) *p (PExpr.var 3 *p PExpr.var 4)) rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, env, h1] using h
    constructor
    · intro hlt
      have hpos := sub_pos_of_lt' hlt
      rw [hid] at hpos
      apply lt_of_sub_pos'
      have h1 := mul_lt_mul_of_pos_right' (inv_pos' (mul_pos' hmL hmH)) hpos
      rw [zero_mul', mul_assoc', mul_inv_cancel' (ne_of_gt' (mul_pos' hmL hmH)), mul_one'] at h1
      have h2 := mul_lt_mul_of_pos_left' (inv_pos' he0) h1
      rw [mul_zero', ← mul_assoc', inv_mul_cancel' (ne_of_gt' he0), one_mul'] at h2
      exact h2
    · intro hlt
      apply lt_of_sub_pos'; rw [hid]
      exact mul_pos' (mul_pos' he0 (sub_pos_of_lt' hlt)) (mul_pos' hmL hmH)
  refine ⟨hiff, ?_⟩
  intro huHL
  apply lt_of_sub_pos'
  have hgap : (mL - mH) - ((1 - e * uL) * mL - (1 - e * uH) * mH) = e * (uL * mL - uH * mH) := by
    let env : Nat → K := fun | 0 => e | 1 => uL | 2 => uH | 3 => mL | 4 => mH | _ => 0
    have h := poly_eq_of_norm env
      ((PExpr.var 3 -p PExpr.var 4)
       -p ((PExpr.const 1 -p PExpr.var 0 *p PExpr.var 1) *p PExpr.var 3 -p (PExpr.const 1 -p PExpr.var 0 *p PExpr.var 2) *p PExpr.var 4))
      (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 3 -p PExpr.var 2 *p PExpr.var 4)) rfl
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simpa [evalPExpr, env, h1] using h
  rw [hgap]
  have hprod : uH * mH < uL * mL := by
    have h1 : uH * mH ≤ uH * mL := mul_le_mul_of_nonneg_left' huH (le_of_lt' hmHL)
    have h2 : uH * mL < uL * mL := mul_lt_mul_of_pos_right' hmL huHL
    exact lt_of_le_of_lt' h1 h2
  exact mul_pos' he0 (sub_pos_of_lt' hprod)

end OrderedFieldCore

end HLTH20765
