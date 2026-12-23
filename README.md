# HLTH-20765: Lean 4 Mathematical Model Formalization for HLTH-20765: HLTH-20765: Formal Mathematical Foundations of Social Inequalities in Mortality (Lean 4)

[![Verify Lean 4](https://github.com/sntntHb/hlth-20765-mortality-inequality-lean4/actions/workflows/verify-lean4.yml/badge.svg)](https://github.com/sntntHb/hlth-20765-mortality-inequality-lean4/actions/workflows/verify-lean4.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25323458.svg)](https://doi.org/10.5281/zenodo.25323458)

Machine-checked, standalone **Lean 4** (`leanprover/lean4:v4.36.0`, zero external dependencies, `Init`-only) resolution of the open theoretical questions in **HLTH-20765** (*"A New Research Agenda for Social Inequalities in Mortality: Challenges and Open Questions"*, *Population and Development Review*, 2025, `doi:10.1111/padr.12717`).

## Social Medicine & Demographic Motivation

Mortality inequalities across socioeconomic classes remain one of the most persistent puzzles in social medicine and demography. The 2025 *Population and Development Review* agenda highlights three core theoretical challenges:

1. **Lifespan inequality ("nature, nurture, and chance"):** Why does between-group socioeconomic variance account for a bounded fraction of total lifespan variance even when class life-expectancy gaps are large, and can mean-gap and total-inequality metrics move in opposite directions?
2. **Class-gradient dynamics & structural re-sorting:** Why do relative socioeconomic mortality inequalities (RII) persist or widen in low-mortality societies even as absolute mortality falls across every class, and when does educational expansion widen observed class gaps purely through compositional selection?
3. **Mortality inequality as a driver of social change & equitable policy:** How do small individual mortality gaps amplify into large social-network bereavement divides under homophily, and what exact coverage condition separates inequality-widening ("Inverse Equity") interventions from proportionate universalism?

## Main Formalized Theorems (`MortalityInequalityResolution.lean`)

All theorems are proved over an arbitrary linearly ordered field `K` (and exact rational witnesses over `RatQ`), with zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`.

| # | Lean 4 Theorem | Mathematical Statement & Social-Medicine Meaning |
|---|---|---|
| **1** | `lifespan_variance_exact_decomposition`, `between_group_popoviciu_ceiling`, `between_group_popoviciu_exact_attainment`, `lifespan_compression_gap_variance_divergence_witness` | Proves exact within/between lifespan variance decomposition $\mathrm{Var}_{\mathrm{tot}} = \mathrm{Var}_{\mathrm{within}} + \mathrm{Var}_{\mathrm{between}}$, the sharp Popoviciu ceiling $\mathrm{Var}_{\mathrm{between}} \le (\mu_{\max} - \mu_{\min})^2 / 4$ (attained at a 50/50 split), and an exact rational witness where upper-class lifespan compression doubles the SES life-expectancy gap ($6 \to 12$ yr) while strictly decreasing total lifespan variance ($189 \to 176$). |
| **2** | `proportional_decline_sii_scales_rii_invariant`, `additive_decline_sii_invariant_rii_amplifies`, `educational_expansion_selection_gap_criterion` | Proves that proportional mortality decline scales SII by $c$ while leaving RII strictly invariant, whereas additive mortality decline leaves SII invariant while amplifying RII by $\bar{m}/(\bar{m}-\delta) > 1$. Also proves the exact educational-expansion selection criterion: $(m'_L - m'_H) - (m_L - m_H) = w_2\left(\frac{\mu_1-\mu_2}{w_1+w_2} - \frac{\mu_2-\mu_3}{w_2+w_3}\right)$. |
| **3** | `homophily_zero_gap_at_half`, `homophily_bereavement_gap_strictly_increasing`, `expected_bereavement_count_exact_gap`, `bereavement_amplification_witness` | Proves that network bereavement inequality $B_L(k,h) - B_H(k,h)$ is zero at $h = 1/2$ and strictly increasing in homophily $h$ for all $k \ge 1$, with expected-count gap $k(2h-1)(q_L - q_H)$. At $q_H = 1\%, q_L = 3\%, h = 0.9, k = 10$, a $2\%$ individual gap amplifies by $> 5.5\times$ (exact lower bound $> 11\%$, true gap $13.35\% = 6.68\times$). |
| **4** | `inverse_equity_widening_criterion`, `proportionate_universalism_simultaneous_equity` | Proves that faster high-SES uptake ($u_H > u_L$) ALWAYS worsens relative mortality ratio $m'_L/m'_H > m_L/m_H$ and widens the absolute gap iff $u_H m_H > u_L m_L$. Conversely, pro-poor effective coverage $u_L > u_H$ is necessary and sufficient to reduce relative inequality and guarantees simultaneous absolute gap reduction. |

## Verification

### 1. Lean 4 Kernel Verification (Zero External Dependencies)
```bash
lean --version   # leanprover/lean4:v4.36.0
lean MortalityInequalityResolution.lean
```

### 2. Independent Python Verification Suite (Pure Stdlib)
```bash
python3 verify_all.py
```

## Files
- `lean-toolchain`: Pins `leanprover/lean4:v4.36.0`.
- `MortalityInequalityResolution.lean`: Complete standalone Lean 4 formalization of Theorems 1–4.
- `verify_all.py`: Independent randomized and exact-rational verification suite.

## Citation & DOI
- **Zenodo Record:** https://zenodo.org/records/25323458
- **Version DOI (`v1.0.0`):** `10.5281/zenodo.25323458`
- **Concept DOI (all versions):** `10.5281/zenodo.25323457`
- See `CITATION.cff` for machine-readable citation metadata.

## Scope & Limitations

This repository provides a standalone Lean 4 (`v4.36.0`, `Init`-only) formalization of a theoretical mathematical model inspired by the cited literature. The machine-checked proofs establish properties of the formal mathematical model itself and **do not claim to resolve the underlying empirical, clinical, epidemiological, or public-health policy open problems** discussed in the referenced work.
