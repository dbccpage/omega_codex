# `0_jeremys_insanity/ASI/` — External Model Responses to `ASI_prompt.md`

> **Custody & Authority (`AuthorityEffect: None`):** Per-LLM external responses to [asi_prompt.md](asi_prompt.md), stored verbatim one Markdown file per generating model (plus accompanying Lean 4 artifacts when supplied). These files carry no operational authority and do not supersede repository code, existing Lean 4 modules, or DAG claims.

---

## 1. Directory Index

| Source | File | Role | Status |
| --- | --- | --- | --- |
| **Prompt** | [asi_prompt.md](asi_prompt.md) | Verbatim text of `ASI_prompt.md` (from Codex Round 2 `omega_limits_v08.zip`) | Reference prompt |
| **DeepSeek** | [deepseek.md](deepseek.md) | DeepSeek verbatim answer proposing three surviving limit classes (cohomological/gluing with `Fin 3` circular surveyors, complementarity/disturbance, and self-certification) vs. liftable present-arrangement limits | Archived (`AuthorityEffect: None`) |
| **ASTRA6.2MAX** | [astra6_2_max.md](astra6_2_max.md) | ASTRA6.2MAX verbatim answer separating fixed-invariant permanent inability (`persistent_limit`), depth-dependent open alternatives (`no_finite_certificate`), and an expanding witness-address model (`OpenTerms.Witness`) | Verified Lean replay (`AuthorityEffect: None`) |
| **ASTRA6.2MAX** | [OpenTerms.lean](OpenTerms.lean) | Standalone `296`-line core Lean 4 formalization (`Init` only, SHA-256 `8f0462cad947`); compiled locally with `-DwarningAsError=true` under **Lean `4.33.0` and `4.35.0`** (`exit 0`, `16` theorems: `1` dependency-free, `5` `[propext]`, `10` `[propext, Quot.sound]`, `0` `Classical.choice`, `0 sorryAx`) | Verified (`4.33.0` & `4.35.0`) |
| **FUGU** | [fugu.md](fugu.md) | FUGU verbatim answer illustrating a mirror-reflection rank-one report (`σ`-invariant vs. left/right `σ`-anti-invariant handedness) and proposing receipt transversality as the structural boundary under shared projection kernels | Archived (`AuthorityEffect: None`) |
| **NEMOTRON** | [nemotron.md](nemotron.md) | Nemotron verbatim answer framing perspectival incompleteness with a one-copy destructive two-bit substrate ($m_1$ resetting bit 2, $m_2$ resetting bit 1), shared single-timeline disturbance across coalitions, and cocycle/stage-revision limits | Archived (`AuthorityEffect: None`) |
| **FUGU** | [fugu_asi_limits.md](fugu_asi_limits.md) | Second FUGU verbatim essay relating TDVP / product-manifold projection obstructions (`Π`, `Q_e L_e`, `ν_e`, `Φ([ω])`) and Local-Green / Global-Red cohomology to ASI access limits and fail-closed certification | Archived (`AuthorityEffect: None`) |

---

## 2. Claim Hygiene Summary

1. **What this folder supports:** Preserving [asi_prompt.md](asi_prompt.md) alongside external model answers ([deepseek.md](deepseek.md), [astra6_2_max.md](astra6_2_max.md), [fugu.md](fugu.md), [fugu_asi_limits.md](fugu_asi_limits.md), [nemotron.md](nemotron.md)) under `AuthorityEffect: None`, and confirming local Lean `4.33.0` / `4.35.0` (`-DwarningAsError=true`) compilation of [OpenTerms.lean](OpenTerms.lean) (`16` declared theorems, `#eval` `(some true, some true, some false, some true)`, `0 sorryAx`, `0 Classical.choice`).
2. **What it does not support:** Formal verification of DeepSeek's, FUGU's, or Nemotron's unmechanized prose claims, empirical claims beyond the declared deterministic finite-depth policy models in [OpenTerms.lean](OpenTerms.lean), or repository-wide authority.
3. **Narrowest defensible claim:** `0_jeremys_insanity/ASI/` archives DeepSeek's, FUGU's (both [fugu.md](fugu.md) and [fugu_asi_limits.md](fugu_asi_limits.md)), and Nemotron's prose answers alongside ASTRA6.2MAX's locally compiled `OpenTerms.lean` formalization of finite-depth policy indistinguishability (`same_decision`, `persistent_limit`, `no_finite_certificate`, `exhaustion_by_D_iff`) without modifying existing repository proofs or DAG claims.
4. **Next test needed:** Collect any further external model responses (`<llm>.md`), decide how `OpenTerms` finite-horizon / open-alternative distinctions fit alongside Codex Round 2's `OmegaLimits.lean`, and test any integrated claims against `gemini/` `v0.9`.
