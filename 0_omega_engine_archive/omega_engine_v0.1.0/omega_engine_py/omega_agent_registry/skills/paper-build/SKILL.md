---
name: paper-build
description: "OEARS stage_5: build smallest public object after craft gates — Lean path check, pandoc+pdflatex PDF, SHA256SUMS, lean public zip (charter inventory). Runs after mutate/verify; before OMC. AuthorityEffect None. Not promotion."
---

**AuthorityEffect:** `None`. Build ≠ GlobalGreen ≠ Zenodo mint.

## Charter

> **Ship the smallest public object that lets someone understand, run, break, and refuse overclaim — with hashes and residual labels — and treat everything else as optional proposal until it joins that object.**

**Stage id:** `stage_5_build_public_object`  
**Called by:** `/rip-papers` perfect-one-pass (when `--build` or public pin)  
**SSOT:** `omega_engine/research/public_object_charter.md`  
**Chronology:** mutate → pytest/cov/lean map → **this build once** → OMC on exact bytes.

---

## Preconditions (refuse or residual if missing)

1. Production tests green: `pytest … -p no:debugging`.  
2. Coverage gate: production package **≥95%** or explicit residual in receipt (OMC will NO-GO if load-bearing).  
3. Public notebook face planned: enter + falsify only (demos excluded from zip even if still on disk).  
4. If Lean claimed: `docs/lean_claim_map.md` present; no vulgar filenames in mirror.  
5. One production Python path declared (prefer `src/<pkg>/`).

Do **not** build a “pretty” zip that fails craft gates without labeling residuals.

---

## On-demand law

| When | Action |
| --- | --- |
| Perfect-one-pass / Zenodo / author review | **Full build** |
| Prose-only pathspec land | Skip unless operator asks |
| Source mutated after prior build | **Rebuild required** before OMC |

---

## Steps

1. **Pre-build purge:** stale `.aux`/`.log`; automatically purge `dev_rips/` (`docs/dev_rips/`), `rt/` (`docs/rt/`), `scratchpad/`, `paper_build_prep/`, and any files with prefix `omc_*` (Red Team audit reports).  
2. **Lean path check** when Lean claimed:  
   lake home `omega_engine/lean4/research_programs/<domain>/<paper_slug>/`  
   package mirror same shape; refuse flat-only as canonical.  
3. **TeX (pandoc)** with obstruction kit preamble + `breakcode.lua`.  
4. **PDF:** `pdflatex` twice.  
5. **SHA256SUMS** over public inventory (not agent noise).  
6. **Public zip** `{slug}_{YYYYMMDD}_public.zip` (or dated zip per package convention).

### Zip include

- Spine: `.md`, ledger, change log, `.pdf`/`.tex`  
- README, LICENSE, quick-start, nonclaims, lean_claim_map, claim_ir if any  
- Production code + tests  
- Enter + falsify notebooks only  
- `public_export/` Easy + figures  
- Lean nested mirror, evidence certificates, SHA256SUMS  

### Zip exclude

- `docs/rt/`, `rt/`, `docs/dev_rips/`, `dev_rips/`, `docs/scratchpad/`, `scratchpad/`, `paper_build_prep/`  
- Any files starting with `omc_*` (e.g., `omc_required_changes_*.md`)  
- `__pycache__`, `.pytest_cache`, dual dead trees, vulgar Lean names  
- Multi-launcher zoo beyond one Easy  

7. **Receipt** under `docs/dev_rips/` or rip evidence: hashes + inventory note.  
8. Hand off to **Ω OMC** (caller `/rip-papers`).

---

## Nonclaims

- PDF success ≠ theorems proved.  
- Zip hash ≠ promotion.  
- Coverage PASS ≠ claim bijection.

**AuthorityEffect: `None`.**
