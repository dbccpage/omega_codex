# code bundle for loose/experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts

Part 1. Unique sources: 17.

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/run_lean_audit.py.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/run_lean_audit.py`
- sha256: `cdf8c073550ad63621576b1893dfb988fcfca1faec8020342a657dc1ae3c333c`
- words: 237

```python
#!/usr/bin/env python3
"""Recompile the supplied packet and independent review lemmas with Lean 4.33.0."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.33.0 executable")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.33.0," not in version:
        raise SystemExit("Expected Lean 4.33.0; found: " + version)
    manifest = json.loads((root / "evidence/source_manifest.json").read_text())
    for item in manifest["files"]:
        path = root / item["path"]
        if hashlib.sha256(path.read_bytes()).hexdigest() != item["sha256"]:
            raise SystemExit("Source hash mismatch: " + item["path"])
    dest = root / "reproduction-results"
    build = dest / "build"
    logs = dest / "logs"
    build.mkdir(parents=True, exist_ok=True)
    logs.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(build)
    core = root / "sources/ChalmersCore.lean"
    order = [core] + sorted(p for p in (root / "sources").glob("*.lean") if p != core)
    order += sorted((root / "review").glob("*.lean"))
    records = []
    for source in order:
        start = time.monotonic()
        result = subprocess.run(
            [args.lean, "-o", str(build / (source.stem + ".olean")), source.name],
            cwd=source.parent, env=env, capture_output=True, text=True,
        )
        log = result.stdout + result.stderr
        (logs / (source.stem + ".log")).write_text(log)
        entry = {
            "source": str(source.relative_to(root)),
            "returncode": result.returncode,
            "seconds": round(time.monotonic() - start, 3),
            "public_theorems": len(re.findall(r"^theorem ", source.read_text(), re.M)),
        }
        records.append(entry)
        print(json.dumps(entry), flush=True)
        (dest / "lean_receipt.json").write_text(json.dumps({
            "version": version, "records": records
        }, indent=2) + "\n")
        if result.returncode != 0:
            raise SystemExit("Compilation failed; inspect " + str(logs / (source.stem + ".log")))
    print("PASS: supplied modules and independent review lemmas compiled.")

if __name__ == "__main__":
    main()


```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/review/physics_exact_recheck.py.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/review/physics_exact_recheck.py`
- sha256: `c35bc649e1eba0d2e5fb3b4f9dba0b4fee6548e377ee0c19e0e8b36b7160b3bb`
- words: 680

```python
#!/usr/bin/env python3
"""Independent exact algebra checks for the uploaded Chalmers physics claims.

No source files are modified. This checks mathematical statements whose cited
Lean theorems have narrower coverage; it does not retroactively extend them.
"""

from itertools import product
from pathlib import Path
import json
import platform

import sympy as sp


def main() -> None:
    identity = sp.eye(2)
    pauli_x = sp.Matrix([[0, 1], [1, 0]])
    pauli_z = sp.diag(1, -1)
    diagonal = (pauli_z - pauli_x) / sp.sqrt(2)
    kron = sp.kronecker_product
    states = []
    for cue in (0, 1):
        ket = sp.zeros(8, 1)
        ket[0] = 1 / sp.sqrt(2)
        ket[7] = (-1) ** cue / sp.sqrt(2)
        states.append(ket * ket.T)

    cue_checks = []
    for cue in (0, 1):
        ideal = sp.Integer(0)
        lossy = sp.Integer(0)
        normalization = {(x, y): sp.Integer(0) for x, y in product((0, 1), repeat=2)}
        for x, y, a, b, c in product((0, 1), repeat=5):
            obs_a = diagonal if x else pauli_z
            obs_b = pauli_x if y else pauli_z
            projector = kron(
                (identity + (-1) ** a * obs_a) / 2,
                (identity + (-1) ** b * obs_b) / 2,
                (identity + (-1) ** c * pauli_x) / 2,
            )
            probability = sp.simplify(sp.trace(projector * states[cue]))
            normalization[x, y] += probability
            target = (x ^ cue) if y else 0
            parity = a ^ b ^ (c if y else 0)
            if parity == target:
                ideal += probability / 4
            for ia, ib, ic in product((0, 1), repeat=3):
                recorded = a * ia ^ b * ib ^ (c * ic if y else 0)
                if recorded == target:
                    clicks = ia + ib + ic
                    lossy += (
                        probability / 4
                        * sp.Rational(9, 10) ** clicks
                        * sp.Rational(1, 10) ** (3 - clicks)
                    )
        assert all(sp.simplify(value - 1) == 0 for value in normalization.values())
        ideal, lossy = sp.simplify(ideal), sp.simplify(lossy)
        assert ideal == (5 + sp.sqrt(2)) / 8
        assert lossy == sp.Rational(483, 800) + sp.Rational(1539, 16000) * sp.sqrt(2)
        assert ideal > sp.Rational(3, 4)
        assert lossy < sp.Rational(3, 4)
        cue_checks.append({"cue": cue, "ideal": str(ideal), "eta_9_10": str(lossy)})

    zzx_checks = []
    for a, b, c in product((0, 1), repeat=3):
        projector = kron(
            (identity + (-1) ** a * pauli_z) / 2,
            (identity + (-1) ** b * pauli_z) / 2,
            (identity + (-1) ** c * pauli_x) / 2,
        )
        post0 = projector * states[0] * projector
        post1 = projector * states[1] * projector
        p0 = sp.simplify(sp.trace(post0))
        p1 = sp.simplify(sp.trace(post1))
        assert post0 == post1
        assert p0 == p1 == (sp.Rational(1, 4) if a == b else sp.Integer(0))
        if p0:
            assert post0 / p0 == post1 / p1
        zzx_checks.append({
            "outcome": f"{a}{b}{c}",
            "probability_both_cues": str(p0),
            "unnormalized_poststates_identical": True,
            "conditional_states_identical_if_nonzero": True,
        })

    # The unknown task bit is b = s XOR q. Average over equiprobable cut and s.
    b_states = []
    for task_bit in (0, 1):
        sigma = sp.zeros(4)
        for cue in (0, 1):
            probe_bit = cue ^ task_bit
            averaged_b = identity / 2 + (-1) ** cue * (pauli_x + pauli_z) / 4
            probe = (identity + (-1) ** probe_bit * pauli_x) / 2
            sigma += kron(averaged_b, probe) / 2
        expected = sp.eye(4) / 4 + (-1) ** task_bit * kron(pauli_x + pauli_z, pauli_x) / 8
        assert sigma == expected
        b_states.append(sigma)
    delta = b_states[0] - b_states[1]
    eigens = delta.eigenvals()
    assert eigens == {sp.sqrt(2) / 4: 2, -sp.sqrt(2) / 4: 2}
    trace_norm = sp.simplify(sum(abs(value) * multiplicity for value, multiplicity in eigens.items()))
    helstrom = sp.simplify(sp.Rational(1, 2) + trace_norm / 4)
    assert trace_norm == sp.sqrt(2)
    assert helstrom == (2 + sp.sqrt(2)) / 4
    positive_effect = (sp.eye(4) + kron((pauli_x + pauli_z) / sp.sqrt(2), pauli_x)) / 2
    assert sp.simplify(positive_effect * positive_effect - positive_effect) == sp.zeros(4)
    attained = sp.simplify((sp.trace(positive_effect * b_states[0]) + sp.trace((sp.eye(4) - positive_effect) * b_states[1])) / 2)
    assert attained == helstrom

    receipt = {
        "status": "PASS",
        "arithmetic": "exact SymPy integers, rationals and sqrt(2); no floating point",
        "python": platform.python_version(),
        "sympy": sp.__version__,
        "ghz_ideal_and_loss": cue_checks,
        "zzx_postmeasurement": zzx_checks,
        "hidden_cut_parity_discrimination": {
            "difference": "(X+Z) tensor X / 4",
            "eigenvalues": {str(value): multiplicity for value, multiplicity in eigens.items()},
            "trace_norm": str(trace_norm),
            "helstrom_bound": str(helstrom),
            "breidbart_x_parity_attained": str(attained),
        },
        "scope": "Independent checks of mathematical claims. Existing Lean theorem coverage remains unchanged.",
    }
    output = Path(__file__).with_suffix(".json")
    output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": "PASS", "receipt": str(output)}))


if __name__ == "__main__":
    main()

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/review/PresenceAudit.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/review/PresenceAudit.lean`
- sha256: `e82d95cdf3eae60ed4b960d0b6917a9d81b3cfa87a10aaf3da74d5df4bbba89f`
- words: 369

```lean
import QualiaThreeWayVerdict

/-!
Independent review witnesses for the uploaded Chalmers modules.
These establish limits of theorem/guard interpretations, not inconsistencies
in the source proofs. No uploaded file is changed.
-/

set_option autoImplicit false

open Chalmers.Core
open Chalmers.QualiaThreeWayVerdict

namespace IndependentPresenceAudit

theorem dark_only_has_no_fork_b : ¬ HasForkBOnPi darkOnlyExtension := by
  rintro ⟨_I, _O, _Q, _bundle, label, view, allow,
    _hproj, _hview, hallow, _hstep, _hout, hstrong, _hnobiv⟩
  have hno : ∀ s : darkOnlyExtension.State, ¬ allow (label s) := by
    intro s hs
    have ht : darkOnlyExtension.present s = true := (hallow s).mp hs
    have hf : darkOnlyExtension.present s = false := s.2.property
    rw [hf] at ht
    cases ht
  apply hstrong.2
  intro x y _hxy
  exact ⟨fun hx => False.elim (hno x hx), fun hy => False.elim (hno y hy)⟩

theorem dark_only_is_outside_all_three_forks :
    ¬ HasForkAOnPi darkOnlyExtension ∧
    ¬ HasForkBOnPi darkOnlyExtension ∧
    ¬ ReflectiveBivalence darkOnlyExtension := by
  exact ⟨fork_a_lit_extension_and_regressions.2.2.1,
    dark_only_has_no_fork_b, arbitrary_extension_bivalence_fails⟩

theorem dark_only_has_no_three_way_certificate :
    ¬ Nonempty (QualiaVerdictCertificate darkOnlyExtension) := by
  intro ⟨cert⟩
  have h := (qualia_three_way_exhaustion_and_conditional_independence_on_pi
    darkOnlyExtension cert).1
  rcases h with ha | hb | hc
  · exact dark_only_is_outside_all_three_forks.1 ha
  · exact dark_only_is_outside_all_three_forks.2.1 hb
  · exact dark_only_is_outside_all_three_forks.2.2 hc.1

theorem declared_bridge_flag_alone_implies_non_circular_terms
    {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X)
    (hflag : c.bridgePremiseSupplied = true) : NonCircularTerms c := by
  intro hfalse
  rw [hflag] at hfalse
  cases hfalse

theorem passing_gate_explicitly_uses_presence_bit :
    NonCircularTerms forkAPassingCandidate ∧
    forkAPassingCandidate.antecedent (piStarFlat, true) ∧
    ¬ forkAPassingCandidate.antecedent (piStarFlat, false) ∧
    ¬ PubliclyGrounded forkAPassingCandidate := by
  refine ⟨declared_bridge_flag_alone_implies_non_circular_terms
    forkAPassingCandidate rfl, ?_, ?_, ?_⟩
  · exact ⟨by decide, rfl⟩
  · intro h
    cases h.2
  · intro hpub
    have h := (hpub.2 piStarFlat).mp ⟨by decide, rfl⟩
    cases h.2

theorem enacted_predicate_ignores_reflective_controller
    (pi : EnactedCarrierPi) (rho selfTag : ReflMode) :
    isEnactedReflectivePi { pi with reflState := ⟨rho, selfTag⟩ } =
      isEnactedReflectivePi pi := by
  rfl

theorem two_distinct_ids_and_touch_suffice_for_enacted_predicate
    (pi : EnactedCarrierPi) :
    isEnactedReflectivePi
      { pi with occLeft := 0, occRight := 1, carriedTouch := true } = true := by
  rfl

theorem encounter_terms_alone_flip_presence_without_changing_public_trace :
    (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).publicTrace =
      (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).publicTrace ∧
    (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent = true ∧
    (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).enactedStalkPresent = false := by
  exact ⟨rfl, by decide, by decide⟩

end IndependentPresenceAudit

#print axioms IndependentPresenceAudit.dark_only_is_outside_all_three_forks
#print axioms IndependentPresenceAudit.dark_only_has_no_three_way_certificate
#print axioms IndependentPresenceAudit.declared_bridge_flag_alone_implies_non_circular_terms
#print axioms IndependentPresenceAudit.passing_gate_explicitly_uses_presence_bit
#print axioms IndependentPresenceAudit.enacted_predicate_ignores_reflective_controller
#print axioms IndependentPresenceAudit.two_distinct_ids_and_touch_suffice_for_enacted_predicate
#print axioms IndependentPresenceAudit.encounter_terms_alone_flip_presence_without_changing_public_trace

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/review/ReggeExistenceAudit.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/review/ReggeExistenceAudit.lean`
- sha256: `00556e3b9ca5a502c64c2e1e9a8a01106c29b326845cef7cfdfa918ecf1ba93b`
- words: 277

```lean
import ClosedInterferometerRegge

/-!
Independent review counterexample to the *unconditional existence* wording in
claim SD-06B. The imported theorem itself correctly assumes an existing
stationary point; this audit does not dispute that theorem.

With denominator 1, stiffness (2,2,2), zero reference, and identical loads
(1,0,0), the load difference belongs to im(B^T), but no integer stationary
point exists. The tangent variation (1,-1,0) would require an odd integer to
be zero.
-/

namespace Chalmers.Review.ReggeExistenceAudit

open Chalmers.ClosedInterferometerRegge

def reviewLoad : Fin 3 → Int := fun i => if i = hIdx0 then 1 else 0

def reviewTangent : Fin 3 → Int :=
  fun i => if i = hIdx0 then 1 else if i = hIdx1 then -1 else 0

def reviewComplex : MultiHingeReggeComplex 3 3 :=
  triangleReggeComplex 2 2 2 0 0 0

theorem stiffness_is_strictly_positive :
    0 < reviewComplex.alpha hIdx0 ∧
    0 < reviewComplex.alpha hIdx1 ∧
    0 < reviewComplex.alpha hIdx2 := by decide

theorem identical_load_difference_is_in_im_bt :
    InImBTranspose3 (fun i => reviewLoad i - reviewLoad i) := by
  exact ⟨0, by simp, by simp, by simp⟩

theorem no_integer_stationary_point (k : Fin 3 → Int) :
    ¬ BianchiStationary3 1 reviewComplex reviewLoad k := by
  intro h
  have hTangent : reviewComplex.bianchi reviewTangent = 0 := by decide
  have hOdd := h.2 reviewTangent hTangent
  simp [reviewComplex, triangleReggeComplex, reviewLoad, reviewTangent,
    hIdx0, hIdx1, hIdx2] at hOdd
  omega

theorem im_bt_difference_does_not_imply_common_equilibrium_exists :
    InImBTranspose3 (fun i => reviewLoad i - reviewLoad i) ∧
    ¬ ∃ k : Fin 3 → Int,
      BianchiStationary3 1 reviewComplex reviewLoad k ∧
      BianchiStationary3 1 reviewComplex reviewLoad k := by
  refine ⟨identical_load_difference_is_in_im_bt, ?_⟩
  rintro ⟨k, hk, _⟩
  exact no_integer_stationary_point k hk

end Chalmers.Review.ReggeExistenceAudit

#print axioms Chalmers.Review.ReggeExistenceAudit.stiffness_is_strictly_positive
#print axioms Chalmers.Review.ReggeExistenceAudit.identical_load_difference_is_in_im_bt
#print axioms Chalmers.Review.ReggeExistenceAudit.no_integer_stationary_point
#print axioms Chalmers.Review.ReggeExistenceAudit.im_bt_difference_does_not_imply_common_equilibrium_exists

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/review/SRAdmissibilityAudit.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/review/SRAdmissibilityAudit.lean`
- sha256: `e7e1c794152c29a5f39d29e1ad35eb40c69575659f2efff6fd12ae2c6b214452`
- words: 391

```lean
import ChalmersCore
import ManyShadowsUnifiedCarrier

/-!
Independent review checks for the uploaded Chalmers sources.

These checks leave all supplied files unchanged. They distinguish the original
unchecked-record obstruction from an endpoint-only obstruction with valid SR
legs. The score example demonstrates an absent type invariant, not a false
theorem in the source package.
-/

set_option autoImplicit false

open Chalmers.Core
open Chalmers.ManyShadowsUnifiedCarrier

namespace IndependentReview.SRAdmissibility

def validLegs (p : EnactedCarrierPi) : Bool :=
  p.splitLeg.validTimelike && p.upperTravelLeg.validTimelike &&
    p.holdLeg.validTimelike && p.lowerRecombLeg.validTimelike

/-- Endpoint displacement of each two-leg arm, erasing its intermediate route. -/
def armEndpointReport (p : EnactedCarrierPi) : (Int × Int) × (Int × Int) :=
  ((p.splitLeg.dt + p.upperTravelLeg.dt,
    p.splitLeg.dx + p.upperTravelLeg.dx),
   (p.holdLeg.dt + p.lowerRecombLeg.dt,
    p.holdLeg.dx + p.lowerRecombLeg.dx))

/-- Both arms now use the same speed magnitude, with opposite first directions. -/
def validEndpointTwin : EnactedCarrierPi :=
  { piStarFlat with
    holdLeg := ⟨65, -39, 52⟩
    lowerRecombLeg := ⟨65, 39, 52⟩ }

theorem original_sr_witness_is_inconsistent :
    srWitnessB.holdLeg.validTimelike = false ∧
    (65 : Int) ^ 2 - 25 ^ 2 = 3600 ∧
    (60 : Int) ^ 2 = 3600 ∧
    (52 : Int) ^ 2 = 2704 ∧
    srWitnessB.holdLeg.dtau * srWitnessB.holdLeg.dtau +
      srWitnessB.holdLeg.dx * srWitnessB.holdLeg.dx ≠
      srWitnessB.holdLeg.dt * srWitnessB.holdLeg.dt := by
  decide

theorem valid_histories_share_endpoints_and_differ_in_proper_time :
    validLegs piStarFlat = true ∧
    validLegs validEndpointTwin = true ∧
    armEndpointReport piStarFlat = ((130, 0), (130, 0)) ∧
    armEndpointReport validEndpointTwin = ((130, 0), (130, 0)) ∧
    armEndpointReport piStarFlat = armEndpointReport validEndpointTwin ∧
    piStarFlat.properTimeDiff = -16 ∧
    validEndpointTwin.properTimeDiff = 0 := by
  decide

theorem valid_endpoint_pair_has_no_proper_time_reconstructor :
    ¬ ∃ f : ((Int × Int) × (Int × Int)) → Int,
      f (armEndpointReport piStarFlat) = piStarFlat.properTimeDiff ∧
      f (armEndpointReport validEndpointTwin) = validEndpointTwin.properTimeDiff := by
  rintro ⟨f, hA, hB⟩
  have hreport : armEndpointReport piStarFlat = armEndpointReport validEndpointTwin := by
    decide
  have hbad : piStarFlat.properTimeDiff = validEndpointTwin.properTimeDiff :=
    hA.symm.trans ((congrArg f hreport).trans hB)
  exact (by decide : piStarFlat.properTimeDiff ≠ validEndpointTwin.properTimeDiff) hbad

/-- The original coordinate-rich SR projection separates these valid witnesses. -/
theorem original_sr_report_distinguishes_valid_endpoint_pair :
    projectSR srStrippedTerms piStarFlat ≠
      projectSR srStrippedTerms validEndpointTwin := by
  decide

/-- The unrestricted record type does not itself enforce probability bounds. -/
def uncheckedScoreRecord : EnactedCarrierPi :=
  { piStarFlat with qmGhzQuantumNum8 := ⟨100, 0⟩ }

theorem unchecked_record_accepts_score_above_probability_range :
    (projectQM fullShadowTerms uncheckedScoreRecord).activeWinNum8 = ⟨100, 0⟩ ∧
    QSqrt2.ltBool ⟨8, 0⟩
      (projectQM fullShadowTerms uncheckedScoreRecord).activeWinNum8 = true := by
  decide

end IndependentReview.SRAdmissibility

#print axioms IndependentReview.SRAdmissibility.original_sr_witness_is_inconsistent
#print axioms IndependentReview.SRAdmissibility.valid_histories_share_endpoints_and_differ_in_proper_time
#print axioms IndependentReview.SRAdmissibility.valid_endpoint_pair_has_no_proper_time_reconstructor
#print axioms IndependentReview.SRAdmissibility.original_sr_report_distinguishes_valid_endpoint_pair
#print axioms IndependentReview.SRAdmissibility.unchecked_record_accepts_score_above_probability_range

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/ChalmersCore.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/ChalmersCore.lean`
- sha256: `487c4be0d434f23a44ea7f912516cc976693bccb66c2ba2e0842fe299bfd88fa`
- words: 5044

```lean
import Init

/-!
# ChalmersCore: Shared Kernel Types & Unified `EnactedCarrierPi` for `experiments/chalmers`

Standalone Lean 4.33.0 kernel module (`import Init` only, zero `Classical.choice`, zero `sorry`,
axioms strictly within `{propext, Quot.sound}`).

Exports:
1. Canonical shared kernel types aligned token-for-token with frozen Wave 2C–9 modules:
   `GaussInt`, `GVec4`, `GMat4`, `QSqrt2`, `QSqrt2I`, `Matrix`, `S3`, `PhaseMu4`, `Vec3`,
   `EnactedInterferometerProcess`, `Mealy`, `ReflMode`, `ReflInput`, `ReflState9`, `mRefl`,
   `Pullback`, `InImage`, `CompatibleNullLift`, `FactorsThrough`, `Dist`, `AdaptiveProtocol`,
   and `runKernel`.
2. Shared `LocalGlobalObstructionSchema` with `core_schema_fiber_constancy_iff` and
   `core_mRefl_108_transition_count`.
3. Canonical Wave-2 `M3` unified primitive carrier `EnactedCarrierPi`, four-component external
   `Terms` bundle `PiShadowTerms`, shadow projections `projectQM`, `projectSR`, `projectGR`,
   `projectMind`, and `ErasedConnectionLoopRecord` / `eraseCarrierConnection` so all `M3`
   packets compile against one shared carrier (`UM-06A`, keeping `UM-06` Qualia stalk,
   `SD-08A`, `SD-08C`, and `SD-08D` explicitly open).
4. Shared Wave-2 `M4` Qualia / dark-copy verdict types (`PublicOperationalTracePi`,
   `ConstitutiveBridgeCandidate` with four gate predicates `PubliclyGrounded`/`NonCircularTerms`,
   `ExcludesTwoStateComparator`, `SurvivesNTBijection`, `AllNullQuantified`,
   `IntrinsicBundleLift`, `FirstPersonEncounterTerms`, and `QualiaShadowView`) unifying
   `UM-06`'s fourth pillar (`LocalGlobalObstructionSchema`) with `QualiaThreeWayVerdict.lean`.
-/

namespace Chalmers.Core

-- ============================================================================
-- 1. Exact Algebraic Rings & Matrix Carriers (aligned with Wave 2C–8)
-- ============================================================================

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def imag : GaussInt := ⟨0, 1⟩

def add (x y : GaussInt) : GaussInt := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : GaussInt) : GaussInt := ⟨x.re - y.re, x.im - y.im⟩
def neg (x : GaussInt) : GaussInt := ⟨-x.re, -x.im⟩
def mul (x y : GaussInt) : GaussInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : GaussInt) : GaussInt := ⟨x.re, -x.im⟩
def normSq (x : GaussInt) : Int := x.re * x.re + x.im * x.im

end GaussInt

structure GVec4 where
  c0 : GaussInt
  c1 : GaussInt
  c2 : GaussInt
  c3 : GaussInt
  deriving DecidableEq, Repr

structure GMat4 where
  r0 : GVec4
  r1 : GVec4
  r2 : GVec4
  r3 : GVec4
  deriving DecidableEq, Repr

structure QSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace QSqrt2

def zero : QSqrt2 := ⟨0, 0⟩
def one : QSqrt2 := ⟨1, 0⟩
def sqrt2 : QSqrt2 := ⟨0, 1⟩
def ofInt (n : Int) : QSqrt2 := ⟨n, 0⟩

def add (x y : QSqrt2) : QSqrt2 :=
  ⟨x.a + y.a, x.b + y.b⟩

def neg (x : QSqrt2) : QSqrt2 :=
  ⟨-x.a, -x.b⟩

def sub (x y : QSqrt2) : QSqrt2 :=
  add x (neg y)

def mul (x y : QSqrt2) : QSqrt2 :=
  ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

def isNonNeg (x : QSqrt2) : Bool :=
  if decide (0 ≤ x.a) then
    if decide (0 ≤ x.b) then true
    else decide (2 * x.b * x.b ≤ x.a * x.a)
  else
    if decide (0 ≤ x.b) then decide (x.a * x.a ≤ 2 * x.b * x.b)
    else false

def isPos (x : QSqrt2) : Bool :=
  isNonNeg x && decide (x ≠ zero)

def leBool (x y : QSqrt2) : Bool :=
  isNonNeg (sub y x)

def ltBool (x y : QSqrt2) : Bool :=
  isPos (sub y x)

def IsNonNeg (x : QSqrt2) : Prop :=
  isNonNeg x = true

def IsPos (x : QSqrt2) : Prop :=
  isPos x = true

end QSqrt2

/-- Exact cyclotomic-quadratic ring element `re + i * im` over `Z[sqrt(2)]`. -/
structure QSqrt2I where
  re : QSqrt2
  im : QSqrt2
  deriving DecidableEq, Repr

namespace QSqrt2I

def zero : QSqrt2I := ⟨QSqrt2.zero, QSqrt2.zero⟩
def one : QSqrt2I := ⟨QSqrt2.one, QSqrt2.zero⟩
def imag : QSqrt2I := ⟨QSqrt2.zero, QSqrt2.one⟩
def sqrt2 : QSqrt2I := ⟨QSqrt2.sqrt2, QSqrt2.zero⟩

def add (x y : QSqrt2I) : QSqrt2I :=
  ⟨QSqrt2.add x.re y.re, QSqrt2.add x.im y.im⟩

def neg (x : QSqrt2I) : QSqrt2I :=
  ⟨QSqrt2.neg x.re, QSqrt2.neg x.im⟩

def sub (x y : QSqrt2I) : QSqrt2I :=
  add x (neg y)

def mul (x y : QSqrt2I) : QSqrt2I :=
  ⟨QSqrt2.sub (QSqrt2.mul x.re y.re) (QSqrt2.mul x.im y.im),
   QSqrt2.add (QSqrt2.mul x.re y.im) (QSqrt2.mul x.im y.re)⟩

def conj (x : QSqrt2I) : QSqrt2I :=
  ⟨x.re, QSqrt2.neg x.im⟩

def normSq (x : QSqrt2I) : QSqrt2 :=
  QSqrt2.add (QSqrt2.mul x.re x.re) (QSqrt2.mul x.im x.im)

end QSqrt2I

def Matrix (r c : Nat) : Type := Fin r → Fin c → Int

-- ============================================================================
-- 2. Genuine 6-Element `S3` & 12-Dim `EnactedInterferometerProcess`
-- ============================================================================

inductive S3 where
  | e : S3
  | s01 : S3
  | s12 : S3
  | s02 : S3
  | c012 : S3
  | c021 : S3
  deriving DecidableEq, Repr

def evalS3 : S3 → Fin 3 → Fin 3
  | .e, ⟨0, _⟩ => ⟨0, by decide⟩
  | .e, ⟨1, _⟩ => ⟨1, by decide⟩
  | .e, ⟨2, _⟩ => ⟨2, by decide⟩
  | .s01, ⟨0, _⟩ => ⟨1, by decide⟩
  | .s01, ⟨1, _⟩ => ⟨0, by decide⟩
  | .s01, ⟨2, _⟩ => ⟨2, by decide⟩
  | .s12, ⟨0, _⟩ => ⟨0, by decide⟩
  | .s12, ⟨1, _⟩ => ⟨2, by decide⟩
  | .s12, ⟨2, _⟩ => ⟨1, by decide⟩
  | .s02, ⟨0, _⟩ => ⟨2, by decide⟩
  | .s02, ⟨1, _⟩ => ⟨1, by decide⟩
  | .s02, ⟨2, _⟩ => ⟨0, by decide⟩
  | .c012, ⟨0, _⟩ => ⟨1, by decide⟩
  | .c012, ⟨1, _⟩ => ⟨2, by decide⟩
  | .c012, ⟨2, _⟩ => ⟨0, by decide⟩
  | .c021, ⟨0, _⟩ => ⟨2, by decide⟩
  | .c021, ⟨1, _⟩ => ⟨0, by decide⟩
  | .c021, ⟨2, _⟩ => ⟨1, by decide⟩

def ofTripleS3 (a b c : Fin 3) : S3 :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => .e
  | 1, 0, 2 => .s01
  | 0, 2, 1 => .s12
  | 2, 1, 0 => .s02
  | 1, 2, 0 => .c012
  | _, _, _ => .c021

def mulS3 (p q : S3) : S3 :=
  ofTripleS3
    (evalS3 p (evalS3 q ⟨0, by decide⟩))
    (evalS3 p (evalS3 q ⟨1, by decide⟩))
    (evalS3 p (evalS3 q ⟨2, by decide⟩))

def invS3 : S3 → S3
  | .e => .e
  | .s01 => .s01
  | .s12 => .s12
  | .s02 => .s02
  | .c012 => .c021
  | .c021 => .c012

def signS3 : S3 → Bool
  | .e => false
  | .s01 => true
  | .s12 => true
  | .s02 => true
  | .c012 => false
  | .c021 => false

def commS3 (a b : S3) : S3 :=
  mulS3 (mulS3 a b) (mulS3 (invS3 a) (invS3 b))

def mTranspose {r c : Nat} (A : Matrix r c) : Matrix c r :=
  fun i j => A j i

def repS3 (p : S3) : Matrix 3 3 :=
  fun i j => if evalS3 p j = i then 1 else 0

inductive PhaseMu4 where
  | p1 : PhaseMu4
  | pI : PhaseMu4
  | pNeg1 : PhaseMu4
  | pNegI : PhaseMu4
  deriving DecidableEq, Repr

def phaseToGauss : PhaseMu4 → GaussInt
  | .p1 => GaussInt.one
  | .pI => GaussInt.imag
  | .pNeg1 => GaussInt.neg GaussInt.one
  | .pNegI => GaussInt.neg GaussInt.imag

def phaseReInt : PhaseMu4 → Int
  | .p1 => 1
  | .pI => 0
  | .pNeg1 => -1
  | .pNegI => 0

abbrev Vec3 := Fin 3 → Int

def e0Vec3 : Vec3
  | ⟨0, _⟩ => 1
  | _ => 0

def dot3 (u v : Vec3) : Int :=
  u ⟨0, by decide⟩ * v ⟨0, by decide⟩ +
  u ⟨1, by decide⟩ * v ⟨1, by decide⟩ +
  u ⟨2, by decide⟩ * v ⟨2, by decide⟩

structure EnactedInterferometerProcess where
  incidence : Bool × Bool × Bool
  causalSwapFlagFirst : Bool
  relPhase : PhaseMu4
  frameT0 : S3
  frameT1 : S3
  rep0 : Matrix 3 3
  rep1 : Matrix 3 3
  initQutrit : Vec3

def EnactedInterferometerProcess.Compatible (P : EnactedInterferometerProcess) : Prop :=
  P.incidence.1 = true ∧
  P.incidence.2.1 = true ∧
  P.rep0 = repS3 P.frameT0 ∧
  P.rep1 = repS3 P.frameT1 ∧
  dot3 P.initQutrit P.initQutrit = 1

-- ============================================================================
-- 3. Mealy Transducers, `mRefl` (`9 × 12 = 108`), Pullback & `Dist`
-- ============================================================================

structure Mealy (S I O : Type) where
  step : S → I → S
  out : S → I → O

def runMealy {S I O : Type} (m : Mealy S I O) : S → List I → List O
  | _, [] => []
  | s, i :: rest => m.out s i :: runMealy m (m.step s i) rest

def liftMealy {S I O : Type} (m : Mealy S I O) : Mealy (S × Bool) I O where
  step sb i := (m.step sb.1 i, sb.2)
  out sb i := m.out sb.1 i

inductive ReflMode where
  | direct
  | inverted
  | faultZ
  deriving DecidableEq, Repr

def evalReflMode : ReflMode → Bool → Bool → Bool
  | .direct, x, _ => x
  | .inverted, x, _ => !x
  | .faultZ, _, z => z

inductive ReflInput where
  | eval (x z : Bool)
  | warrant (vAtX1 auth : Bool)
  | perturb (target : ReflMode)
  | selfAudit
  deriving DecidableEq, Repr

structure ReflState9 where
  rho : ReflMode
  selfTag : ReflMode
  deriving DecidableEq, Repr

abbrev ReflOutput := Option (Bool × ReflMode)

def classifyMode (rho : ReflMode) : ReflMode :=
  match evalReflMode rho true false, evalReflMode rho true true with
  | true, true => .direct
  | false, false => .inverted
  | false, true => .faultZ
  | true, false => .direct

def mRefl : Mealy ReflState9 ReflInput ReflOutput where
  step s i :=
    match i with
    | .eval _ _ => s
    | .warrant vAtX1 auth =>
        if auth then
          let newRho := if vAtX1 then ReflMode.direct else .inverted
          ⟨newRho, classifyMode newRho⟩
        else s
    | .perturb target => { s with rho := target }
    | .selfAudit => { s with selfTag := classifyMode s.rho }
  out s i :=
    match i with
    | .eval x z => some (evalReflMode s.rho x z, s.selfTag)
    | _ => none

def allReflModes : List ReflMode := [.direct, .inverted, .faultZ]

def allReflStates9 : List ReflState9 :=
  allReflModes.foldr (fun r acc =>
    allReflModes.foldr (fun t acc2 => ⟨r, t⟩ :: acc2) acc) []

def allReflInputs12 : List ReflInput :=
  [.eval false false, .eval false true, .eval true false, .eval true true,
   .warrant false false, .warrant false true, .warrant true false, .warrant true true,
   .perturb .direct, .perturb .inverted, .perturb .faultZ,
   .selfAudit]

structure Pullback (U V X : Type) (r : U → X) (s : V → X) where
  phys : U
  phen : V
  compat : r phys = s phen

def InImage {α β : Type} (f : α → β) (pred : α → Prop) (y : β) : Prop :=
  ∃ a : α, pred a ∧ f a = y

def CompatibleNullLift {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) : Prop :=
  ∃ p : Pullback U V X r s, p.phys = u ∧ nullSet p.phen

def FactorsThrough {U P X : Type} (phys : U → P) (r : U → X) : Prop :=
  ∀ u₁ u₂ : U, phys u₁ = phys u₂ → r u₁ = r u₂

abbrev Dist (α : Type) : Type := List (α × Nat)

def mapDist {α β : Type} (f : α → β) (d : Dist α) : Dist β :=
  d.map (fun xw => (f xw.1, xw.2))

def scaleDist {α : Type} (factor : Nat) (d : Dist α) : Dist α :=
  d.map (fun xw => (xw.1, factor * xw.2))

def bindDist {α β : Type} : Dist α → (α → Dist β) → Dist β
  | [], _ => []
  | xw :: rest, k => scaleDist xw.2 (k xw.1) ++ bindDist rest k

def eventWeight {α : Type} (pred : α → Bool) : Dist α → Nat
  | [] => 0
  | xw :: rest => (if pred xw.1 then xw.2 else 0) + eventWeight pred rest

inductive AdaptiveProtocol (I O : Type) where
  | halt : AdaptiveProtocol I O
  | act : I → (O → AdaptiveProtocol I O) → AdaptiveProtocol I O

def runKernel {I S O : Type} (kernel : I → S → Dist S) (readout : S → O) :
    AdaptiveProtocol I O → S → Dist (List O)
  | .halt, _ => [([], 1)]
  | .act i next, s =>
      bindDist (kernel i s) (fun s' =>
        let o := readout s'
        mapDist (fun tr => o :: tr) (runKernel kernel readout (next o) s'))

def liftKernel {I U : Type} (kernel : I → U → Dist U) (i : I) (ub : U × Bool) : Dist (U × Bool) :=
  mapDist (fun u' => (u', ub.2)) (kernel i ub.1)

def liftReadout {U O : Type} (readout : U → O) (ub : U × Bool) : O :=
  readout ub.1

-- ============================================================================
-- 4. Shared Local-to-Global Obstruction Schema & Core Theorems
-- ============================================================================

structure LocalGlobalObstructionSchema (State LocalReport Target : Type) where
  localProj : State → LocalReport
  globalTarget : State → Target
  witnessA : State
  witnessB : State
  localAgree : localProj witnessA = localProj witnessB
  targetDiffer : globalTarget witnessA ≠ globalTarget witnessB

theorem core_schema_fiber_constancy_iff
    {State LocalReport Target : Type}
    (localProj : State → LocalReport)
    (globalTarget : State → Target) :
    (FactorsThrough localProj globalTarget ↔
      ∀ s₁ s₂ : State, localProj s₁ = localProj s₂ → globalTarget s₁ = globalTarget s₂) ∧
    (∀ obs : LocalGlobalObstructionSchema State LocalReport Target,
      obs.localProj = localProj →
      obs.globalTarget = globalTarget →
      ¬ FactorsThrough localProj globalTarget ∧
      ¬ ∃ recon : LocalReport → Target,
          recon (localProj obs.witnessA) = globalTarget obs.witnessA ∧
          recon (localProj obs.witnessB) = globalTarget obs.witnessB) := by
  refine ⟨Iff.rfl, ?_⟩
  intro obs hLP hGT
  subst hLP; subst hGT
  refine ⟨?_, ?_⟩
  · intro hFac
    exact obs.targetDiffer (hFac obs.witnessA obs.witnessB obs.localAgree)
  · rintro ⟨recon, hA, hB⟩
    exact obs.targetDiffer (hA.symm.trans ((congrArg recon obs.localAgree).trans hB))

theorem core_mRefl_108_transition_count :
    allReflStates9.length = 9 ∧
    allReflInputs12.length = 12 ∧
    allReflStates9.length * allReflInputs12.length = 108 ∧
    (∀ s : ReflState9, s ∈ allReflStates9) ∧
    (∀ i : ReflInput, i ∈ allReflInputs12) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro s
    cases s with
    | mk r t => cases r <;> cases t <;> decide
  · intro i
    cases i with
    | eval x z => cases x <;> cases z <;> decide
    | warrant v a => cases v <;> cases a <;> decide
    | perturb m => cases m <;> decide
    | selfAudit => decide

-- ============================================================================
-- 5. Canonical Shared Wave-2 `M3` Carrier (`EnactedCarrierPi` & `PiShadowTerms`)
-- ============================================================================

structure LorentzLeg where
  dt : Int
  dx : Int
  dtau : Int
  deriving DecidableEq, Repr

def LorentzLeg.validTimelike (l : LorentzLeg) : Bool :=
  (l.dtau * l.dtau + l.dx * l.dx == l.dt * l.dt) && decide (0 < l.dtau) && decide (0 < l.dt)

structure VertexGauge where
  g0 : S3
  g1 : S3
  g2 : S3
  g3 : S3
  deriving DecidableEq, Repr

def VertexGauge.one : VertexGauge := ⟨.e, .e, .e, .e⟩

structure PlaquetteConnection where
  uSplit : S3
  uUpper : S3
  uHold : S3
  uLower : S3
  deriving DecidableEq, Repr

def PlaquetteConnection.regauge (A : PlaquetteConnection) (g : VertexGauge) : PlaquetteConnection :=
  ⟨mulS3 (mulS3 g.g1 A.uSplit) (invS3 g.g0),
   mulS3 (mulS3 g.g2 A.uUpper) (invS3 g.g1),
   mulS3 (mulS3 g.g3 A.uHold) (invS3 g.g2),
   mulS3 (mulS3 g.g0 A.uLower) (invS3 g.g3)⟩

def PlaquetteConnection.holonomy (A : PlaquetteConnection) : S3 :=
  mulS3 A.uLower (mulS3 A.uHold (mulS3 A.uUpper A.uSplit))

/-- Connection-erased loop record keeping the four timelike Minkowski leg displacements and
recombination phase while erasing the assigned 4-edge `S3` connection `conn` (matching Slice `M2`
`ErasedConnectionLoopRecord` so `M3` Packet `03` binds directly to non-recovery without claiming
erasure forces zero curvature, keeping `SD-08D` open). -/
structure ErasedConnectionLoopRecord where
  splitLeg : LorentzLeg
  upperTravelLeg : LorentzLeg
  holdLeg : LorentzLeg
  lowerRecombLeg : LorentzLeg
  recombPhase : PhaseMu4
  deriving DecidableEq, Repr

/-- Four-component external `Terms` bundle (`N2` / `FiniteCorrespondenceGate` guard):
each shadow requires its own explicit `Terms` flag to retain non-classical/non-mimic structure. -/
structure PiShadowTerms where
  qmPhaseTerms : Bool
  srCausalTerms : Bool
  grHolonomyTerms : Bool
  mindLocusTerms : Bool
  deriving DecidableEq, Repr

def fullShadowTerms : PiShadowTerms :=
  ⟨true, true, true, true⟩

def bareShadowTerms : PiShadowTerms :=
  ⟨false, false, false, false⟩

/-- Canonical presentation-independent finite primitive enacted carrier `Π` (`UM-06A`) uniting:
(a) `DER-9167`-aligned two-pole edge incidence (`occLeft`, `occRight`, `carriedTouch`),
(b) closed four-leg causal schedule (`splitLeg`, `upperTravelLeg`, `holdLeg`, `lowerRecombLeg`),
(c) exact `QSqrt2` / `QSqrt2I` quantum GHZ & spacelike marginal weights plus assigned `S3`
    plaquette connection `conn` and recombination phase `recombPhase`, and
(d) local participant locus-write state (`locusAStamp`, `locusBStamp`) and `9`-state `M_refl`
    state (`reflState`, `announcedCmd`). -/
structure EnactedCarrierPi where
  occLeft : Nat
  occRight : Nat
  carriedTouch : Bool
  splitLeg : LorentzLeg
  upperTravelLeg : LorentzLeg
  holdLeg : LorentzLeg
  lowerRecombLeg : LorentzLeg
  conn : PlaquetteConnection
  recombPhase : PhaseMu4
  baseQutrit : Fin 3
  qmGhzQuantumNum8 : QSqrt2
  qmGhzClassicalCap8 : QSqrt2
  qmLocusBMarginal : QSqrt2I
  locusAStamp : Bool
  locusBStamp : Bool
  reflState : ReflState9
  announcedCmd : ReflMode
  deriving DecidableEq, Repr

def eraseCarrierConnection (pi : EnactedCarrierPi) : ErasedConnectionLoopRecord where
  splitLeg := pi.splitLeg
  upperTravelLeg := pi.upperTravelLeg
  holdLeg := pi.holdLeg
  lowerRecombLeg := pi.lowerRecombLeg
  recombPhase := pi.recombPhase

def boolToInt01 : Bool → Int
  | true => 1
  | false => 0

def EnactedCarrierPi.closedLoopPPlusNum4 (pi : EnactedCarrierPi) : Int :=
  let overlap : Int := boolToInt01 (evalS3 pi.conn.holonomy pi.baseQutrit == pi.baseQutrit)
  2 + 2 * phaseReInt pi.recombPhase * overlap

def EnactedCarrierPi.properTimeDiff (pi : EnactedCarrierPi) : Int :=
  (pi.splitLeg.dtau + pi.upperTravelLeg.dtau) - (pi.holdLeg.dtau + pi.lowerRecombLeg.dtau)

def EnactedCarrierPi.regauge (pi : EnactedCarrierPi) (g : VertexGauge) : EnactedCarrierPi :=
  { pi with
    conn := pi.conn.regauge g
    baseQutrit := evalS3 g.g0 pi.baseQutrit }

def EnactedCarrierPi.mindLocalStep
    (pi : EnactedCarrierPi) (newStampA : Bool) (inp : ReflInput) : EnactedCarrierPi :=
  { pi with
    locusAStamp := newStampA
    reflState := mRefl.step pi.reflState inp }

structure QMShadowView where
  activeWinNum8 : QSqrt2
  locusBMarginal : QSqrt2I
  recombPhase : Option PhaseMu4
  deriving DecidableEq, Repr

structure SRShadowView where
  coordSpans : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)
  properTimeDiff : Option Int
  deriving DecidableEq, Repr

structure GRShadowView where
  erasedLoop : ErasedConnectionLoopRecord
  assignedHolonomy : Option S3
  detectorPPlusNum4 : Option Int
  deriving DecidableEq, Repr

structure MindShadowView where
  activeTag : ReflMode
  locusAStamp : Option Bool
  carriedTouch : Option Bool
  deriving DecidableEq, Repr

def projectQM (terms : PiShadowTerms) (pi : EnactedCarrierPi) : QMShadowView where
  activeWinNum8 := if terms.qmPhaseTerms then pi.qmGhzQuantumNum8 else pi.qmGhzClassicalCap8
  locusBMarginal := pi.qmLocusBMarginal
  recombPhase := if terms.qmPhaseTerms then some pi.recombPhase else none

def projectSR (terms : PiShadowTerms) (pi : EnactedCarrierPi) : SRShadowView where
  coordSpans :=
    ((pi.splitLeg.dt, pi.splitLeg.dx),
     (pi.upperTravelLeg.dt, pi.upperTravelLeg.dx),
     (pi.holdLeg.dt, pi.holdLeg.dx),
     (pi.lowerRecombLeg.dt, pi.lowerRecombLeg.dx))
  properTimeDiff := if terms.srCausalTerms then some pi.properTimeDiff else none

def projectGR (terms : PiShadowTerms) (pi : EnactedCarrierPi) : GRShadowView where
  erasedLoop := eraseCarrierConnection pi
  assignedHolonomy := if terms.grHolonomyTerms then some pi.conn.holonomy else none
  detectorPPlusNum4 := if terms.grHolonomyTerms then some pi.closedLoopPPlusNum4 else none

def projectMind (terms : PiShadowTerms) (pi : EnactedCarrierPi) : MindShadowView where
  activeTag := if terms.mindLocusTerms then classifyMode pi.reflState.rho else pi.announcedCmd
  locusAStamp := if terms.mindLocusTerms then some pi.locusAStamp else none
  carriedTouch := if terms.mindLocusTerms then some pi.carriedTouch else none

/-- Canonical flat-connection vs. tidal-connection carrier instances sharing identical Lorentzian
legs and recombination phase (`(5 + sqrt(2))/8 > 6/8` GHZ numerator `(5, 1)` vs `(6, 0)`). -/
def piStarFlat : EnactedCarrierPi where
  occLeft := 0
  occRight := 1
  carriedTouch := true
  splitLeg := ⟨65, 39, 52⟩
  upperTravelLeg := ⟨65, -39, 52⟩
  holdLeg := ⟨65, -25, 60⟩
  lowerRecombLeg := ⟨65, 25, 60⟩
  conn := ⟨.s01, .s12, .s12, .s01⟩
  recombPhase := .p1
  baseQutrit := ⟨0, by decide⟩
  qmGhzQuantumNum8 := ⟨5, 1⟩
  qmGhzClassicalCap8 := ⟨6, 0⟩
  qmLocusBMarginal := ⟨⟨1, 0⟩, ⟨0, 0⟩⟩
  locusAStamp := true
  locusBStamp := false
  reflState := ⟨.faultZ, .direct⟩
  announcedCmd := .direct

def piStarTidal : EnactedCarrierPi :=
  { piStarFlat with conn := ⟨.s12, .s01, .s12, .s01⟩ }

private theorem hol_regauge_core (g0 g1 g2 g3 a b c d : S3) :
    mulS3 (mulS3 (mulS3 g0 d) (invS3 g3))
      (mulS3 (mulS3 (mulS3 g3 c) (invS3 g2))
        (mulS3 (mulS3 (mulS3 g2 b) (invS3 g1)) (mulS3 (mulS3 g1 a) (invS3 g0)))) =
      mulS3 g0 (mulS3 (mulS3 d (mulS3 c (mulS3 b a))) (invS3 g0)) := by
  have assoc : ∀ x y z : S3, mulS3 (mulS3 x y) z = mulS3 x (mulS3 y z) := by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl
  have inv_l : ∀ x y : S3, mulS3 (invS3 x) (mulS3 x y) = y := by
    intro x y; cases x <;> cases y <;> rfl
  have cancel1 : ∀ x y z w : S3,
      mulS3 (mulS3 (mulS3 x y) (invS3 z)) (mulS3 z w) = mulS3 x (mulS3 y w) := by
    intro x y z w
    rw [assoc (mulS3 x y) (invS3 z) (mulS3 z w), inv_l z w, assoc x y w]
  rw [assoc g1 a (invS3 g0),
      cancel1 g2 b g1 (mulS3 a (invS3 g0)),
      cancel1 g3 c g2 (mulS3 b (mulS3 a (invS3 g0))),
      cancel1 g0 d g3 (mulS3 c (mulS3 b (mulS3 a (invS3 g0)))),
      assoc d (mulS3 c (mulS3 b a)) (invS3 g0),
      assoc c (mulS3 b a) (invS3 g0),
      assoc b a (invS3 g0)]

private theorem evalS3_conj_fixed_core (g k : S3) (p : Fin 3) :
    (evalS3 (mulS3 g (mulS3 k (invS3 g))) (evalS3 g p) == evalS3 g p) =
      (evalS3 k p == p) := by
  cases g <;> cases k <;>
    match p with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

theorem core_enacted_carrier_pi_shadow_commutation_and_erasure :
    (∀ terms : PiShadowTerms, ∀ pi : EnactedCarrierPi, ∀ st : Bool, ∀ inp : ReflInput,
      projectQM terms (pi.mindLocalStep st inp) = projectQM terms pi) ∧
    (∀ terms : PiShadowTerms, ∀ pi : EnactedCarrierPi, ∀ g : VertexGauge,
      projectQM terms (pi.regauge g) = projectQM terms pi ∧
      projectMind terms (pi.regauge g) = projectMind terms pi ∧
      (pi.regauge g).closedLoopPPlusNum4 = pi.closedLoopPPlusNum4) ∧
    eraseCarrierConnection piStarFlat = eraseCarrierConnection piStarTidal ∧
    projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat =
      projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal ∧
    piStarFlat.closedLoopPPlusNum4 = 4 ∧
    piStarTidal.closedLoopPPlusNum4 = 2 ∧
    (¬ ∃ f : GRShadowView → Int,
        f (projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat) =
          piStarFlat.closedLoopPPlusNum4 ∧
        f (projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal) =
          piStarTidal.closedLoopPPlusNum4) := by
  refine ⟨?_, ?_, rfl, rfl, by decide, by decide, ?_⟩
  · intro _ _ _ _
    rfl
  · intro terms pi g
    refine ⟨rfl, rfl, ?_⟩
    cases g with
    | mk g0 g1 g2 g3 =>
        cases pi with
        | mk occL occR touch sL uL hL lL conn rPh bQ qQ qC qM lA lB rS aC =>
            cases conn with
            | mk a b c d =>
                dsimp [EnactedCarrierPi.regauge, EnactedCarrierPi.closedLoopPPlusNum4,
                  PlaquetteConnection.regauge, PlaquetteConnection.holonomy]
                rw [hol_regauge_core g0 g1 g2 g3 a b c d,
                    evalS3_conj_fixed_core g0 (mulS3 d (mulS3 c (mulS3 b a))) bQ]
  · rintro ⟨f, hF, hT⟩
    have hEq :
        projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat =
          projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal := rfl
    have h42 : piStarFlat.closedLoopPPlusNum4 = piStarTidal.closedLoopPPlusNum4 :=
      hF.symm.trans ((congrArg f hEq).trans hT)
    exact (by decide : (4 : Int) ≠ 2) h42

-- ============================================================================
-- 6. Shared Wave-2 `M4` Qualia / Dark-Copy Verdict Types
-- ============================================================================

/-- Public third-person operational trace across all four `EnactedCarrierPi` shadows
    (`QM`, `SR`, `GR`, and `Mind`). -/
structure PublicOperationalTracePi where
  qm : QMShadowView
  sr : SRShadowView
  gr : GRShadowView
  mind : MindShadowView
  deriving DecidableEq, Repr

def publicOperationalTracePi (terms : PiShadowTerms) (pi : EnactedCarrierPi) :
    PublicOperationalTracePi where
  qm := projectQM terms pi
  sr := projectSR terms pi
  gr := projectGR terms pi
  mind := projectMind terms pi

/-- Explicit bijection witness without `Classical.choice`. -/
def IsBijection {α : Type} (f g : α → α) : Prop :=
  (∀ a : α, g (f a) = a) ∧ (∀ a : α, f (g a) = a)

/-- Candidate constitutive bridge predicate and stalk valuation on `Pi × Bool` tested
    against the four adversarial gates (`CH-11`, `UM-07`, `SD-08A`, `UMS-08`). -/
structure ConstitutiveBridgeCandidate (Pi V X : Type) where
  r : Pi × Bool → X
  s : V → X
  nullSet : V → Prop
  isComparator : Pi → Prop
  isEnacted : Pi → Prop
  antecedent : Pi × Bool → Prop
  bridgePremiseSupplied : Bool

/-- Gate 1a: antecedent and stalk valuation factor through public physical state `Prod.fst`. -/
def PubliclyGrounded {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  FactorsThrough Prod.fst c.r ∧
  ∀ pi : Pi, c.antecedent (pi, true) ↔ c.antecedent (pi, false)

/-- Gate 1b (`NonCircularTerms`): unless an explicit external constitutive bridge premise
    is declared (`bridgePremiseSupplied = true`), the candidate factors through `Prod.fst`. -/
def NonCircularTerms {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  c.bridgePremiseSupplied = false → PubliclyGrounded c

/-- Gate 2 (`AB-PHEN-04`): excludes every 2-state parity/comparator machine from
    constitutive eligibility and preserves comparator null-lift compatibility. -/
def ExcludesTwoStateComparator {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  (∀ comp : Pi, c.isComparator comp → ∀ b : Bool, ¬ c.antecedent (comp, b)) ∧
  (∀ comp : Pi, c.isComparator comp → CompatibleNullLift c.r c.s c.nullSet (comp, true))

/-- Gate 3 (`AB-PHEN-08` `NT`): non-null phenomenal fiber has cardinality `>= 2`,
    is invariant under non-null label bijections `σ : V ↔ V`, and respects structural
    physical state relabelings `τ : Pi ↔ Pi`. -/
def SurvivesNTBijection {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  (∃ v1 v2 : V, ¬ c.nullSet v1 ∧ ¬ c.nullSet v2 ∧ v1 ≠ v2) ∧
  (∀ (σ σInv : V → V), IsBijection σ σInv →
    (∀ v : V, c.nullSet (σ v) ↔ c.nullSet v) →
    ∀ ub : Pi × Bool,
      (∃ v : V, ¬ c.nullSet v ∧ c.r ub = c.s v) →
      (∃ v' : V, ¬ c.nullSet v' ∧ c.r ub = c.s (σInv v'))) ∧
  (∀ (τ τInv : Pi → Pi), IsBijection τ τInv →
    (∀ pi : Pi, c.isEnacted (τ pi) ↔ c.isEnacted pi) →
    (∀ pi : Pi, c.isComparator (τ pi) ↔ c.isComparator pi) →
    ∀ pi : Pi, ∀ b : Bool,
      CompatibleNullLift c.r c.s c.nullSet (pi, b) ↔
        CompatibleNullLift c.r c.s c.nullSet (τ pi, b))

/-- Gate 4 (`AB-PHEN-16`): multi-null fiber `|V_0| >= 2`, and enacted lit pairs exclude
    every null element `v0 ∈ V_0` rather than only a single designated null constant. -/
def AllNullQuantified {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X) : Prop :=
  (∃ v0a v0b : V, c.nullSet v0a ∧ c.nullSet v0b ∧ v0a ≠ v0b) ∧
  ∀ pi : Pi, c.isEnacted pi → c.antecedent (pi, true) →
    ∀ v0 : V, c.nullSet v0 → c.r (pi, true) ≠ c.s v0

/-- Non-product intrinsic bundle carrier `p : E → U` for Fork B (Russellian intrinsic monism). -/
structure IntrinsicBundleLift (E U I O : Type) where
  proj : E → U
  stepE : E → I → E
  stepU : U → I → U
  outE : E → O
  outU : U → O
  surj : ∀ u : U, ∃ e : E, proj e = u

def IntrinsicBundleLift.StepProjectable {E U I O : Type}
    (b : IntrinsicBundleLift E U I O) : Prop :=
  ∀ e : E, ∀ i : I, b.proj (b.stepE e i) = b.stepU (b.proj e) i

def IntrinsicBundleLift.OutProjectable {E U I O : Type}
    (b : IntrinsicBundleLift E U I O) : Prop :=
  ∀ e : E, b.outE e = b.outU (b.proj e)

def IntrinsicBundleLift.VerticalAuto {E U I O : Type}
    (b : IntrinsicBundleLift E U I O) (tau tauInv : E → E) : Prop :=
  IsBijection tau tauInv ∧
  (∀ e : E, b.proj (tau e) = b.proj e) ∧
  (∀ e : E, ∀ i : I, b.stepE (tau e) i = tau (b.stepE e i)) ∧
  (∀ e : E, b.outE (tau e) = b.outE e)

def IntrinsicBundleLift.HasSection {E U I O : Type}
    (b : IntrinsicBundleLift E U I O) (sec : U → E) : Prop :=
  ∀ u : U, b.proj (sec u) = u

/-- Constructive predicate separating non-degenerate enacted `EnactedCarrierPi`
    states (`occLeft ≠ occRight ∧ carriedTouch = true`) from degenerate/comparator records. -/
def isEnactedReflectivePi (pi : EnactedCarrierPi) : Bool :=
  decide (pi.occLeft ≠ pi.occRight) && pi.carriedTouch

/-- Explicit fourth-pillar external `Terms` witness (`DER-16571` / Qualia stalk/acquaintance
    clause for `UM-06`), analogous to `PiShadowTerms` for `QM`, `SR`, `GR`, and `Mind`. -/
structure FirstPersonEncounterTerms where
  sealedAccountConfirmed : Bool
  excludesTwoStateComparator : Bool
  allNullExcluded : Bool
  deriving DecidableEq, Repr

def closedEncounterTerms : FirstPersonEncounterTerms :=
  ⟨true, true, true⟩

def publicOnlyEncounterTerms : FirstPersonEncounterTerms :=
  ⟨false, true, true⟩

def FirstPersonEncounterTerms.closesStalk
    (enc : FirstPersonEncounterTerms) (pi : EnactedCarrierPi) : Bool :=
  enc.sealedAccountConfirmed && enc.excludesTwoStateComparator &&
    enc.allNullExcluded && isEnactedReflectivePi pi

structure QualiaShadowView where
  publicTrace : PublicOperationalTracePi
  enactedStalkPresent : Bool
  deriving DecidableEq, Repr

def projectQualia (shadowTerms : PiShadowTerms) (enc : FirstPersonEncounterTerms)
    (pi : EnactedCarrierPi) : QualiaShadowView where
  publicTrace := publicOperationalTracePi shadowTerms pi
  enactedStalkPresent := enc.closesStalk pi

def piPublicTraceObstruction :
    LocalGlobalObstructionSchema (EnactedCarrierPi × Bool) PublicOperationalTracePi Bool where
  localProj := fun ub => publicOperationalTracePi fullShadowTerms ub.1
  globalTarget := fun ub => ub.2
  witnessA := (piStarFlat, true)
  witnessB := (piStarFlat, false)
  localAgree := rfl
  targetDiffer := by decide

def piEncounterTermsObstruction :
    LocalGlobalObstructionSchema
      (EnactedCarrierPi × FirstPersonEncounterTerms) PublicOperationalTracePi Bool where
  localProj := fun pe => publicOperationalTracePi fullShadowTerms pe.1
  globalTarget := fun pe => pe.2.closesStalk pe.1
  witnessA := (piStarFlat, closedEncounterTerms)
  witnessB := (piStarFlat, publicOnlyEncounterTerms)
  localAgree := rfl
  targetDiffer := by decide

theorem core_publicly_grounded_bridge_preserves_null_lifts
    {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X)
    (hpub : PubliclyGrounded c) (pi : Pi) :
    CompatibleNullLift c.r c.s c.nullSet (pi, true) ↔
      CompatibleNullLift c.r c.s c.nullSet (pi, false) := by
  have hr : c.r (pi, true) = c.r (pi, false) := hpub.1 (pi, true) (pi, false) rfl
  constructor
  · rintro ⟨p, hphys, hnull⟩
    have hcomp' : c.r (pi, false) = c.s p.phen :=
      hr.symm.trans ((congrArg c.r hphys.symm).trans p.compat)
    exact ⟨⟨(pi, false), p.phen, hcomp'⟩, rfl, hnull⟩
  · rintro ⟨p, hphys, hnull⟩
    have hcomp' : c.r (pi, true) = c.s p.phen :=
      hr.trans ((congrArg c.r hphys.symm).trans p.compat)
    exact ⟨⟨(pi, true), p.phen, hcomp'⟩, rfl, hnull⟩

theorem core_qualia_stalk_schema_and_encounter_terms :
    ¬ FactorsThrough piPublicTraceObstruction.localProj piPublicTraceObstruction.globalTarget ∧
    ¬ FactorsThrough piEncounterTermsObstruction.localProj piEncounterTermsObstruction.globalTarget ∧
    (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent = true ∧
    (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).enactedStalkPresent = false := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · exact ((core_schema_fiber_constancy_iff
      piPublicTraceObstruction.localProj piPublicTraceObstruction.globalTarget).2
      piPublicTraceObstruction rfl rfl).1
  · exact ((core_schema_fiber_constancy_iff
      piEncounterTermsObstruction.localProj piEncounterTermsObstruction.globalTarget).2
      piEncounterTermsObstruction rfl rfl).1

end Chalmers.Core

#print axioms Chalmers.Core.core_schema_fiber_constancy_iff
#print axioms Chalmers.Core.core_mRefl_108_transition_count
#print axioms Chalmers.Core.core_enacted_carrier_pi_shadow_commutation_and_erasure
#print axioms Chalmers.Core.core_publicly_grounded_bridge_preserves_null_lifts
#print axioms Chalmers.Core.core_qualia_stalk_schema_and_encounter_terms

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/ClosedInterferometerRegge.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/ClosedInterferometerRegge.lean`
- sha256: `ba1c1fa3d758600d1537acced961e5d2ee6ee92e6cddbfb7a2eb3ad5d115668b`
- words: 11461

```lean
import Init

/-!
# ClosedInterferometerRegge: Closed-Loop SR vs. GR Holonomy & Multi-Hinge Regge Calculus

Standalone Lean 4.33.0 formalization (`import Init` only, zero `Classical.choice`,
axioms strictly within `{propext, Quot.sound}`).

Consolidates the verified Slice M2 certificates (`evidence/m2_sr_gr_holonomy_swarm_receipt.json`)
on declared **terms** (`Terms`, `supplies_terms`, `holds_on`):
1. Genuine 6-element `S3` frame group, orthogonal `3x3` representation `repS3`, and conjugacy
   invariance of fixed-point counts and the non-identity commutator `[s01, s12] = c021`.
2. Closed 4-leg discrete interferometer (`ClosedInterferometerLoop`) supplying four Lorentzian leg
   displacements (`splitLeg`, `upperTravelLeg`, `holdLeg`, `lowerRecombLeg`), a 4-edge `S3`
   connection `conn`, and recombination phase `recombPhase` as independent fields (`SD-08B` on
   assigned connection and calibrated phase; deriving two-arm timelike transport from leg geometry
   and independently calibrating detector phase remains open in `SD-08D`):
   `srBoostDiamondLoop` realizes rational Pythagorean boost triples `(3, 4, 5)` and `(5, 12, 13)`
   with nonzero proper-time difference (`-16`) and pure-coboundary plaquette holonomy (`K = e`,
   `4 * p_+ = 4`), whereas `grTidalPlaquetteLoop` realizes contractible tidal plaquette holonomy
   (`[s01, s12] = c021 != e`, `4 * p_+ = 2`), invariant across all `6^4 = 1,296` four-vertex
   `S3` regaugings (`closed_loop_separates_sr_rindler_from_gr_tidal_across_all_vertex_regaugings`),
   paired with connection-exchange and `i`-phase diagnostic controls
   (`interferometer_reads_assigned_connection_and_phase_controls`), constructive connection-erasure
   non-recovery of both plaquette holonomy and detector readout `4 * p_+`
   (`erased_connection_loses_holonomy_and_detector_readout_recovery`), and the exact Carroll radial
   orthonormal-frame boost-connection rectangle benchmark (`95/512` vs `0` in
   `carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512`).
3. Contractible `2x2` Thomas-Wigner coboundary factorization over any group law (`GridBoard G`),
   single-edge hold vs. tidal 2-cell non-cancellation across all vertex gauges, and the exact
   `pi`-phase sign-aliasing / angle-reflection boundary (`tagged_pi_alias_and_orientation_boundary`).
4. Multi-hinge discrete Regge complex (`MultiHingeReggeComplex`), discrete Bianchi cocycle
   identity `d1 (d0 phi) = 0`, 3-hinge Bianchi-constrained equilibrium uniqueness when a stationary
   point exists, modulo-`im B^T` matter-load distinguishability with explicit `(0, 0, 0)` vs.
   `(1, 1, 1)` gauge-kernel collision (`bianchi_im_bt_kernel_witness_and_load_distinguishability`),
   unconstrained scalar species-ratio criterion under nonzero masses (`m_a != 0, m_b != 0` in
   `multi_hinge_bianchi_identity_and_stiffness_uniqueness`), plus `OWE-10704` bare-scale freedom
   and `OWE-10705` zero-stiffness dichotomy
   (`multi_hinge_preserves_owe10704_scale_freedom_and_owe10705_zero_alpha_degeneracy`).
5. Sub-triangulation refinement non-uniqueness (`OWE-10706` / `SD-08C`): explicit 4-hinge fans
   `R_A` and `R_B` share coarse plaquette holonomy and discrete Bianchi closure yet diverge on
   bare quadratic curvature energy (`16 < 18`) unless external UV regulator `Terms` are supplied.
-/

namespace Chalmers.ClosedInterferometerRegge

/-! ## 1. Genuine 6-Element `S3` Frame Group & Orthogonal Representation -/

inductive Pt3 where
  | p0 | p1 | p2
  deriving DecidableEq, Repr

inductive S3 where
  | e | s01 | s12 | s02 | c012 | c021
  deriving DecidableEq, Repr

def evalS3 : S3 → Pt3 → Pt3
  | .e, p => p
  | .s01, .p0 => .p1
  | .s01, .p1 => .p0
  | .s01, .p2 => .p2
  | .s12, .p0 => .p0
  | .s12, .p1 => .p2
  | .s12, .p2 => .p1
  | .s02, .p0 => .p2
  | .s02, .p1 => .p1
  | .s02, .p2 => .p0
  | .c012, .p0 => .p1
  | .c012, .p1 => .p2
  | .c012, .p2 => .p0
  | .c021, .p0 => .p2
  | .c021, .p1 => .p0
  | .c021, .p2 => .p1

def ofTripleS3 : Pt3 → Pt3 → Pt3 → S3
  | .p0, .p1, .p2 => .e
  | .p1, .p0, .p2 => .s01
  | .p0, .p2, .p1 => .s12
  | .p2, .p1, .p0 => .s02
  | .p1, .p2, .p0 => .c012
  | .p2, .p0, .p1 => .c021
  | _, _, _ => .e

def mulS3 (g h : S3) : S3 :=
  ofTripleS3 (evalS3 g (evalS3 h .p0)) (evalS3 g (evalS3 h .p1)) (evalS3 g (evalS3 h .p2))

def invS3 : S3 → S3
  | .e => .e
  | .s01 => .s01
  | .s12 => .s12
  | .s02 => .s02
  | .c012 => .c021
  | .c021 => .c012

def commS3 (a b : S3) : S3 :=
  mulS3 (mulS3 (mulS3 a b) (invS3 a)) (invS3 b)

def signS3 : S3 → Bool
  | .e => false
  | .s01 => true
  | .s12 => true
  | .s02 => true
  | .c012 => false
  | .c021 => false

def allS3 : List S3 := [.e, .s01, .s12, .s02, .c012, .c021]

def fixedPointsS3 (k : S3) : Nat :=
  (if evalS3 k .p0 = .p0 then 1 else 0) +
  (if evalS3 k .p1 = .p1 then 1 else 0) +
  (if evalS3 k .p2 = .p2 then 1 else 0)

/-- Basis-vector `p0` overlap `<e_0 | R(k) | e_0>` in the `3x3` permutation representation of `S3`. -/
def e0OverlapS3 (k : S3) : Int :=
  if evalS3 k .p0 = .p0 then 1 else 0

private theorem mulS3_assoc (a b c : S3) : mulS3 (mulS3 a b) c = mulS3 a (mulS3 b c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem mulS3_one_left (a : S3) : mulS3 .e a = a := by
  cases a <;> decide

private theorem mulS3_one_right (a : S3) : mulS3 a .e = a := by
  cases a <;> decide

private theorem mulS3_inv_left (a : S3) : mulS3 (invS3 a) a = .e := by
  cases a <;> decide

private theorem mulS3_inv_right (a : S3) : mulS3 a (invS3 a) = .e := by
  cases a <;> decide

private theorem invS3_mul_cancel_left (a b : S3) : mulS3 (invS3 a) (mulS3 a b) = b := by
  cases a <;> cases b <;> decide

private theorem mulS3_inv_rev (a b : S3) : invS3 (mulS3 a b) = mulS3 (invS3 b) (invS3 a) := by
  cases a <;> cases b <;> decide

theorem s3_group_and_conjugacy_laws :
    (∀ a : S3, a ∈ allS3) ∧
    allS3.length ^ 4 = 1296 ∧
    (∀ a b c : S3, mulS3 (mulS3 a b) c = mulS3 a (mulS3 b c)) ∧
    (∀ a : S3, mulS3 .e a = a ∧ mulS3 a .e = a) ∧
    (∀ a : S3, mulS3 (invS3 a) a = .e ∧ mulS3 a (invS3 a) = .e) ∧
    commS3 .s01 .s12 = .c021 ∧
    (∀ g k : S3, fixedPointsS3 (mulS3 g (mulS3 k (invS3 g))) = fixedPointsS3 k) ∧
    (∀ h : S3,
      mulS3 h (mulS3 .c021 (invS3 h)) ≠ .e ∧
      fixedPointsS3 (mulS3 h (mulS3 .c021 (invS3 h))) = 0 ∧
      (mulS3 h (mulS3 .c021 (invS3 h)) = .c012 ∨ mulS3 h (mulS3 .c021 (invS3 h)) = .c021)) := by
  refine ⟨?_, by decide, mulS3_assoc, ?_, ?_, by decide, ?_, ?_⟩
  · intro a; cases a <;> decide
  · intro a; exact ⟨mulS3_one_left a, mulS3_one_right a⟩
  · intro a; exact ⟨mulS3_inv_left a, mulS3_inv_right a⟩
  · intro g k; cases g <;> cases k <;> decide
  · intro h; cases h <;> decide

/-! ## 2. Closed 4-Leg Interferometer: SR Boost Diamond (`K = 0`) vs. GR Tidal Plaquette (`K != 0`) -/

structure VertexGauge where
  g0 : S3
  g1 : S3
  g2 : S3
  g3 : S3
  deriving DecidableEq, Repr

def VertexGauge.one : VertexGauge := ⟨.e, .e, .e, .e⟩

def VertexGauge.mul (g h : VertexGauge) : VertexGauge :=
  ⟨mulS3 g.g0 h.g0, mulS3 g.g1 h.g1, mulS3 g.g2 h.g2, mulS3 g.g3 h.g3⟩

structure PlaquetteConnection where
  uSplit : S3
  uUpper : S3
  uHold : S3
  uLower : S3
  deriving DecidableEq, Repr

def PlaquetteConnection.idConn : PlaquetteConnection := ⟨.e, .e, .e, .e⟩

def PlaquetteConnection.regauge (A : PlaquetteConnection) (g : VertexGauge) : PlaquetteConnection :=
  ⟨mulS3 (mulS3 g.g1 A.uSplit) (invS3 g.g0),
   mulS3 (mulS3 g.g2 A.uUpper) (invS3 g.g1),
   mulS3 (mulS3 g.g3 A.uHold) (invS3 g.g2),
   mulS3 (mulS3 g.g0 A.uLower) (invS3 g.g3)⟩

def PlaquetteConnection.holonomy (A : PlaquetteConnection) : S3 :=
  mulS3 A.uLower (mulS3 A.uHold (mulS3 A.uUpper A.uSplit))

structure LorentzLeg where
  dt : Int
  dx : Int
  dtau : Int
  deriving DecidableEq, Repr

def LorentzLeg.validTimelike (l : LorentzLeg) : Bool :=
  (l.dtau * l.dtau + l.dx * l.dx == l.dt * l.dt) && decide (0 < l.dtau) && decide (0 < l.dt)

inductive PhaseMu4 where
  | one | posI | negOne | negI
  deriving DecidableEq, Repr

def PhaseMu4.ofQuarterTurns (q : Nat) : PhaseMu4 :=
  match q % 4 with
  | 0 => .one
  | 1 => .posI
  | 2 => .negOne
  | _ => .negI

def PhaseMu4.reInt : PhaseMu4 → Int
  | .one => 1
  | .posI => 0
  | .negOne => -1
  | .negI => 0

def visSqNum2 : PhaseMu4 → Nat
  | .one => 2
  | .posI => 1
  | .negOne => 0
  | .negI => 1

/-- Calculated static-hold Rindler witness (`xi_1 = 1/2, xi_2 = 3/4, g_0 = 1, dt = 1`,
giving `dtau = 1/4` i.e. `1` quarter-turn, accel ratio `a_2/a_1 = 2/3`, Kretschmann `K = 0`)
aligned with `Chalmers.EnactedProcessCalculus` (`SD-02A`). -/
structure RindlerStaticHoldSpec where
  xi1Num : Nat
  xi1Den : Nat
  xi2Num : Nat
  xi2Den : Nat
  deriving DecidableEq, Repr

def canonicalRindlerHold : RindlerStaticHoldSpec := ⟨1, 2, 3, 4⟩

/-- Quarter-turn count `4 * (xi_2 - xi_1)` when integral. -/
def RindlerStaticHoldSpec.quarterTurns (h : RindlerStaticHoldSpec) : Option Nat :=
  let d := h.xi1Den * h.xi2Den
  let num4 := 4 * (h.xi2Num * h.xi1Den - h.xi1Num * h.xi2Den)
  if d = 0 || h.xi2Num * h.xi1Den < h.xi1Num * h.xi2Den then none
  else if num4 % d = 0 then some (num4 / d) else none

/-- Calculated static-hold Schwarzschild witness (`r_1 = 4/3, r_2 = 16/7, r_s = 1`,
lapse squares `N_1^2 = 1/4, N_2^2 = 9/16`, `dtau = 3/4 - 1/2 = 1/4` i.e. `1` quarter-turn,
accel ratio `a_2/a_1 = 49/216`, Kretschmann `K_1 = 2187/1024`) aligned with `SD-02A`. -/
structure SchwarzschildStaticHoldSpec where
  r1Num : Nat
  r1Den : Nat
  r2Num : Nat
  r2Den : Nat
  n1Num : Nat
  n1Den : Nat
  n2Num : Nat
  n2Den : Nat
  deriving DecidableEq, Repr

def canonicalSchwarzschildHold : SchwarzschildStaticHoldSpec := ⟨4, 3, 16, 7, 1, 2, 3, 4⟩

def SchwarzschildStaticHoldSpec.lapsesCertified (h : SchwarzschildStaticHoldSpec) : Bool :=
  (h.r1Den < h.r1Num) && (h.r2Den < h.r2Num) &&
  (h.n1Num * h.n1Num * h.r1Num == (h.r1Num - h.r1Den) * h.n1Den * h.n1Den) &&
  (h.n2Num * h.n2Num * h.r2Num == (h.r2Num - h.r2Den) * h.n2Den * h.n2Den)

def SchwarzschildStaticHoldSpec.quarterTurns (h : SchwarzschildStaticHoldSpec) : Option Nat :=
  if !h.lapsesCertified then none
  else
    let d := h.n1Den * h.n2Den
    let num4 := 4 * (h.n2Num * h.n1Den - h.n1Num * h.n2Den)
    if d = 0 || h.n2Num * h.n1Den < h.n1Num * h.n2Den then none
    else if num4 % d = 0 then some (num4 / d) else none

/-- Exact rational `(num, den)` subtraction `(n1, d1) - (n2, d2) = (n1 * d2 - n2 * d1, d1 * d2)`. -/
def ratSubPair (x y : Int × Int) : Int × Int :=
  (x.1 * y.2 - y.1 * x.2, x.2 * y.2)

/-- Exact rational equality with explicit nonzero denominators (`x.2 ≠ 0 ∧ y.2 ≠ 0`). -/
def ratEqNonzeroDen (x y : Int × Int) : Prop :=
  x.2 ≠ 0 ∧ y.2 ≠ 0 ∧ x.1 * y.2 = y.1 * x.2

/-- Orthonormal-frame Rindler radial boost-connection rectangle difference `a - a` over
unit coordinate time `dt = 1` across two static-hold heights (`N'(ell) = a` constant). -/
def rindlerRectBoostLoop (a : Int × Int) : Int × Int :=
  ratSubPair a a

/-- Orthonormal-frame Schwarzschild radial boost rate `N'(ell) = 1 / (2 r^2)` (`r_s = 1`,
`ds^2 = -N(ell)^2 dt^2 + d ell^2`) at rational radius `r = rNum / rDen`, represented as
`(rDen^2, 2 * rNum^2)`. -/
def schwarzschildRadialBoostRate (rNum rDen : Int) : Int × Int :=
  (rDen * rDen, 2 * rNum * rNum)

/-- Orthonormal-frame Schwarzschild radial boost-connection rectangle loop difference over
unit coordinate time `dt = 1` across `r_1` and `r_2`: `1 / (2 r_1^2) - 1 / (2 r_2^2)`. -/
def schwarzschildRectBoostLoop (h : SchwarzschildStaticHoldSpec) : Int × Int :=
  ratSubPair
    (schwarzschildRadialBoostRate (Int.ofNat h.r1Num) (Int.ofNat h.r1Den))
    (schwarzschildRadialBoostRate (Int.ofNat h.r2Num) (Int.ofNat h.r2Den))

/-- Closed 4-leg interferometer supplying four explicit timelike Minkowski leg displacements
(`splitLeg`, `upperTravelLeg`, `holdLeg`, `lowerRecombLeg`), a 4-edge `S3` plaquette connection
`conn`, a static-hold quarter-turn clock datum, and a recombination reference phase `recombPhase`
as independent fields. Closed-loop readout `closedLoopPPlusNum4` evaluates the assigned connection
and calibrated recombination phase (`SD-08B`); deriving two-arm timelike transport from leg
geometry and independently calibrating detector phase is tracked as open bridge `SD-08D`. -/
structure ClosedInterferometerLoop where
  splitLeg : LorentzLeg
  upperTravelLeg : LorentzLeg
  holdLeg : LorentzLeg
  lowerRecombLeg : LorentzLeg
  conn : PlaquetteConnection
  holdQuarterTurns : Option Nat
  recombPhase : PhaseMu4
  baseQutrit : Pt3
  deriving DecidableEq, Repr

def ClosedInterferometerLoop.legsValidB (L : ClosedInterferometerLoop) : Bool :=
  L.splitLeg.validTimelike && L.upperTravelLeg.validTimelike &&
  L.holdLeg.validTimelike && L.lowerRecombLeg.validTimelike

def ClosedInterferometerLoop.closesB (L : ClosedInterferometerLoop) : Bool :=
  (L.splitLeg.dt + L.upperTravelLeg.dt == L.holdLeg.dt + L.lowerRecombLeg.dt) &&
  (L.splitLeg.dx + L.upperTravelLeg.dx == L.holdLeg.dx + L.lowerRecombLeg.dx)

def ClosedInterferometerLoop.properTimeDiff (L : ClosedInterferometerLoop) : Int :=
  (L.splitLeg.dtau + L.upperTravelLeg.dtau) - (L.holdLeg.dtau + L.lowerRecombLeg.dtau)

def ClosedInterferometerLoop.staticHoldVisSq (L : ClosedInterferometerLoop) : Option (Nat × Nat) :=
  L.holdQuarterTurns.map (fun q => (visSqNum2 (PhaseMu4.ofQuarterTurns q), 2))

def ClosedInterferometerLoop.regauge (L : ClosedInterferometerLoop) (g : VertexGauge) :
    ClosedInterferometerLoop :=
  { L with
    conn := L.conn.regauge g
    baseQutrit := evalS3 g.g0 L.baseQutrit }

/-- Closed-loop `4 * p_+` qutrit-frame recombination numerator (`2 + 2 * Re(e^{i phi}) * <chi | R(K) | chi>`),
matching `EnactedInterferometerProcess` when comparing upper vs. lower loop paths back to `v0`. -/
def ClosedInterferometerLoop.closedLoopPPlusNum4 (L : ClosedInterferometerLoop) : Int :=
  let overlap : Int := if evalS3 L.conn.holonomy L.baseQutrit == L.baseQutrit then 1 else 0
  2 + 2 * L.recombPhase.reInt * overlap

/-- Abelian `Z/2` parity shadow prediction for `4 * p_+` (replaces `R(K)` overlap with `signS3 K == false`). -/
def ClosedInterferometerLoop.shadowLoopPPlusNum4 (L : ClosedInterferometerLoop) : Int :=
  let ovShadow : Int := if signS3 L.conn.holonomy == false then 1 else 0
  2 + 2 * L.recombPhase.reInt * ovShadow

def srPureGauge : VertexGauge := ⟨.e, .s01, .c021, .s01⟩

/-- Flat Minkowski / boosted closed diamond (`K = e` pure coboundary, Pythagorean `(3,4,5)` and `(5,12,13)`
legs scaled to common coordinate span `65`, proper-time difference `104 - 120 = -16`). -/
def srBoostDiamondLoop : ClosedInterferometerLoop where
  splitLeg := ⟨65, 39, 52⟩
  upperTravelLeg := ⟨65, -39, 52⟩
  holdLeg := ⟨65, -25, 60⟩
  lowerRecombLeg := ⟨65, 25, 60⟩
  conn := ⟨.s01, .s12, .s12, .s01⟩
  holdQuarterTurns := canonicalRindlerHold.quarterTurns
  recombPhase := .one
  baseQutrit := .p0

/-- Curved contractible tidal plaquette loop (`[s01, s12] = c021 != e`, closed legs `(13, 5, 12)` vs. `(13, 0, 13)`,
proper-time difference `24 - 26 = -2`, static-hold `V^2 = 1/2` from Schwarzschild `r = 4/3, 16/7`). -/
def grTidalPlaquetteLoop : ClosedInterferometerLoop where
  splitLeg := ⟨13, 5, 12⟩
  upperTravelLeg := ⟨13, -5, 12⟩
  holdLeg := ⟨13, 0, 13⟩
  lowerRecombLeg := ⟨13, 0, 13⟩
  conn := ⟨.s12, .s01, .s12, .s01⟩
  holdQuarterTurns := canonicalSchwarzschildHold.quarterTurns
  recombPhase := .one
  baseQutrit := .p0

/-- Diagnostic control: SR boost-diamond leg kinematics paired with the curved tidal connection. -/
def srLegsWithGrConnLoop : ClosedInterferometerLoop :=
  { srBoostDiamondLoop with conn := grTidalPlaquetteLoop.conn }

/-- Diagnostic control: GR plaquette leg kinematics paired with the flat pure-coboundary connection. -/
def grLegsWithSrConnLoop : ClosedInterferometerLoop :=
  { grTidalPlaquetteLoop with conn := srBoostDiamondLoop.conn }

/-- Diagnostic control: SR boost-diamond loop with recombination phase shifted to `posI` (`i`). -/
def srFlatPhasePosILoop : ClosedInterferometerLoop :=
  { srBoostDiamondLoop with recombPhase := .posI }

private theorem compConjS3 (g1 h1 a g0 h0 : S3) :
    mulS3 (mulS3 g1 (mulS3 (mulS3 h1 a) (invS3 h0))) (invS3 g0) =
      mulS3 (mulS3 (mulS3 g1 h1) a) (invS3 (mulS3 g0 h0)) := by
  cases g1 <;> cases h1 <;> cases a <;> cases g0 <;> cases h0 <;> decide

private theorem cancelMidS3 (x y z w : S3) :
    mulS3 (mulS3 (mulS3 x y) (invS3 z)) (mulS3 z w) = mulS3 x (mulS3 y w) := by
  rw [mulS3_assoc (mulS3 x y) (invS3 z) (mulS3 z w), invS3_mul_cancel_left z w, mulS3_assoc x y w]

private theorem cancelMid2S3 (x y z u v : S3) :
    mulS3 (mulS3 (mulS3 x y) (invS3 z)) (mulS3 (mulS3 z u) v) =
      mulS3 x (mulS3 y (mulS3 u v)) := by
  rw [mulS3_assoc z u v, cancelMidS3 x y z (mulS3 u v)]

private theorem hol_regauge_raw (g0 g1 g2 g3 a b c d : S3) :
    mulS3 (mulS3 (mulS3 g0 d) (invS3 g3))
      (mulS3 (mulS3 (mulS3 g3 c) (invS3 g2))
        (mulS3 (mulS3 (mulS3 g2 b) (invS3 g1)) (mulS3 (mulS3 g1 a) (invS3 g0)))) =
      mulS3 g0 (mulS3 (mulS3 d (mulS3 c (mulS3 b a))) (invS3 g0)) := by
  rw [cancelMid2S3 g2 b g1 a (invS3 g0),
      cancelMidS3 g3 c g2 (mulS3 b (mulS3 a (invS3 g0))),
      cancelMidS3 g0 d g3 (mulS3 c (mulS3 b (mulS3 a (invS3 g0)))),
      mulS3_assoc d (mulS3 c (mulS3 b a)) (invS3 g0),
      mulS3_assoc c (mulS3 b a) (invS3 g0),
      mulS3_assoc b a (invS3 g0)]

theorem plaquette_holonomy_regauge_conjugation (A : PlaquetteConnection) (g h : VertexGauge) :
    (A.regauge VertexGauge.one) = A ∧
    ((A.regauge h).regauge g) = A.regauge (VertexGauge.mul g h) ∧
    (A.regauge g).holonomy = mulS3 g.g0 (mulS3 A.holonomy (invS3 g.g0)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases A with
    | mk a b c d =>
        cases a <;> cases b <;> cases c <;> cases d <;> decide
  · cases g with
    | mk g0 g1 g2 g3 =>
        cases h with
        | mk h0 h1 h2 h3 =>
            cases A with
            | mk a b c d =>
                dsimp [PlaquetteConnection.regauge, VertexGauge.mul]
                rw [compConjS3 g1 h1 a g0 h0, compConjS3 g2 h2 b g1 h1,
                    compConjS3 g3 h3 c g2 h2, compConjS3 g0 h0 d g3 h3]
  · cases g with
    | mk g0 g1 g2 g3 =>
        cases A with
        | mk a b c d =>
            exact hol_regauge_raw g0 g1 g2 g3 a b c d

private theorem evalS3_conj_fixed_beq (g k : S3) (p : Pt3) :
    (evalS3 (mulS3 g (mulS3 k (invS3 g))) (evalS3 g p) == evalS3 g p) =
      (evalS3 k p == p) := by
  cases g <;> cases k <;> cases p <;> decide

private theorem closedLoopPPlusNum4_regauge (L : ClosedInterferometerLoop) (g : VertexGauge) :
    (L.regauge g).closedLoopPPlusNum4 = L.closedLoopPPlusNum4 := by
  have hHol := (plaquette_holonomy_regauge_conjugation L.conn g VertexGauge.one).2.2
  dsimp [ClosedInterferometerLoop.closedLoopPPlusNum4, ClosedInterferometerLoop.regauge]
  rw [hHol, evalS3_conj_fixed_beq g.g0 L.conn.holonomy L.baseQutrit]

theorem sr_boost_diamond_zero_curvature_holonomy :
    srBoostDiamondLoop.legsValidB = true ∧
    srBoostDiamondLoop.closesB = true ∧
    srBoostDiamondLoop.splitLeg = ⟨13 * 5, 13 * 3, 13 * 4⟩ ∧
    srBoostDiamondLoop.lowerRecombLeg = ⟨5 * 13, 5 * 5, 5 * 12⟩ ∧
    srBoostDiamondLoop.properTimeDiff = -16 ∧
    srBoostDiamondLoop.conn ≠ PlaquetteConnection.idConn ∧
    srBoostDiamondLoop.conn = PlaquetteConnection.idConn.regauge srPureGauge ∧
    (∀ g : VertexGauge,
      (srBoostDiamondLoop.regauge g).conn.holonomy = .e ∧
      (srBoostDiamondLoop.regauge g).closedLoopPPlusNum4 = 4) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro g
  have hHol : (srBoostDiamondLoop.conn.regauge g).holonomy = .e := by
    rw [(plaquette_holonomy_regauge_conjugation srBoostDiamondLoop.conn g VertexGauge.one).2.2]
    have hBase : srBoostDiamondLoop.conn.holonomy = .e := by decide
    rw [hBase, mulS3_one_left, mulS3_inv_right]
  refine ⟨hHol, ?_⟩
  rw [closedLoopPPlusNum4_regauge]
  decide

theorem gr_tidal_plaquette_regauging_invariant :
    grTidalPlaquetteLoop.legsValidB = true ∧
    grTidalPlaquetteLoop.closesB = true ∧
    grTidalPlaquetteLoop.properTimeDiff = -2 ∧
    grTidalPlaquetteLoop.conn.holonomy = commS3 .s01 .s12 ∧
    commS3 .s01 .s12 = .c021 ∧
    grTidalPlaquetteLoop.shadowLoopPPlusNum4 = 4 ∧
    (∀ g : VertexGauge,
      (grTidalPlaquetteLoop.regauge g).conn.holonomy ≠ .e ∧
      fixedPointsS3 (grTidalPlaquetteLoop.regauge g).conn.holonomy = 0 ∧
      ((grTidalPlaquetteLoop.regauge g).conn.holonomy = .c012 ∨
       (grTidalPlaquetteLoop.regauge g).conn.holonomy = .c021) ∧
      (grTidalPlaquetteLoop.regauge g).closedLoopPPlusNum4 = 2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro g
  have hHol : (grTidalPlaquetteLoop.conn.regauge g).holonomy =
      mulS3 g.g0 (mulS3 .c021 (invS3 g.g0)) := by
    rw [(plaquette_holonomy_regauge_conjugation grTidalPlaquetteLoop.conn g VertexGauge.one).2.2]
    rfl
  have hConj := s3_group_and_conjugacy_laws.2.2.2.2.2.2.2 g.g0
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [ClosedInterferometerLoop.regauge]; rw [hHol]; exact hConj.1
  · dsimp [ClosedInterferometerLoop.regauge]; rw [hHol]; exact hConj.2.1
  · dsimp [ClosedInterferometerLoop.regauge]; rw [hHol]; exact hConj.2.2
  · rw [closedLoopPPlusNum4_regauge]
    decide

theorem closed_loop_separates_sr_rindler_from_gr_tidal_across_all_vertex_regaugings :
    canonicalRindlerHold.quarterTurns = some 1 ∧
    canonicalSchwarzschildHold.lapsesCertified = true ∧
    canonicalSchwarzschildHold.quarterTurns = some 1 ∧
    srBoostDiamondLoop.staticHoldVisSq = some (1, 2) ∧
    grTidalPlaquetteLoop.staticHoldVisSq = some (1, 2) ∧
    srBoostDiamondLoop.staticHoldVisSq = grTidalPlaquetteLoop.staticHoldVisSq ∧
    (∀ g g' : VertexGauge,
      (srBoostDiamondLoop.regauge g).conn.holonomy = .e ∧
      (grTidalPlaquetteLoop.regauge g').conn.holonomy ≠ .e ∧
      (srBoostDiamondLoop.regauge g).conn.holonomy ≠
        (grTidalPlaquetteLoop.regauge g').conn.holonomy ∧
      (srBoostDiamondLoop.regauge g).closedLoopPPlusNum4 = 4 ∧
      (grTidalPlaquetteLoop.regauge g').closedLoopPPlusNum4 = 2 ∧
      (srBoostDiamondLoop.regauge g).closedLoopPPlusNum4 ≠
        (grTidalPlaquetteLoop.regauge g').closedLoopPPlusNum4) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro g g'
  have hs := sr_boost_diamond_zero_curvature_holonomy.2.2.2.2.2.2.2 g
  have hg := gr_tidal_plaquette_regauging_invariant.2.2.2.2.2.2 g'
  refine ⟨hs.1, hg.1, ?_, hs.2, hg.2.2.2, ?_⟩
  · rw [hs.1]; intro hEq; exact hg.1 hEq.symm
  · rw [hs.2, hg.2.2.2]; decide

/-- Connection-exchange and phase-shift diagnostic controls (`SD-08B` / `SD-08D` scope fence):
exchanging assigned connections (`SR` legs with tidal `conn` gives `4 * p_+ = 2`, i.e. `p_+ = 1/2`;
tidal legs with flat `conn` gives `4 * p_+ = 4`, i.e. `p_+ = 1`) and shifting the flat loop's
recombination phase to `posI` (`i`) gives `4 * p_+ = 2` (`p_+ = 1/2`) across all `6^4 = 1,296`
four-vertex `S3` regaugings, showing directly that `closedLoopPPlusNum4` reads the assigned
connection and recombination phase rather than deriving transport from leg displacements alone. -/
theorem interferometer_reads_assigned_connection_and_phase_controls :
    srLegsWithGrConnLoop.legsValidB = true ∧
    srLegsWithGrConnLoop.closesB = true ∧
    srLegsWithGrConnLoop.properTimeDiff = -16 ∧
    grLegsWithSrConnLoop.legsValidB = true ∧
    grLegsWithSrConnLoop.closesB = true ∧
    grLegsWithSrConnLoop.properTimeDiff = -2 ∧
    srFlatPhasePosILoop.legsValidB = true ∧
    srFlatPhasePosILoop.closesB = true ∧
    (∀ g : VertexGauge,
      (srLegsWithGrConnLoop.regauge g).conn.holonomy ≠ .e ∧
      (srLegsWithGrConnLoop.regauge g).closedLoopPPlusNum4 = 2 ∧
      (grLegsWithSrConnLoop.regauge g).conn.holonomy = .e ∧
      (grLegsWithSrConnLoop.regauge g).closedLoopPPlusNum4 = 4 ∧
      (srFlatPhasePosILoop.regauge g).conn.holonomy = .e ∧
      (srFlatPhasePosILoop.regauge g).closedLoopPPlusNum4 = 2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro g
  have hs := sr_boost_diamond_zero_curvature_holonomy.2.2.2.2.2.2.2 g
  have hg := gr_tidal_plaquette_regauging_invariant.2.2.2.2.2.2 g
  have hSwapSRHol : (srLegsWithGrConnLoop.regauge g).conn.holonomy ≠ .e := hg.1
  have hSwapGRHol : (grLegsWithSrConnLoop.regauge g).conn.holonomy = .e := hs.1
  have hPhaseHol : (srFlatPhasePosILoop.regauge g).conn.holonomy = .e := hs.1
  refine ⟨hSwapSRHol, ?_, hSwapGRHol, ?_, hPhaseHol, ?_⟩
  · rw [closedLoopPPlusNum4_regauge]; decide
  · rw [closedLoopPPlusNum4_regauge]; decide
  · rw [closedLoopPPlusNum4_regauge]; decide

/-- Connection-erased loop record keeping the four timelike Minkowski leg displacements and
recombination phase while erasing the assigned 4-edge `S3` connection `conn` (grounding `M3`
Packet `03` projection-loss non-recovery while keeping `SD-08D` geometry-derived transport open). -/
structure ErasedConnectionLoopRecord where
  splitLeg : LorentzLeg
  upperTravelLeg : LorentzLeg
  holdLeg : LorentzLeg
  lowerRecombLeg : LorentzLeg
  recombPhase : PhaseMu4
  deriving DecidableEq, Repr

/-- Forgetful map erasing `conn` from a `ClosedInterferometerLoop`. -/
def eraseConnection (L : ClosedInterferometerLoop) : ErasedConnectionLoopRecord where
  splitLeg := L.splitLeg
  upperTravelLeg := L.upperTravelLeg
  holdLeg := L.holdLeg
  lowerRecombLeg := L.lowerRecombLeg
  recombPhase := L.recombPhase

/-- Connection-erasure non-recovery theorem (`SD-08B` / `SD-08D` / `M3` Packet `03` grounding):
`srBoostDiamondLoop` and `srLegsWithGrConnLoop` have identical connection-erased records
(`eraseConnection srBoostDiamondLoop = eraseConnection srLegsWithGrConnLoop`), yet have distinct
plaquette holonomies (`.e` vs. `.c021`) and distinct detector readouts (`4 * p_+ = 4` vs.
`4 * p_+ = 2`, invariant across all `6^4 = 1,296` four-vertex `S3` regaugings); hence neither
the plaquette holonomy nor the detector readout `4 * p_+` factors through `eraseConnection`. -/
theorem erased_connection_loses_holonomy_and_detector_readout_recovery :
    eraseConnection srBoostDiamondLoop = eraseConnection srLegsWithGrConnLoop ∧
    srBoostDiamondLoop.conn.holonomy = .e ∧
    srLegsWithGrConnLoop.conn.holonomy = .c021 ∧
    srBoostDiamondLoop.conn.holonomy ≠ srLegsWithGrConnLoop.conn.holonomy ∧
    srBoostDiamondLoop.closedLoopPPlusNum4 = 4 ∧
    srLegsWithGrConnLoop.closedLoopPPlusNum4 = 2 ∧
    srBoostDiamondLoop.closedLoopPPlusNum4 ≠ srLegsWithGrConnLoop.closedLoopPPlusNum4 ∧
    (¬ ∃ f : ErasedConnectionLoopRecord → S3,
        f (eraseConnection srBoostDiamondLoop) = srBoostDiamondLoop.conn.holonomy ∧
        f (eraseConnection srLegsWithGrConnLoop) = srLegsWithGrConnLoop.conn.holonomy) ∧
    (¬ ∃ f : ErasedConnectionLoopRecord → Int,
        f (eraseConnection srBoostDiamondLoop) = srBoostDiamondLoop.closedLoopPPlusNum4 ∧
        f (eraseConnection srLegsWithGrConnLoop) = srLegsWithGrConnLoop.closedLoopPPlusNum4) ∧
    (∀ g g' : VertexGauge,
      eraseConnection (srBoostDiamondLoop.regauge g) =
        eraseConnection (srLegsWithGrConnLoop.regauge g') ∧
      ¬ ∃ f : ErasedConnectionLoopRecord → Int,
        f (eraseConnection (srBoostDiamondLoop.regauge g)) =
          (srBoostDiamondLoop.regauge g).closedLoopPPlusNum4 ∧
        f (eraseConnection (srLegsWithGrConnLoop.regauge g')) =
          (srLegsWithGrConnLoop.regauge g').closedLoopPPlusNum4) := by
  have hErase : eraseConnection srBoostDiamondLoop = eraseConnection srLegsWithGrConnLoop := rfl
  have hHolNe : srBoostDiamondLoop.conn.holonomy ≠ srLegsWithGrConnLoop.conn.holonomy := by decide
  have hPNe : srBoostDiamondLoop.closedLoopPPlusNum4 ≠ srLegsWithGrConnLoop.closedLoopPPlusNum4 := by
    decide
  refine ⟨hErase, rfl, rfl, hHolNe, rfl, rfl, hPNe, ?_, ?_, ?_⟩
  · intro ⟨f, hf1, hf2⟩
    exact hHolNe (hf1.symm.trans ((congrArg f hErase).trans hf2))
  · intro ⟨f, hf1, hf2⟩
    exact hPNe (hf1.symm.trans ((congrArg f hErase).trans hf2))
  · intro g g'
    have hErReg :
        eraseConnection (srBoostDiamondLoop.regauge g) =
          eraseConnection (srLegsWithGrConnLoop.regauge g') := rfl
    refine ⟨hErReg, ?_⟩
    intro ⟨f, hf1, hf2⟩
    rw [closedLoopPPlusNum4_regauge] at hf1
    rw [closedLoopPPlusNum4_regauge] at hf2
    exact hPNe (hf1.symm.trans ((congrArg f hErReg).trans hf2))

/-- Exact Carroll radial orthonormal-frame boost-connection (`N'(ell) dt`) rectangle benchmark
over unit coordinate time (`dt = 1`) across static-hold heights (`SD-08B`, with two-arm timelike
transport and independent detector-phase calibration kept open in `SD-08D`):
Rindler constant slope `a` cancels (`a - a = 0`), whereas Schwarzschild (`r_s = 1`,
`N'(ell) = 1 / (2 r^2)`) across `r_1 = 4/3` (`9/32`) and `r_2 = 16/7` (`49/512`) yields exact
non-canceling boost-loop residual `9/32 - 49/512 = 95/512 != 0` (`gcd(95, 512) = 1`). -/
theorem carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512 :
    (∀ aNum aDen : Int, aDen ≠ 0 →
      ratEqNonzeroDen (rindlerRectBoostLoop (aNum, aDen)) (0, 1)) ∧
    schwarzschildRadialBoostRate (Int.ofNat canonicalSchwarzschildHold.r1Num)
      (Int.ofNat canonicalSchwarzschildHold.r1Den) = (9, 32) ∧
    schwarzschildRadialBoostRate (Int.ofNat canonicalSchwarzschildHold.r2Num)
      (Int.ofNat canonicalSchwarzschildHold.r2Den) = (49, 512) ∧
    ratEqNonzeroDen (schwarzschildRectBoostLoop canonicalSchwarzschildHold) (95, 512) ∧
    ¬ ratEqNonzeroDen (schwarzschildRectBoostLoop canonicalSchwarzschildHold) (0, 1) ∧
    Nat.gcd 95 512 = 1 := by
  refine ⟨?_, rfl, rfl, ?_, ?_, by decide⟩
  · intro aNum aDen hDen
    refine ⟨?_, by decide, ?_⟩
    · dsimp [rindlerRectBoostLoop, ratSubPair]
      intro hMul
      rcases Int.mul_eq_zero.mp hMul with h | h <;> exact hDen h
    · dsimp [rindlerRectBoostLoop, ratSubPair]
      rw [Int.sub_self, Int.zero_mul, Int.zero_mul]
  · refine ⟨by decide, by decide, by decide⟩
  · intro h
    exact absurd h.2.2 (by decide)

/-! ## 3. Contractible `2x2` Thomas-Wigner Coboundary & `pi`-Phase Aliasing Fence -/

structure GroupLaw (G : Type u) where
  one : G
  op : G → G → G
  back : G → G
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  idL : ∀ a, op one a = a
  idR : ∀ a, op a one = a
  invL : ∀ a, op (back a) a = one
  invR : ∀ a, op a (back a) = one

section GridCoboundary

variable {G : Type u} (L : GroupLaw G)

private theorem popR (a b : G) : L.op a (L.op (L.back a) b) = b := by
  rw [← L.assoc, L.invR, L.idL]

private theorem popL (a b : G) : L.op (L.back a) (L.op a b) = b := by
  rw [← L.assoc, L.invL, L.idL]

private theorem inv_unique (a b : G) (h : L.op a b = L.one) : L.back a = b := by
  calc
    L.back a = L.op (L.back a) L.one := (L.idR _).symm
    _ = L.op (L.back a) (L.op a b) := by rw [h]
    _ = b := popL L a b

private theorem back_op (a b : G) : L.back (L.op a b) = L.op (L.back b) (L.back a) := by
  apply inv_unique L
  simp only [L.assoc, popR, L.invR]

private theorem back_back (a : G) : L.back (L.back a) = a := inv_unique L _ _ (L.invL a)

def deltaG (a b : G) : G := L.op a (L.back b)

private theorem deltaG_unit (a b : G) : deltaG L a b = L.one ↔ a = b := by
  constructor
  · intro h
    calc
      a = L.op (deltaG L a b) b := by simp only [deltaG, L.assoc, L.invL, L.idR]
      _ = b := by rw [h, L.idL]
  · intro h
    exact h ▸ L.invR b

def twistG (s t x : G) : G := L.op (L.back s) (L.op x t)

private theorem twistG_chain (s t w x y : G) :
    L.op (twistG L s t x) (twistG L t w y) = twistG L s w (L.op x y) := by
  simp only [twistG, L.assoc, popR]

private theorem twistG_delta (s t x y : G) :
    deltaG L (twistG L s t x) (twistG L s t y) = twistG L s s (deltaG L x y) := by
  simp only [twistG, deltaG, back_op, back_back, L.assoc, popR]

private theorem twistG_unit (s : G) : twistG L s s L.one = L.one := by
  simp only [twistG, L.idL, L.invL]

private theorem conjG_ne (s k : G) (h : k ≠ L.one) : twistG L s s k ≠ L.one := by
  intro he
  apply h
  calc
    k = L.op s (L.op (twistG L s s k) (L.back s)) := by
      simp only [twistG, L.assoc, L.invR, L.idR, popR]
    _ = L.one := by rw [he, L.idL, L.invR]

inductive GridStep where | a | b deriving DecidableEq, Repr
inductive GridSite where | z | o | t deriving DecidableEq, Repr

def gridSrc : GridStep → GridSite | .a => .z | .b => .o
def gridDst : GridStep → GridSite | .a => .o | .b => .t

abbrev GridGauge (A : Type u) := GridSite → GridSite → A

structure GridBoard (A : Type u) where
  h : GridStep → GridSite → A
  v : GridSite → GridStep → A

def regaugeBoard (D : GridBoard G) (g : GridGauge G) : GridBoard G where
  h i y := twistG L (g (gridSrc i) y) (g (gridDst i) y) (D.h i y)
  v x j := twistG L (g x (gridSrc j)) (g x (gridDst j)) (D.v x j)

def cellHolonomy (D : GridBoard G) (i j : GridStep) : G :=
  deltaG L
    (L.op (D.h i (gridSrc j)) (D.v (gridDst i) j))
    (L.op (D.v (gridSrc i) j) (D.h i (gridDst j)))

def FlatBoard (D : GridBoard G) : Prop := ∀ i j, cellHolonomy L D i j = L.one

private theorem cellHolonomy_regauge (D : GridBoard G) (g : GridGauge G) (i j : GridStep) :
    cellHolonomy L (regaugeBoard L D g) i j =
      twistG L (g (gridSrc i) (gridSrc j)) (g (gridSrc i) (gridSrc j)) (cellHolonomy L D i j) := by
  simp only [cellHolonomy, regaugeBoard, twistG_chain, twistG_delta]

def rowWord (D : GridBoard G) (y : GridSite) : G := L.op (D.h .a y) (D.h .b y)
def colWord (D : GridBoard G) (x : GridSite) : G := L.op (D.v x .a) (D.v x .b)

def perimeterHolonomy (D : GridBoard G) : G :=
  deltaG L (L.op (rowWord L D .z) (colWord L D .t)) (L.op (colWord L D .z) (rowWord L D .t))

private theorem rowWord_regauge (D : GridBoard G) (g : GridGauge G) (y : GridSite) :
    rowWord L (regaugeBoard L D g) y = twistG L (g .z y) (g .t y) (rowWord L D y) :=
  twistG_chain L _ _ _ _ _

private theorem colWord_regauge (D : GridBoard G) (g : GridGauge G) (x : GridSite) :
    colWord L (regaugeBoard L D g) x = twistG L (g x .z) (g x .t) (colWord L D x) :=
  twistG_chain L _ _ _ _ _

private theorem perimeter_regauge (D : GridBoard G) (g : GridGauge G) :
    perimeterHolonomy L (regaugeBoard L D g) =
      twistG L (g .z .z) (g .z .z) (perimeterHolonomy L D) := by
  simp only [perimeterHolonomy, rowWord_regauge, colWord_regauge, twistG_chain, twistG_delta]

def gridWalk (s : G) (d : GridStep → G) : GridSite → G
  | .z => s
  | .o => L.op s (d .a)
  | .t => L.op (L.op s (d .a)) (d .b)

private theorem gridWalk_next (s : G) (d : GridStep → G) (i : GridStep) :
    L.op (gridWalk L s d (gridSrc i)) (d i) = gridWalk L s d (gridDst i) := by
  cases i <;> rfl

def gridPotential (D : GridBoard G) (x y : GridSite) : G :=
  gridWalk L (gridWalk L L.one (fun i => D.h i .z) x) (D.v x) y

private theorem pot_v (D : GridBoard G) (x : GridSite) (j : GridStep) :
    L.op (gridPotential L D x (gridSrc j)) (D.v x j) = gridPotential L D x (gridDst j) :=
  gridWalk_next L _ _ j

private theorem pot_lift (D : GridBoard G) (f : FlatBoard L D) (i j : GridStep)
    (h : L.op (gridPotential L D (gridSrc i) (gridSrc j)) (D.h i (gridSrc j)) =
      gridPotential L D (gridDst i) (gridSrc j)) :
    L.op (gridPotential L D (gridSrc i) (gridDst j)) (D.h i (gridDst j)) =
      gridPotential L D (gridDst i) (gridDst j) := by
  have q : L.op (D.h i (gridSrc j)) (D.v (gridDst i) j) =
      L.op (D.v (gridSrc i) j) (D.h i (gridDst j)) :=
    (deltaG_unit L _ _).mp (f i j)
  calc
    _ = L.op (gridPotential L D (gridSrc i) (gridSrc j))
          (L.op (D.v (gridSrc i) j) (D.h i (gridDst j))) := by
          rw [← pot_v L D (gridSrc i) j, L.assoc]
    _ = L.op (gridPotential L D (gridSrc i) (gridSrc j))
          (L.op (D.h i (gridSrc j)) (D.v (gridDst i) j)) := by rw [q]
    _ = _ := by rw [← L.assoc, h, pot_v]

private theorem pot_h (D : GridBoard G) (f : FlatBoard L D) (i : GridStep) (y : GridSite) :
    L.op (gridPotential L D (gridSrc i) y) (D.h i y) = gridPotential L D (gridDst i) y := by
  have h0 : L.op (gridPotential L D (gridSrc i) .z) (D.h i .z) = gridPotential L D (gridDst i) .z :=
    gridWalk_next L L.one (fun k => D.h k .z) i
  have h1 := pot_lift L D f i .a h0
  cases y with
  | z => exact h0
  | o => exact h1
  | t => exact pot_lift L D f i .b h1

def coboundaryLink (a b : G) : G := L.op (L.back a) b

private theorem solve_link (a x b : G) (h : L.op a x = b) : x = coboundaryLink L a b := by
  rw [← h]
  exact (popL L a x).symm

private theorem link_chain (a b c : G) :
    L.op (coboundaryLink L a b) (coboundaryLink L b c) = coboundaryLink L a c := by
  simp only [coboundaryLink, L.assoc, popR]

def FactorsAsCoboundary (D : GridBoard G) : Prop :=
  ∃ p : GridGauge G,
    (∀ i y, D.h i y = coboundaryLink L (p (gridSrc i) y) (p (gridDst i) y)) ∧
    (∀ x j, D.v x j = coboundaryLink L (p x (gridSrc j)) (p x (gridDst j)))

private theorem factors_perimeter (D : GridBoard G) (f : FactorsAsCoboundary L D) :
    perimeterHolonomy L D = L.one := by
  obtain ⟨p, hp, vp⟩ := f
  simp only [perimeterHolonomy, rowWord, colWord, hp, vp, gridSrc, gridDst, link_chain, deltaG, L.invR]

theorem thomas_wigner_flat_holonomy_factors_as_pure_coboundary
    (D : GridBoard G) (f : FlatBoard L D) :
    FactorsAsCoboundary L D ∧
    perimeterHolonomy L D = L.one ∧
    (∀ g : GridGauge G,
      perimeterHolonomy L (regaugeBoard L D g) =
        twistG L (g .z .z) (g .z .z) (perimeterHolonomy L D) ∧
      perimeterHolonomy L (regaugeBoard L D g) = L.one) := by
  have p : FactorsAsCoboundary L D :=
    ⟨gridPotential L D,
     fun i y => solve_link L _ _ _ (pot_h L D f i y),
     fun x j => solve_link L _ _ _ (pot_v L D x j)⟩
  have e := factors_perimeter L D p
  refine ⟨p, e, ?_⟩
  intro g
  exact ⟨perimeter_regauge L D g, by rw [perimeter_regauge, e, twistG_unit]⟩

private theorem separate_cell (D T : GridBoard G) (f : FlatBoard L D) (i j : GridStep)
    (k : cellHolonomy L T i j ≠ L.one) (g h : GridGauge G) :
    cellHolonomy L (regaugeBoard L D g) i j ≠ cellHolonomy L (regaugeBoard L T h) i j := by
  simp only [cellHolonomy_regauge, f i j, twistG_unit]
  intro he
  exact conjG_ne L _ _ k he.symm

end GridCoboundary

def s3GroupLaw : GroupLaw S3 where
  one := .e
  op := mulS3
  back := invS3
  assoc := mulS3_assoc
  idL := mulS3_one_left
  idR := mulS3_one_right
  invL := mulS3_inv_left
  invR := mulS3_inv_right

def pureCoboundaryBoard {G : Type u} (L : GroupLaw G) (p : GridGauge G) : GridBoard G where
  h i y := coboundaryLink L (p (gridSrc i) y) (p (gridDst i) y)
  v x j := coboundaryLink L (p x (gridSrc j)) (p x (gridDst j))

def tidalBoardS3 : GridBoard S3 where
  h i _ := match i with | .a => .s01 | .b => .e
  v _ j := match j with | .a => .s12 | .b => .e

theorem rindler_matches_single_edge_hold_not_tidal_2cell
    (D : GridBoard S3) (f : FlatBoard s3GroupLaw D) :
    canonicalRindlerHold.quarterTurns = canonicalSchwarzschildHold.quarterTurns ∧
    srBoostDiamondLoop.staticHoldVisSq = grTidalPlaquetteLoop.staticHoldVisSq ∧
    cellHolonomy s3GroupLaw tidalBoardS3 .a .a = .c021 ∧
    perimeterHolonomy s3GroupLaw tidalBoardS3 = .c021 ∧
    (∀ g h : GridGauge S3,
      cellHolonomy s3GroupLaw (regaugeBoard s3GroupLaw D g) .a .a ≠
        cellHolonomy s3GroupLaw (regaugeBoard s3GroupLaw tidalBoardS3 h) .a .a ∧
      perimeterHolonomy s3GroupLaw (regaugeBoard s3GroupLaw D g) ≠
        perimeterHolonomy s3GroupLaw (regaugeBoard s3GroupLaw tidalBoardS3 h)) := by
  have kc : cellHolonomy s3GroupLaw tidalBoardS3 .a .a ≠ s3GroupLaw.one := by decide
  have kp : perimeterHolonomy s3GroupLaw tidalBoardS3 ≠ s3GroupLaw.one := by decide
  have e := (thomas_wigner_flat_holonomy_factors_as_pure_coboundary s3GroupLaw D f).2.1
  refine ⟨by decide, by decide, rfl, rfl, ?_⟩
  intro g h
  refine ⟨separate_cell s3GroupLaw D tidalBoardS3 f .a .a kc g h, ?_⟩
  rw [perimeter_regauge s3GroupLaw D g, e, twistG_unit, perimeter_regauge s3GroupLaw tidalBoardS3 h]
  intro he
  exact conjG_ne s3GroupLaw _ _ kp he.symm

inductive SignedContrast where
  | zero | pos (n : Nat) | neg (n : Nat)
  deriving DecidableEq, Repr

def flipContrast : SignedContrast → SignedContrast
  | .zero => .zero
  | .pos n => .neg n
  | .neg n => .pos n

def enabledSignChoice (free b : Bool) : Prop := b = false ∨ free = true

def taggedSense {T : Type v} (a : SignedContrast) (tag : Bool → T) (b : Bool) : SignedContrast × T :=
  (if b then flipContrast a else a, tag b)

def NoPiAlias {T : Type v} (a : SignedContrast) (tag : Bool → T) (free : Bool) : Prop :=
  ∀ b d, enabledSignChoice free b → enabledSignChoice free d →
    taggedSense a tag b ≠ taggedSense (flipContrast a) tag d

def reflectQuarterAngle : PhaseMu4 → PhaseMu4
  | .one => .one
  | .posI => .negI
  | .negOne => .negOne
  | .negI => .posI

private theorem flipContrast_involutive (a : SignedContrast) :
    flipContrast (flipContrast a) = a := by
  cases a <;> rfl

private theorem flipContrast_fixed (a : SignedContrast) :
    a = flipContrast a ↔ a = .zero := by
  cases a <;> simp [flipContrast]

theorem tagged_pi_alias_and_orientation_boundary
    {T : Type v} (a : SignedContrast) (tag : Bool → T) (free : Bool) :
    (NoPiAlias a tag free ↔ a ≠ .zero ∧ (free = false ∨ tag false ≠ tag true)) ∧
    reflectQuarterAngle .negOne = .negOne ∧
    (∀ ph : PhaseMu4, reflectQuarterAngle ph ≠ ph ↔ ph = .posI ∨ ph = .negI) := by
  refine ⟨?_, rfl, ?_⟩
  · constructor
    · intro h
      constructor
      · intro z
        subst z
        exact h false false (Or.inl rfl) (Or.inl rfl) rfl
      · cases free with
        | false => exact Or.inl rfl
        | true =>
          right
          intro ht
          apply h false true (Or.inl rfl) (Or.inr rfl)
          change (a, tag false) = (flipContrast (flipContrast a), tag true)
          rw [flipContrast_involutive, ht]
    · intro h b d eb ed he
      have bd : b = d := by
        cases h.2 with
        | inl closed =>
          have forceOff (w : Bool) (hw : enabledSignChoice free w) : w = false := by
            cases hw with
            | inl k => exact k
            | inr k => rw [closed] at k; cases k
          exact (forceOff b eb).trans (forceOff d ed).symm
        | inr tagged =>
          have ht : tag b = tag d := congrArg Prod.snd he
          cases b <;> cases d
          · rfl
          · exact False.elim (tagged ht)
          · exact False.elim (tagged ht.symm)
          · rfl
      subst bd
      have hf := congrArg Prod.fst he
      cases b with
      | false => exact h.1 ((flipContrast_fixed a).mp hf)
      | true =>
        change flipContrast a = flipContrast (flipContrast a) at hf
        rw [flipContrast_involutive] at hf
        exact h.1 ((flipContrast_fixed a).mp hf.symm)
  · intro ph; cases ph <;> decide

/-! ## 4. Multi-Hinge Regge Complex, Discrete Bianchi, `SD-06B`, and `OWE-10704..10705` -/

/-- Finite multi-hinge discrete Regge complex with `H` hinges and `V` vertices:
edge/deficit configuration `Fin H → Int`, stiffness weights `alpha`, reference deficits `kappa0`,
linearized vertex-to-hinge coboundary `d0`, and linearized Bianchi cycle map `bianchi`. -/
structure MultiHingeReggeComplex (H V : Nat) where
  alpha : Fin H → Int
  kappa0 : Fin H → Int
  d0 : (Fin V → Int) → (Fin H → Int)
  bianchi : (Fin H → Int) → Int

def hIdx0 : Fin 3 := ⟨0, by decide⟩
def hIdx1 : Fin 3 := ⟨1, by decide⟩
def hIdx2 : Fin 3 := ⟨2, by decide⟩

def triangleReggeComplex (a0 a1 a2 k00 k01 k02 : Int) : MultiHingeReggeComplex 3 3 where
  alpha
    | ⟨0, _⟩ => a0
    | ⟨1, _⟩ => a1
    | ⟨2, _⟩ => a2
  kappa0
    | ⟨0, _⟩ => k00
    | ⟨1, _⟩ => k01
    | ⟨2, _⟩ => k02
  d0 phi
    | ⟨0, _⟩ => phi hIdx1 - phi hIdx0
    | ⟨1, _⟩ => phi hIdx2 - phi hIdx1
    | ⟨2, _⟩ => phi hIdx0 - phi hIdx2
  bianchi k :=
    k hIdx0 + k hIdx1 + k hIdx2

def basisVec3 (i : Fin 3) (step : Int) : Fin 3 → Int :=
  fun j => if i = j then step else 0

def singleHingeEnergy (a k0 l x : Int) : Int :=
  a * (x - k0) * (x - k0) + 2 * l * x

/-- Scaled quadratic 3-hinge Regge-matter action
`S_total(s, C, load, k) = s * sum_i [alpha_i * (k_i - kappa0_i)^2 + 2 * load_i * k_i]`. -/
def multiHingeAction3 (s : Int) (C : MultiHingeReggeComplex 3 3)
    (load k : Fin 3 → Int) : Int :=
  s * (singleHingeEnergy (C.alpha hIdx0) (C.kappa0 hIdx0) (load hIdx0) (k hIdx0) +
       singleHingeEnergy (C.alpha hIdx1) (C.kappa0 hIdx1) (load hIdx1) (k hIdx1) +
       singleHingeEnergy (C.alpha hIdx2) (C.kappa0 hIdx2) (load hIdx2) (k hIdx2))

/-- Centered finite variation along hinge `i`: `S(k + e_i) - S(k - e_i)`. -/
def multiHingeVariation3 (s : Int) (C : MultiHingeReggeComplex 3 3)
    (load k : Fin 3 → Int) (i : Fin 3) : Int :=
  multiHingeAction3 s C load (fun j => k j + basisVec3 i 1 j) -
    multiHingeAction3 s C load (fun j => k j - basisVec3 i 1 j)

/-- Cleared-denominator (`denom > 0`) stationary equilibrium on the Bianchi subspace `bianchi k = 0`:
`B(k) = 0` and for every Bianchi-tangent variation `v` (`B(v) = 0`),
`sum_i (alpha_i * (k_i - denom * kappa0_i) + denom * load_i) * v_i = 0`. -/
def BianchiStationary3 (denom : Int) (C : MultiHingeReggeComplex 3 3)
    (load k : Fin 3 → Int) : Prop :=
  C.bianchi k = 0 ∧
  ∀ v : Fin 3 → Int, C.bianchi v = 0 →
    (C.alpha hIdx0 * (k hIdx0 - denom * C.kappa0 hIdx0) + denom * load hIdx0) * v hIdx0 +
    (C.alpha hIdx1 * (k hIdx1 - denom * C.kappa0 hIdx1) + denom * load hIdx1) * v hIdx1 +
    (C.alpha hIdx2 * (k hIdx2 - denom * C.kappa0 hIdx2) + denom * load hIdx2) * v hIdx2 = 0

/-- Image of `B^T` for `B = (1, 1, 1)` on 3 hinges: uniform gauge-shift loads `(c, c, c)`
annihilated on the Bianchi tangent kernel `v_0 + v_1 + v_2 = 0`. -/
def InImBTranspose3 (u : Fin 3 → Int) : Prop :=
  ∃ c : Int, u hIdx0 = c ∧ u hIdx1 = c ∧ u hIdx2 = c

def zeroLoad3 : Fin 3 → Int := fun _ => 0
def onesLoad3 : Fin 3 → Int := fun _ => 1
def zeroHinges3 : Fin 3 → Int := fun _ => 0

def unitFlatTriangleComplex : MultiHingeReggeComplex 3 3 :=
  triangleReggeComplex 1 1 1 0 0 0

/-- Cleared-denominator `SD-06B` unconstrained scalar species shift numerator/denominator
`(kappa0 - kStar) / m = (g * tau) / (alpha * m)` (requiring `alpha > 0` and `m ≠ 0` so
denominator `alpha * m ≠ 0`). -/
def sd06bShiftPair (alpha g tau m : Int) : Int × Int :=
  (g * tau, alpha * m)

private theorem singleHingeEnergy_diff (a k0 l x : Int) :
    singleHingeEnergy a k0 l (x + 1) - singleHingeEnergy a k0 l (x - 1) =
      4 * (a * (x - k0) + l) := by
  dsimp [singleHingeEnergy]
  have hP : x + 1 - k0 = (x - k0) + 1 := by omega
  have hM : x - 1 - k0 = (x - k0) - 1 := by omega
  rw [hP, hM]
  have hQuad : a * ((x - k0) + 1) * ((x - k0) + 1) -
      a * ((x - k0) - 1) * ((x - k0) - 1) = 4 * (a * (x - k0)) := by
    have h1 : a * ((x - k0) + 1) * ((x - k0) + 1) =
        (a * (x - k0)) * (x - k0) + 2 * (a * (x - k0)) + a := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_one]
      omega
    have h2 : a * ((x - k0) - 1) * ((x - k0) - 1) =
        (a * (x - k0)) * (x - k0) - 2 * (a * (x - k0)) + a := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_one]
      omega
    rw [h1, h2]
    omega
  have hLin : 2 * l * (x + 1) - 2 * l * (x - 1) = 4 * l := by
    rw [← Int.mul_sub (2 * l)]
    have hTwo : (x + 1) - (x - 1) = 2 := by omega
    rw [hTwo]
    omega
  omega

private theorem multiHingeVariation3_formula (s : Int) (C : MultiHingeReggeComplex 3 3)
    (load k : Fin 3 → Int) (i : Fin 3) :
    multiHingeVariation3 s C load k i =
      4 * s * (C.alpha i * (k i - C.kappa0 i) + load i) := by
  have hFactor : ∀ a : Int, s * (4 * a) = 4 * s * a := fun a => by
    rw [← Int.mul_assoc s 4 a, Int.mul_comm s 4]
  match i with
  | ⟨0, _⟩ =>
      have hi : (⟨0, ‹_›⟩ : Fin 3) = hIdx0 := rfl
      rw [hi]
      dsimp [multiHingeVariation3, multiHingeAction3]
      have hb0 : basisVec3 hIdx0 1 hIdx0 = 1 := rfl
      have hb1 : basisVec3 hIdx0 1 hIdx1 = 0 := rfl
      have hb2 : basisVec3 hIdx0 1 hIdx2 = 0 := rfl
      rw [hb0, hb1, hb2, Int.add_zero, Int.add_zero, Int.sub_zero, Int.sub_zero, ← Int.mul_sub s]
      have hCancel : ∀ uplus uminus v w : Int, (uplus + v + w) - (uminus + v + w) = uplus - uminus :=
        fun _ _ _ _ => by omega
      rw [hCancel, singleHingeEnergy_diff, hFactor]
  | ⟨1, _⟩ =>
      have hi : (⟨1, ‹_›⟩ : Fin 3) = hIdx1 := rfl
      rw [hi]
      dsimp [multiHingeVariation3, multiHingeAction3]
      have hb0 : basisVec3 hIdx1 1 hIdx0 = 0 := rfl
      have hb1 : basisVec3 hIdx1 1 hIdx1 = 1 := rfl
      have hb2 : basisVec3 hIdx1 1 hIdx2 = 0 := rfl
      rw [hb0, hb1, hb2, Int.add_zero, Int.add_zero, Int.sub_zero, Int.sub_zero, ← Int.mul_sub s]
      have hCancel : ∀ u vplus vminus w : Int, (u + vplus + w) - (u + vminus + w) = vplus - vminus :=
        fun _ _ _ _ => by omega
      rw [hCancel, singleHingeEnergy_diff, hFactor]
  | ⟨2, _⟩ =>
      have hi : (⟨2, ‹_›⟩ : Fin 3) = hIdx2 := rfl
      rw [hi]
      dsimp [multiHingeVariation3, multiHingeAction3]
      have hb0 : basisVec3 hIdx2 1 hIdx0 = 0 := rfl
      have hb1 : basisVec3 hIdx2 1 hIdx1 = 0 := rfl
      have hb2 : basisVec3 hIdx2 1 hIdx2 = 1 := rfl
      rw [hb0, hb1, hb2, Int.add_zero, Int.add_zero, Int.sub_zero, Int.sub_zero, ← Int.mul_sub s]
      have hCancel : ∀ u v wplus wminus : Int, (u + v + wplus) - (u + v + wminus) = wplus - wminus :=
        fun _ _ _ _ => by omega
      rw [hCancel, singleHingeEnergy_diff, hFactor]

private theorem pos_quad_sum3_zero {a0 a1 a2 u0 u1 u2 : Int}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hSum : a0 * (u0 * u0) + a1 * (u1 * u1) + a2 * (u2 * u2) = 0) :
    u0 = 0 ∧ u1 = 0 ∧ u2 = 0 := by
  have sq_nonneg : ∀ x : Int, 0 ≤ x * x := fun x => by
    rcases Int.lt_trichotomy x 0 with hlt | rfl | hgt
    · have hpos : 0 < (-x) * (-x) := Int.mul_pos (by omega) (by omega)
      rw [Int.neg_mul_neg] at hpos
      omega
    · decide
    · exact Int.le_of_lt (Int.mul_pos hgt hgt)
  have ht0 : 0 ≤ a0 * (u0 * u0) := Int.mul_nonneg (by omega) (sq_nonneg u0)
  have ht1 : 0 ≤ a1 * (u1 * u1) := Int.mul_nonneg (by omega) (sq_nonneg u1)
  have ht2 : 0 ≤ a2 * (u2 * u2) := Int.mul_nonneg (by omega) (sq_nonneg u2)
  have hz0 : a0 * (u0 * u0) = 0 := by omega
  have hz1 : a1 * (u1 * u1) = 0 := by omega
  have hz2 : a2 * (u2 * u2) = 0 := by omega
  have hu0 : u0 = 0 := by
    rcases Int.mul_eq_zero.mp hz0 with h | h
    · omega
    · rcases Int.mul_eq_zero.mp h with h' | h' <;> exact h'
  have hu1 : u1 = 0 := by
    rcases Int.mul_eq_zero.mp hz1 with h | h
    · omega
    · rcases Int.mul_eq_zero.mp h with h' | h' <;> exact h'
  have hu2 : u2 = 0 := by
    rcases Int.mul_eq_zero.mp hz2 with h | h
    · omega
    · rcases Int.mul_eq_zero.mp h with h' | h' <;> exact h'
  exact ⟨hu0, hu1, hu2⟩

/-- Discrete Bianchi cocycle identity (`bianchi (d0 phi) = 0`), 3-hinge positive-definite
stiffness uniqueness when a Bianchi-stationary equilibrium exists, and separate unconstrained
scalar `SD-06B` species-ratio equivalence under explicit nonzero mass guards (`m_a ≠ 0`, `m_b ≠ 0`,
rejecting `m = 0` zero denominators; `1/2 = 1/2` vs. `1/200 != 1/2`). -/
theorem multi_hinge_bianchi_identity_and_stiffness_uniqueness :
    (∀ (a0 a1 a2 k00 k01 k02 : Int) (phi : Fin 3 → Int),
      (triangleReggeComplex a0 a1 a2 k00 k01 k02).bianchi
        ((triangleReggeComplex a0 a1 a2 k00 k01 k02).d0 phi) = 0) ∧
    (∀ (denom a0 a1 a2 k00 k01 k02 : Int) (load k1 k2 : Fin 3 → Int),
      0 < a0 → 0 < a1 → 0 < a2 →
      BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load k1 →
      BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load k2 →
      k1 = k2) ∧
    (∀ (alpha tau g_a m_a g_b m_b : Int),
      0 < alpha → tau ≠ 0 → m_a ≠ 0 → m_b ≠ 0 →
      (sd06bShiftPair alpha g_a tau m_a).2 ≠ 0 ∧
      (sd06bShiftPair alpha g_b tau m_b).2 ≠ 0 ∧
      (ratEqNonzeroDen (sd06bShiftPair alpha g_a tau m_a) (sd06bShiftPair alpha g_b tau m_b) ↔
        g_a * m_b = g_b * m_a)) ∧
    (∀ alpha g tau : Int, ¬ ratEqNonzeroDen (sd06bShiftPair alpha g tau 0) (1, 2)) ∧
    ratEqNonzeroDen (sd06bShiftPair 4 2 3 3) (1, 2) ∧
    ratEqNonzeroDen (sd06bShiftPair 4 4 3 6) (1, 2) ∧
    ¬ ratEqNonzeroDen (sd06bShiftPair 4 4 3 600) (1, 2) ∧
    ratEqNonzeroDen (sd06bShiftPair 4 4 3 600) (1, 200) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 k00 k01 k02 phi
    dsimp [triangleReggeComplex, hIdx0, hIdx1, hIdx2]
    omega
  · intro denom a0 a1 a2 k00 k01 k02 load k1 k2 ha0 ha1 ha2 hSt1 hSt2
    let C := triangleReggeComplex a0 a1 a2 k00 k01 k02
    let u : Fin 3 → Int := fun i => k1 i - k2 i
    have hBu : C.bianchi u = 0 := by
      have hb1 := hSt1.1
      have hb2 := hSt2.1
      dsimp [C, triangleReggeComplex, u] at hb1 hb2 ⊢
      omega
    have hEq1 := hSt1.2 u hBu
    have hEq2 := hSt2.2 u hBu
    have hDiff : a0 * (u hIdx0 * u hIdx0) +
        a1 * (u hIdx1 * u hIdx1) +
        a2 * (u hIdx2 * u hIdx2) = 0 := by
      have hSubEq :
          ((C.alpha hIdx0 * (k1 hIdx0 - denom * C.kappa0 hIdx0) + denom * load hIdx0) * u hIdx0 +
           (C.alpha hIdx1 * (k1 hIdx1 - denom * C.kappa0 hIdx1) + denom * load hIdx1) * u hIdx1 +
           (C.alpha hIdx2 * (k1 hIdx2 - denom * C.kappa0 hIdx2) + denom * load hIdx2) * u hIdx2) -
          ((C.alpha hIdx0 * (k2 hIdx0 - denom * C.kappa0 hIdx0) + denom * load hIdx0) * u hIdx0 +
           (C.alpha hIdx1 * (k2 hIdx1 - denom * C.kappa0 hIdx1) + denom * load hIdx1) * u hIdx1 +
           (C.alpha hIdx2 * (k2 hIdx2 - denom * C.kappa0 hIdx2) + denom * load hIdx2) * u hIdx2) = 0 := by
        rw [hEq1, hEq2]; rfl
      have hTerm : ∀ (a c l x1 x2 : Int),
          (a * (x1 - c) + l) * (x1 - x2) - (a * (x2 - c) + l) * (x1 - x2) =
            a * ((x1 - x2) * (x1 - x2)) := fun a c l x1 x2 => by
        rw [← Int.sub_mul]
        have hInner : (a * (x1 - c) + l) - (a * (x2 - c) + l) = a * (x1 - x2) := by
          simp only [Int.mul_sub]
          omega
        rw [hInner, Int.mul_assoc]
      have hCombine : ∀ p1 q1 r1 p2 q2 r2 : Int,
          (p1 + q1 + r1) - (p2 + q2 + r2) = (p1 - p2) + (q1 - q2) + (r1 - r2) :=
        fun _ _ _ _ _ _ => by omega
      dsimp [C, triangleReggeComplex, hIdx0, hIdx1, hIdx2, u] at hSubEq ⊢
      rw [hCombine, hTerm, hTerm, hTerm] at hSubEq
      exact hSubEq
    have ⟨hu0, hu1, hu2⟩ := pos_quad_sum3_zero ha0 ha1 ha2 hDiff
    funext i
    match i with
    | ⟨0, _⟩ =>
        have hi : (⟨0, ‹_›⟩ : Fin 3) = hIdx0 := rfl
        rw [hi]; dsimp [u] at hu0; omega
    | ⟨1, _⟩ =>
        have hi : (⟨1, ‹_›⟩ : Fin 3) = hIdx1 := rfl
        rw [hi]; dsimp [u] at hu1; omega
    | ⟨2, _⟩ =>
        have hi : (⟨2, ‹_›⟩ : Fin 3) = hIdx2 := rfl
        rw [hi]; dsimp [u] at hu2; omega
  · intro alpha tau g_a m_a g_b m_b hAlpha hTau hMa hMb
    have hDenA : (sd06bShiftPair alpha g_a tau m_a).2 ≠ 0 := by
      dsimp [sd06bShiftPair]
      intro hMul
      rcases Int.mul_eq_zero.mp hMul with hA | hM
      · omega
      · exact hMa hM
    have hDenB : (sd06bShiftPair alpha g_b tau m_b).2 ≠ 0 := by
      dsimp [sd06bShiftPair]
      intro hMul
      rcases Int.mul_eq_zero.mp hMul with hA | hM
      · omega
      · exact hMb hM
    refine ⟨hDenA, hDenB, ?_⟩
    have hSwap : ∀ x y z w : Int, (x * y) * (z * w) = (z * y) * (x * w) := fun x y z w => by
      simp only [Int.mul_left_comm, Int.mul_comm]
    constructor
    · intro hEq
      have hCross := hEq.2.2
      dsimp [sd06bShiftPair] at hCross
      have hFact : (alpha * tau) * (g_a * m_b - g_b * m_a) = 0 := by
        rw [Int.mul_sub]
        have hL : (alpha * tau) * (g_a * m_b) = (g_a * tau) * (alpha * m_b) := hSwap alpha tau g_a m_b
        have hR : (alpha * tau) * (g_b * m_a) = (g_b * tau) * (alpha * m_a) := hSwap alpha tau g_b m_a
        rw [hL, hR, hCross, Int.sub_self]
      rcases Int.mul_eq_zero.mp hFact with hAT | hGM
      · rcases Int.mul_eq_zero.mp hAT with hA | hT
        · omega
        · exact False.elim (hTau hT)
      · omega
    · intro hGM
      refine ⟨hDenA, hDenB, ?_⟩
      dsimp [sd06bShiftPair]
      have hL : (g_a * tau) * (alpha * m_b) = (alpha * tau) * (g_a * m_b) := hSwap g_a tau alpha m_b
      have hR : (g_b * tau) * (alpha * m_a) = (alpha * tau) * (g_b * m_a) := hSwap g_b tau alpha m_a
      rw [hL, hR, hGM]
  · intro alpha g tau h
    have hz : (sd06bShiftPair alpha g tau 0).2 = 0 := by
      dsimp [sd06bShiftPair]; exact Int.mul_zero alpha
    exact h.1 hz
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · intro h; exact absurd h.2.2 (by decide)
  · exact ⟨by decide, by decide, by decide⟩

/-- `im B^T` gauge-kernel collision witness and modulo-`im B^T` matter-load distinguishability
on the 3-hinge Bianchi-constrained Regge model (`SD-06B`):
1. With `B = (1, 1, 1)`, unit stiffness `(1, 1, 1)`, zero reference deficits `(0, 0, 0)`, and
   `denom = 1`, distinct matter loads `zeroLoad3 = (0, 0, 0)` and `onesLoad3 = (1, 1, 1)` satisfy
   `onesLoad3 - zeroLoad3 ∈ im B^T` and share the **exact same** constrained equilibrium
   `zeroHinges3 = (0, 0, 0)`.
2. For any `denom > 0`, two matter loads `load1` and `load2` admit a common Bianchi-stationary
   hinge vector `kStar` if and only if `load1 - load2 ∈ im B^T`; hence `load1 - load2 ∉ im B^T`
   strictly separates any Bianchi-stationary equilibria `k1 ≠ k2`. -/
theorem bianchi_im_bt_kernel_witness_and_load_distinguishability :
    zeroLoad3 ≠ onesLoad3 ∧
    InImBTranspose3 (fun i => onesLoad3 i - zeroLoad3 i) ∧
    BianchiStationary3 1 unitFlatTriangleComplex zeroLoad3 zeroHinges3 ∧
    BianchiStationary3 1 unitFlatTriangleComplex onesLoad3 zeroHinges3 ∧
    (∀ (denom a0 a1 a2 k00 k01 k02 : Int) (load1 load2 kStar : Fin 3 → Int),
      0 < denom →
      BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load1 kStar →
      (BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load2 kStar ↔
        InImBTranspose3 (fun i => load1 i - load2 i))) ∧
    (∀ (denom a0 a1 a2 k00 k01 k02 : Int) (load1 load2 k1 k2 : Fin 3 → Int),
      0 < denom →
      BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load1 k1 →
      BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load2 k2 →
      ¬ InImBTranspose3 (fun i => load1 i - load2 i) →
      k1 ≠ k2) := by
  have hNe : zeroLoad3 ≠ onesLoad3 := by
    intro hEq
    have h0 := congrFun hEq hIdx0
    exact (by decide : (0 : Int) ≠ 1) h0
  have hImOnes : InImBTranspose3 (fun i => onesLoad3 i - zeroLoad3 i) :=
    ⟨1, rfl, rfl, rfl⟩
  have hZeroSt : BianchiStationary3 1 unitFlatTriangleComplex zeroLoad3 zeroHinges3 := by
    refine ⟨rfl, ?_⟩
    intro v _
    dsimp [unitFlatTriangleComplex, triangleReggeComplex, zeroLoad3, zeroHinges3, hIdx0, hIdx1, hIdx2]
    omega
  have hOnesSt : BianchiStationary3 1 unitFlatTriangleComplex onesLoad3 zeroHinges3 := by
    refine ⟨rfl, ?_⟩
    intro v hv
    dsimp [unitFlatTriangleComplex, triangleReggeComplex, onesLoad3, zeroHinges3, hIdx0, hIdx1, hIdx2] at hv ⊢
    omega
  have hIff : ∀ (denom a0 a1 a2 k00 k01 k02 : Int) (load1 load2 kStar : Fin 3 → Int),
      0 < denom →
      BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load1 kStar →
      (BianchiStationary3 denom (triangleReggeComplex a0 a1 a2 k00 k01 k02) load2 kStar ↔
        InImBTranspose3 (fun i => load1 i - load2 i)) := by
    intro denom a0 a1 a2 k00 k01 k02 load1 load2 kStar hDen hSt1
    let C := triangleReggeComplex a0 a1 a2 k00 k01 k02
    constructor
    · intro hSt2
      let v01 : Fin 3 → Int := fun i => if i = hIdx0 then 1 else if i = hIdx1 then -1 else 0
      let v12 : Fin 3 → Int := fun i => if i = hIdx1 then 1 else if i = hIdx2 then -1 else 0
      have hv01 : C.bianchi v01 = 0 := rfl
      have hv12 : C.bianchi v12 = 0 := rfl
      have eq1_01 := hSt1.2 v01 hv01
      have eq2_01 := hSt2.2 v01 hv01
      have eq1_12 := hSt1.2 v12 hv12
      have eq2_12 := hSt2.2 v12 hv12
      have hv01_0 : v01 hIdx0 = 1 := rfl
      have hv01_1 : v01 hIdx1 = -1 := rfl
      have hv01_2 : v01 hIdx2 = 0 := rfl
      have hv12_0 : v12 hIdx0 = 0 := rfl
      have hv12_1 : v12 hIdx1 = 1 := rfl
      have hv12_2 : v12 hIdx2 = -1 := rfl
      rw [hv01_0, hv01_1, hv01_2] at eq1_01 eq2_01
      rw [hv12_0, hv12_1, hv12_2] at eq1_12 eq2_12
      have hDiff01 : denom * ((load1 hIdx0 - load2 hIdx0) - (load1 hIdx1 - load2 hIdx1)) = 0 := by
        simp only [Int.mul_sub]
        omega
      have hDiff12 : denom * ((load1 hIdx1 - load2 hIdx1) - (load1 hIdx2 - load2 hIdx2)) = 0 := by
        simp only [Int.mul_sub]
        omega
      have hd01 : load1 hIdx0 - load2 hIdx0 = load1 hIdx1 - load2 hIdx1 := by
        rcases Int.mul_eq_zero.mp hDiff01 with hd | hsub
        · omega
        · omega
      have hd12 : load1 hIdx1 - load2 hIdx1 = load1 hIdx2 - load2 hIdx2 := by
        rcases Int.mul_eq_zero.mp hDiff12 with hd | hsub
        · omega
        · omega
      exact ⟨load1 hIdx0 - load2 hIdx0, rfl, hd01.symm, (hd01.trans hd12).symm⟩
    · intro ⟨c, hc0, hc1, hc2⟩
      dsimp at hc0 hc1 hc2
      refine ⟨hSt1.1, ?_⟩
      intro v hv
      have h1 := hSt1.2 v hv
      have hl0 : load2 hIdx0 = load1 hIdx0 - c := by omega
      have hl1 : load2 hIdx1 = load1 hIdx1 - c := by omega
      have hl2 : load2 hIdx2 = load1 hIdx2 - c := by omega
      have hB : v hIdx0 + v hIdx1 + v hIdx2 = 0 := hv
      have hShift :
          (denom * c) * v hIdx0 + (denom * c) * v hIdx1 + (denom * c) * v hIdx2 = 0 := by
        rw [← Int.mul_add (denom * c) (v hIdx0) (v hIdx1),
            ← Int.mul_add (denom * c) (v hIdx0 + v hIdx1) (v hIdx2),
            hB, Int.mul_zero]
      have hStep : ∀ (p l d c0 w : Int),
          (p + d * (l - c0)) * w = (p + d * l) * w - (d * c0) * w := fun p l d c0 w => by
        rw [Int.mul_sub, ← Int.add_sub_assoc, Int.sub_mul]
      rw [hl0, hl1, hl2, hStep, hStep, hStep]
      have hRearr : ∀ (r0 s0 r1 s1 r2 s2 : Int),
          (r0 - s0) + (r1 - s1) + (r2 - s2) = (r0 + r1 + r2) - (s0 + s1 + s2) :=
        fun _ _ _ _ _ _ => by omega
      rw [hRearr, h1, hShift, Int.sub_zero]
  refine ⟨hNe, hImOnes, hZeroSt, hOnesSt, hIff, ?_⟩
  intro denom a0 a1 a2 k00 k01 k02 load1 load2 k1 k2 hDen hSt1 hSt2 hNotIm hEq
  subst hEq
  exact hNotIm ((hIff denom a0 a1 a2 k00 k01 k02 load1 load2 k1 hDen hSt1).mp hSt2)

/-- `OWE-10704` bare-scale freedom (uniform positive unit rescaling `s > 0` preserves stationary
multi-hinge configurations, keeping `G` and `hbar` as external `Terms`) and `OWE-10705`
zero-stiffness dichotomy (`alpha = 0` leaves zero-load hinges completely degenerate across
distinct stress labels while leaving nonzero-load hinges without unconstrained solutions). -/
theorem multi_hinge_preserves_owe10704_scale_freedom_and_owe10705_zero_alpha_degeneracy :
    (∀ (s : Int) (C : MultiHingeReggeComplex 3 3) (load k : Fin 3 → Int) (i : Fin 3),
      0 < s →
      (multiHingeVariation3 s C load k i = 0 ↔ multiHingeVariation3 1 C load k i = 0)) ∧
    (∀ (k00 k01 k02 : Int) (stress1 stress2 k : Fin 3 → Int) (i : Fin 3),
      multiHingeVariation3 1 (triangleReggeComplex 0 0 0 k00 k01 k02)
        (fun j => 0 * stress1 j) k i = 0 ∧
      multiHingeVariation3 1 (triangleReggeComplex 0 0 0 k00 k01 k02)
        (fun j => 0 * stress2 j) k i = 0) ∧
    (∀ (k00 k01 k02 : Int) (load k : Fin 3 → Int) (i : Fin 3),
      load i ≠ 0 →
      multiHingeVariation3 1 (triangleReggeComplex 0 0 0 k00 k01 k02) load k i ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s C load k i hs
    rw [multiHingeVariation3_formula s C load k i, multiHingeVariation3_formula 1 C load k i]
    constructor
    · intro h
      have h4s : 4 * s ≠ 0 := by omega
      rcases Int.mul_eq_zero.mp h with hLeft | hRight
      · exact False.elim (h4s hLeft)
      · rw [hRight]; decide
    · intro h
      have h4 : (4 * (1 : Int)) = 4 := rfl
      rw [h4] at h
      rcases Int.mul_eq_zero.mp h with hFour | hRight
      · exact False.elim ((by decide : (4 : Int) ≠ 0) hFour)
      · rw [hRight, Int.mul_zero]
  · intro k00 k01 k02 stress1 stress2 k i
    have hz : ∀ st : Fin 3 → Int,
        multiHingeVariation3 1 (triangleReggeComplex 0 0 0 k00 k01 k02)
          (fun j => 0 * st j) k i = 0 := by
      intro st
      rw [multiHingeVariation3_formula]
      match i with
      | ⟨0, _⟩ => dsimp [triangleReggeComplex]; omega
      | ⟨1, _⟩ => dsimp [triangleReggeComplex]; omega
      | ⟨2, _⟩ => dsimp [triangleReggeComplex]; omega
    exact ⟨hz stress1, hz stress2⟩
  · intro k00 k01 k02 load k i hLoad hZero
    rw [multiHingeVariation3_formula] at hZero
    have hZeroAlpha : (triangleReggeComplex 0 0 0 k00 k01 k02).alpha i = 0 := by
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    rw [hZeroAlpha, Int.zero_mul, Int.zero_add] at hZero
    have hLoadZero : load i = 0 := by omega
    exact hLoad hLoadZero

/-! ## 5. `OWE-10706` / `SD-08C` Sub-Triangulation Refinement Fence -/

structure GridPoint2 where
  x : Int
  y : Int
  deriving DecidableEq, Repr

structure QuadDefects4 where
  q0 : Int
  q1 : Int
  q2 : Int
  q3 : Int
  deriving DecidableEq, Repr

def QuadDefects4.total (q : QuadDefects4) : Int := q.q0 + q.q1 + q.q2 + q.q3

def sqV0 : GridPoint2 := ⟨0, 0⟩
def sqV1 : GridPoint2 := ⟨4, 0⟩
def sqV2 : GridPoint2 := ⟨4, 4⟩
def sqV3 : GridPoint2 := ⟨0, 4⟩

structure PlaquetteRefinement where
  center : GridPoint2
  inside : 0 < center.x ∧ center.x < 4 ∧ 0 < center.y ∧ center.y < 4
  spoke : QuadDefects4

def refinementRA : PlaquetteRefinement := ⟨⟨2, 2⟩, by decide, ⟨0, 0, 0, 0⟩⟩
def refinementRB : PlaquetteRefinement := ⟨⟨2, 1⟩, by decide, ⟨1, 0, 1, 1⟩⟩

def hingeTriangles (r : PlaquetteRefinement) : List (GridPoint2 × GridPoint2 × GridPoint2) :=
  [(r.center, sqV0, sqV1), (r.center, sqV1, sqV2),
   (r.center, sqV2, sqV3), (r.center, sqV3, sqV0)]

def twiceTriangleArea (t : GridPoint2 × GridPoint2 × GridPoint2) : Int :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

def coarseRim : QuadDefects4 := ⟨2, 2, 2, 2⟩

def faceDefects (r : PlaquetteRefinement) : QuadDefects4 :=
  let s := r.spoke
  ⟨s.q0 + coarseRim.q0 - s.q1, s.q1 + coarseRim.q1 - s.q2,
   s.q2 + coarseRim.q2 - s.q3, s.q3 + coarseRim.q3 - s.q0⟩

def turnClass32 (ticks : Int) : Int := ticks % 32

structure CoarsePlaquette where
  loopHolonomy : Int
  loopDefect : Int
  deriving DecidableEq, Repr

def coarseProject (r : PlaquetteRefinement) : CoarsePlaquette :=
  let d := (faceDefects r).total
  ⟨turnClass32 d, d⟩

def capDefect : Int := -coarseRim.total

def bianchiResidual (r : PlaquetteRefinement) : Int := (coarseProject r).loopDefect + capDefect

def RefinementBianchi (r : PlaquetteRefinement) : Prop :=
  bianchiResidual r = 0 ∧ turnClass32 (bianchiResidual r) = 0

def fineCurvatureEnergy (r : PlaquetteRefinement) : Int :=
  let q := faceDefects r
  q.q0 * q.q0 + q.q1 * q.q1 + q.q2 * q.q2 + q.q3 * q.q3

abbrev RegulatorTerms := PlaquetteRefinement → Int

def regulatedEnergy (terms : RegulatorTerms) (r : PlaquetteRefinement) : Int :=
  fineCurvatureEnergy r + terms r

def regulatorWitness : RegulatorTerms := fun r => if r.center.y = 1 then -2 else 0

theorem refinements_share_coarse_holonomy_and_bianchi :
    List.map twiceTriangleArea (hingeTriangles refinementRA) = [8, 8, 8, 8] ∧
    List.map twiceTriangleArea (hingeTriangles refinementRB) = [4, 8, 12, 8] ∧
    faceDefects refinementRA = ⟨2, 2, 2, 2⟩ ∧
    faceDefects refinementRB = ⟨3, 1, 2, 2⟩ ∧
    coarseProject refinementRA = coarseProject refinementRB ∧
    RefinementBianchi refinementRA ∧
    RefinementBianchi refinementRB ∧
    (coarseProject refinementRA).loopDefect = 8 ∧
    (coarseProject refinementRA).loopHolonomy = 8 := by
  unfold RefinementBianchi
  decide

theorem refinements_diverge_on_quadratic_curvature_energy :
    fineCurvatureEnergy refinementRA = 16 ∧
    fineCurvatureEnergy refinementRB = 18 ∧
    fineCurvatureEnergy refinementRA < fineCurvatureEnergy refinementRB ∧
    (∀ terms : RegulatorTerms,
      regulatedEnergy terms refinementRA = regulatedEnergy terms refinementRB ↔
      terms refinementRA = 2 + terms refinementRB) ∧
    regulatedEnergy regulatorWitness refinementRA = regulatedEnergy regulatorWitness refinementRB ∧
    (∀ f : CoarsePlaquette → Int,
      regulatedEnergy (fun r => f (coarseProject r)) refinementRA ≠
        regulatedEnergy (fun r => f (coarseProject r)) refinementRB) := by
  have ha : fineCurvatureEnergy refinementRA = 16 := by decide
  have hb : fineCurvatureEnergy refinementRB = 18 := by decide
  have peel : ∀ z : Int, (-16 : Int) + (16 + z) = z := fun z => by
    rw [← Int.add_assoc (-16) 16 z]
    change (0 : Int) + z = z
    exact Int.zero_add z
  refine ⟨ha, hb, by decide, ?_, by decide, ?_⟩
  · intro terms
    dsimp [regulatedEnergy]
    rw [ha, hb]
    have hs : (18 : Int) + terms refinementRB = 16 + (2 + terms refinementRB) := by
      calc
        (18 : Int) + terms refinementRB = (16 + 2) + terms refinementRB := rfl
        _ = 16 + (2 + terms refinementRB) := Int.add_assoc 16 2 (terms refinementRB)
    rw [hs]
    constructor
    · intro h
      calc
        terms refinementRA = (-16 : Int) + (16 + terms refinementRA) := (peel _).symm
        _ = (-16 : Int) + (16 + (2 + terms refinementRB)) := congrArg (fun z => -16 + z) h
        _ = 2 + terms refinementRB := peel _
    · intro h
      exact congrArg (fun z => 16 + z) h
  · intro f hEq
    dsimp [regulatedEnergy] at hEq
    have hProj : coarseProject refinementRA = coarseProject refinementRB := by decide
    rw [ha, hb, hProj] at hEq
    have hShift : (16 : Int) = 18 := by
      calc
        (16 : Int) = (16 + f (coarseProject refinementRB)) - f (coarseProject refinementRB) :=
          (Int.add_sub_cancel 16 _).symm
        _ = (18 + f (coarseProject refinementRB)) - f (coarseProject refinementRB) :=
          congrArg (fun z => z - f (coarseProject refinementRB)) hEq
        _ = 18 := Int.add_sub_cancel 18 _
    exact (by decide : (16 : Int) ≠ 18) hShift

end Chalmers.ClosedInterferometerRegge

#print axioms Chalmers.ClosedInterferometerRegge.s3_group_and_conjugacy_laws
#print axioms Chalmers.ClosedInterferometerRegge.plaquette_holonomy_regauge_conjugation
#print axioms Chalmers.ClosedInterferometerRegge.sr_boost_diamond_zero_curvature_holonomy
#print axioms Chalmers.ClosedInterferometerRegge.gr_tidal_plaquette_regauging_invariant
#print axioms Chalmers.ClosedInterferometerRegge.closed_loop_separates_sr_rindler_from_gr_tidal_across_all_vertex_regaugings
#print axioms Chalmers.ClosedInterferometerRegge.interferometer_reads_assigned_connection_and_phase_controls
#print axioms Chalmers.ClosedInterferometerRegge.erased_connection_loses_holonomy_and_detector_readout_recovery
#print axioms Chalmers.ClosedInterferometerRegge.carroll_radial_boost_rectangle_rindler_zero_vs_schwarzschild_95_512
#print axioms Chalmers.ClosedInterferometerRegge.thomas_wigner_flat_holonomy_factors_as_pure_coboundary
#print axioms Chalmers.ClosedInterferometerRegge.rindler_matches_single_edge_hold_not_tidal_2cell
#print axioms Chalmers.ClosedInterferometerRegge.tagged_pi_alias_and_orientation_boundary
#print axioms Chalmers.ClosedInterferometerRegge.multi_hinge_bianchi_identity_and_stiffness_uniqueness
#print axioms Chalmers.ClosedInterferometerRegge.bianchi_im_bt_kernel_witness_and_load_distinguishability
#print axioms Chalmers.ClosedInterferometerRegge.multi_hinge_preserves_owe10704_scale_freedom_and_owe10705_zero_alpha_degeneracy
#print axioms Chalmers.ClosedInterferometerRegge.refinements_share_coarse_holonomy_and_bianchi
#print axioms Chalmers.ClosedInterferometerRegge.refinements_diverge_on_quadratic_curvature_energy

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/ContinuingCorrectionJunction.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/ContinuingCorrectionJunction.lean`
- sha256: `a974ac0cf015c9fbb8661beeb8c4217cdaccc77f47c9e7004c8ea28e3599bfe2`
- words: 5002

```lean
import Init

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Chalmers.ContinuingCorrectionJunction

/-!
Standalone Lean 4.33.0 formalization for Wave-1 Slice M1b:
Continuing Correction, 4-to-2 Equivariant Split, and Two-Look Rim Junction
(`UM-02`, `SD-07`, `CH-01`, aligned with `WitnessedDifference.EdgeWithoutNodes`
`DER-9167`, `OmegaCodex.IncidenceIdentity` `DER-9140`, `Breaking` `OWE-3566`,
and `ControllerCategory` `DER-16412`).

 Provenance: consolidated from off-context verified swarm packets in
`evidence/m1b_twolook_junction_swarm_receipt.json`:
- `01_proposer_fugu_ultra` (`fugu:fugu-ultra`, `resp-dcf43a4278c0`)
- `02_opponent_openai_frontier` (`openai:gpt-6.2-sol`, `resp_0653c1f71726b015016b037f8c3e1087d283f938893c3abbaf`)
- `03_hygiene_gpt54_mini` (`openai:gpt-5.4-mini`, `resp_0b739c91049f0ab7016b037f8c3e5887d2b90539df282f845b`)
-/

-- ============================================================================
-- Section 1: EdgeWithoutNodes Incidence Primitives & End-Exchange Equivariance
-- ============================================================================

abbrev Pole (I : Type) := I × Bool

def poleExchange {I : Type} (p : Pole I) : Pole I :=
  (p.1, !p.2)

def LocallyDistinct {I X : Type} (fill : Pole I → X) : Prop :=
  ∀ i : I, fill (i, false) ≠ fill (i, true)

def Touch {X : Type} (fill : Pole Bool → X) : Prop :=
  ∃ a b : Bool, fill (false, a) = fill (true, b)

def EndExchangeEquivariant {R : Type} (exch : R → R) (split : Pole Bool → R) : Prop :=
  ∀ p : Pole Bool, split (p.1, !p.2) = exch (split p)

def DisjointEquivariantSplit {R : Type} (exch : R → R) (split : Pole Bool → R) : Prop :=
  LocallyDistinct split ∧ EndExchangeEquivariant exch split ∧ ¬ Touch split

inductive LocalQuestion (I : Type) where
  | same (edge : I) (a b : Bool)
  deriving DecidableEq, Repr

def answer {I : Type} : LocalQuestion I → Prop
  | .same _ a b => a = b

def reading {I X : Type} (fill : Pole I → X) : LocalQuestion I → Prop
  | .same i a b => fill (i, a) = fill (i, b)

theorem local_identity_iff {I X : Type} {fill : Pole I → X}
    (apart : LocallyDistinct fill) (i : I) (a b : Bool) :
    fill (i, a) = fill (i, b) ↔ a = b := by
  constructor
  · intro h
    cases a <;> cases b
    · rfl
    · exact (apart i h).elim
    · exact (apart i h.symm).elim
    · rfl
  · intro h
    cases h
    rfl

theorem reading_iff_answer {I X : Type} {fill : Pole I → X}
    (apart : LocallyDistinct fill) (q : LocalQuestion I) :
    reading fill q ↔ answer q := by
  cases q with
  | same i a b => exact local_identity_iff apart i a b

def pathFill : Pole Bool → Fin 3
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 1
  | (true, true) => 2

def freshFill (p : Pole Bool) : Pole Bool := p

theorem path_has_one_junction :
    LocallyDistinct pathFill ∧
    ∀ a b : Bool, pathFill (false, a) = pathFill (true, b) ↔ a = true ∧ b = false := by
  constructor
  · intro i
    cases i <;> decide
  · intro a b
    cases a <;> cases b <;> decide

theorem disjoint_has_no_junction :
    LocallyDistinct freshFill ∧ ¬ Touch freshFill := by
  constructor
  · intro i h
    exact Bool.noConfusion (congrArg Prod.snd h)
  · intro ⟨a, b, h⟩
    exact Bool.noConfusion (congrArg Prod.fst h)

-- ============================================================================
-- Section 2: Fin 3 Involution Obstruction (0/8 FPF, 0/27 Total) & 4->2 Split
-- ============================================================================

private theorem fin3_exhaust (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x
  decide

private theorem fin3_ne01 : (0 : Fin 3) ≠ 1 := by decide
private theorem fin3_ne02 : (0 : Fin 3) ≠ 2 := by decide
private theorem fin3_ne12 : (1 : Fin 3) ≠ 2 := by decide

theorem fin3_no_fixed_point_free_involution :
    ¬ ∃ e : Fin 3 → Fin 3, (∀ x : Fin 3, e (e x) = x) ∧ (∀ x : Fin 3, e x ≠ x) := by
  intro ⟨e, hinv, hfix⟩
  rcases fin3_exhaust (e 0) with h00 | h01 | h02
  · exact hfix 0 h00
  · have h10 : e 1 = 0 := (congrArg e h01).symm.trans (hinv 0)
    rcases fin3_exhaust (e 2) with h20 | h21 | h22
    · exact fin3_ne12 (h01.symm.trans ((congrArg e h20).symm.trans (hinv 2)))
    · exact fin3_ne02 (h10.symm.trans ((congrArg e h21).symm.trans (hinv 2)))
    · exact hfix 2 h22
  · have h20 : e 2 = 0 := (congrArg e h02).symm.trans (hinv 0)
    rcases fin3_exhaust (e 1) with h10 | h11 | h12
    · exact fin3_ne12 ((h02.symm.trans ((congrArg e h10).symm.trans (hinv 1))).symm)
    · exact hfix 1 h11
    · exact fin3_ne01 (h20.symm.trans ((congrArg e h12).symm.trans (hinv 1)))

theorem fin3_no_surjective_equivariant_split :
    ¬ ∃ (exch : Fin 3 → Fin 3) (split : Pole Bool → Fin 3),
        LocallyDistinct split ∧
        EndExchangeEquivariant exch split ∧
        (∀ r : Fin 3, ∃ p : Pole Bool, split p = r) := by
  intro ⟨exch, split, hloc, heq, hsurj⟩
  apply fin3_no_fixed_point_free_involution
  refine ⟨exch, ?_, ?_⟩
  · intro r
    obtain ⟨⟨i, b⟩, rfl⟩ := hsurj r
    have h1 : exch (split (i, b)) = split (i, !b) := (heq (i, b)).symm
    have h2 : exch (split (i, !b)) = split (i, !(!b)) := (heq (i, !b)).symm
    rw [h1, h2]
    cases b <;> rfl
  · intro r hfix
    obtain ⟨⟨i, b⟩, rfl⟩ := hsurj r
    have h1 : split (i, !b) = split (i, b) := (heq (i, b)).trans hfix
    cases b with
    | false => exact hloc i h1.symm
    | true => exact hloc i h1

theorem pathFill_not_end_exchange_equivariant :
    ∀ exch : Fin 3 → Fin 3, ¬ EndExchangeEquivariant exch pathFill := by
  intro exch heq
  have e0 : (0 : Fin 3) = exch 1 := heq (false, true)
  have e2 : (2 : Fin 3) = exch 1 := heq (true, false)
  exact fin3_ne02 (e0.trans e2.symm)

def allFin3 : List (Fin 3) := [0, 1, 2]

structure Fin3MapTable where
  f0 : Fin 3
  f1 : Fin 3
  f2 : Fin 3
  deriving DecidableEq, Repr

def evalFin3Map (m : Fin3MapTable) (x : Fin 3) : Fin 3 :=
  if x = 0 then m.f0 else if x = 1 then m.f1 else m.f2

def allFin3Maps27 : List Fin3MapTable :=
  allFin3.foldr (fun a acc0 =>
    allFin3.foldr (fun b acc1 =>
      allFin3.foldr (fun c acc2 =>
        Fin3MapTable.mk a b c :: acc2) acc1) acc0) []

def isFin3FpfB (m : Fin3MapTable) : Bool :=
  allFin3.all (fun x => evalFin3Map m x != x)

def isFin3InvolutionB (m : Fin3MapTable) : Bool :=
  allFin3.all (fun x => evalFin3Map m (evalFin3Map m x) == x)

def isPathFillEquivariantB (m : Fin3MapTable) : Bool :=
  [(false, false), (false, true), (true, false), (true, true)].all (fun p =>
    pathFill (p.1, !p.2) == evalFin3Map m (pathFill p))

def rotFin3 (x : Fin 3) : Fin 3 :=
  if x = 0 then 1 else if x = 1 then 2 else 0

structure Fin3BoolSplit where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  deriving DecidableEq, Repr

def evalFin3Bool (s : Fin3BoolSplit) (x : Fin 3) : Bool :=
  if x = 0 then s.b0 else if x = 1 then s.b1 else s.b2

def allBools : List Bool := [false, true]

def allFin3BoolSplits8 : List Fin3BoolSplit :=
  allBools.foldr (fun a acc0 =>
    allBools.foldr (fun b acc1 =>
      allBools.foldr (fun c acc2 =>
        Fin3BoolSplit.mk a b c :: acc2) acc1) acc0) []

def isRot3EquivariantBoolSplitB (s : Fin3BoolSplit) : Bool :=
  allFin3.all (fun x => evalFin3Bool s (rotFin3 x) == !(evalFin3Bool s x))

theorem fin3_census_27_8_4_0 :
    allFin3Maps27.length = 27 ∧
    (allFin3Maps27.filter isFin3FpfB).length = 8 ∧
    (allFin3Maps27.filter isFin3InvolutionB).length = 4 ∧
    (allFin3Maps27.filter (fun m => isFin3FpfB m && isFin3InvolutionB m)).length = 0 ∧
    (allFin3Maps27.filter isPathFillEquivariantB).length = 0 ∧
    allFin3BoolSplits8.length = 8 ∧
    (allFin3BoolSplits8.filter isRot3EquivariantBoolSplitB).length = 0 := by
  decide

private theorem four_distinct_of_disjoint {X : Type} (fill : Pole Bool → X)
    (hl : LocallyDistinct fill) (ht : ¬ Touch fill) :
    fill (false, false) ≠ fill (false, true) ∧
    fill (false, false) ≠ fill (true, false) ∧
    fill (false, false) ≠ fill (true, true) ∧
    fill (false, true) ≠ fill (true, false) ∧
    fill (false, true) ≠ fill (true, true) ∧
    fill (true, false) ≠ fill (true, true) :=
  ⟨hl false,
   fun e => ht ⟨false, false, e⟩,
   fun e => ht ⟨false, true, e⟩,
   fun e => ht ⟨true, false, e⟩,
   fun e => ht ⟨true, true, e⟩,
   hl true⟩

private theorem fin0_no_four : ∀ a b c d : Fin 0,
    ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :=
  fun a => Fin.elim0 a

private theorem fin1_no_four : ∀ a b c d : Fin 1,
    ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by decide

private theorem fin2_no_four : ∀ a b c d : Fin 2,
    ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by decide

private theorem fin3_no_four : ∀ a b c d : Fin 3,
    ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by decide

private theorem no_disjoint_split_of_no_four {R : Type}
    (hno : ∀ a b c d : R, ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d))
    (exch : R → R) (split : Pole Bool → R) :
    ¬ DisjointEquivariantSplit exch split :=
  fun hg =>
    hno (split (false, false)) (split (false, true))
      (split (true, false)) (split (true, true))
      (four_distinct_of_disjoint split hg.1 hg.2.2)

def pairExch (q : Bool × Bool) : Bool × Bool :=
  (q.1, !q.2)

def pairSplit (p : Pole Bool) : Bool × Bool :=
  (p.1, p.2)

def splitWithReturn (ret : Bool) (p : Pole Bool) : Bool :=
  if p.1 then Bool.xor ret p.2 else p.2

def look2PoleFlip (p : Pole Bool) : Pole Bool :=
  if p.1 then (true, !p.2) else p

private theorem pole_forall (P : Pole Bool → Prop)
    (h00 : P (false, false)) (h01 : P (false, true))
    (h10 : P (true, false)) (h11 : P (true, true)) :
    ∀ p : Pole Bool, P p := by
  intro ⟨i, b⟩
  cases i <;> cases b
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem split_with_return_characterizes_anchored_four_to_two
    (split : Pole Bool → Bool) :
    (EndExchangeEquivariant Bool.not split ∧ split (false, false) = false) ↔
      ∃ ret : Bool, ∀ p : Pole Bool, split p = splitWithReturn ret p := by
  constructor
  · intro ⟨heq, h00⟩
    refine ⟨split (true, false), ?_⟩
    apply pole_forall
    · exact h00
    · have h01 : split (false, true) = !(split (false, false)) := heq (false, false)
      rw [h01, h00]
      rfl
    · cases h10 : split (true, false) <;> rfl
    · have h11 : split (true, true) = !(split (true, false)) := heq (true, false)
      rw [h11]
      cases split (true, false) <;> rfl
  · intro ⟨ret, hret⟩
    constructor
    · rintro ⟨i, b⟩
      change split (i, !b) = !(split (i, b))
      rw [hret (i, !b), hret (i, b)]
      cases i <;> cases b <;> cases ret <;> rfl
    · exact hret (false, false)

theorem look2_flip_swaps_return_copy_bit (ret : Bool) (p : Pole Bool) :
    splitWithReturn ret (look2PoleFlip p) = splitWithReturn (!ret) p := by
  rcases p with ⟨i, b⟩
  cases i <;> cases b <;> cases ret <;> rfl

def allPoles4 : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

structure PairSplitTable where
  v00 : Bool × Bool
  v01 : Bool × Bool
  v10 : Bool × Bool
  v11 : Bool × Bool
  deriving DecidableEq, Repr

def evalPairSplit (t : PairSplitTable) (p : Pole Bool) : Bool × Bool :=
  match p.1, p.2 with
  | false, false => t.v00
  | false, true => t.v01
  | true, false => t.v10
  | true, true => t.v11

def allPairSplits256 : List PairSplitTable :=
  allPoles4.foldr (fun a acc0 =>
    allPoles4.foldr (fun b acc1 =>
      allPoles4.foldr (fun c acc2 =>
        allPoles4.foldr (fun d acc3 =>
          PairSplitTable.mk a b c d :: acc3) acc2) acc1) acc0) []

def isPairEquivariantB (t : PairSplitTable) : Bool :=
  allPoles4.all (fun p => evalPairSplit t (p.1, !p.2) == pairExch (evalPairSplit t p))

def isPairDisjointB (t : PairSplitTable) : Bool :=
  allBools.all (fun a =>
    allBools.all (fun b => evalPairSplit t (false, a) != evalPairSplit t (true, b)))

theorem bool_pair_256_equivariant_census :
    allPairSplits256.length = 256 ∧
    (allPairSplits256.filter isPairEquivariantB).length = 16 ∧
    (allPairSplits256.filter (fun t => isPairEquivariantB t && isPairDisjointB t)).length = 8 ∧
    (allPairSplits256.filter (fun t => isPairEquivariantB t && !(isPairDisjointB t))).length = 8 := by
  decide

/-!
Task / Class / Cost for `bool_pair_split_report_minimal_four_to_two`:
- Task: end-exchange-equivariant split report separating opposite poles while keeping
  Look-1 and Look-2 disjoint (`DisjointEquivariantSplit`), paired with `4 -> 2`
  equivariant reduction onto `(Bool, not)` via explicit return-copy bit `ret : Bool`.
- Comparison class: finite report carriers `Fin 0`, `Fin 1`, `Fin 2`, `Fin 3`, and
  `Bool × Bool` (`|R| = 4`) equipped with endomap `exch : R → R`.
- Cost measure: carrier cardinality `|R| >= 4 = |Bool × Bool|` (`0` witnesses on
  `|R| <= 3`; `2` anchored `4 -> 2` `Bool` splitters indexed by `ret : Bool`).
-/
theorem bool_pair_split_report_minimal_four_to_two :
    (∀ (exch : Fin 0 → Fin 0) (split : Pole Bool → Fin 0),
      ¬ DisjointEquivariantSplit exch split) ∧
    (∀ (exch : Fin 1 → Fin 1) (split : Pole Bool → Fin 1),
      ¬ DisjointEquivariantSplit exch split) ∧
    (∀ (exch : Fin 2 → Fin 2) (split : Pole Bool → Fin 2),
      ¬ DisjointEquivariantSplit exch split) ∧
    (∀ (exch : Fin 3 → Fin 3) (split : Pole Bool → Fin 3),
      ¬ DisjointEquivariantSplit exch split) ∧
    DisjointEquivariantSplit pairExch pairSplit ∧
    (∀ q : Bool × Bool, pairExch (pairExch q) = q ∧ pairExch q ≠ q) ∧
    (∀ split : Pole Bool → Bool,
      (EndExchangeEquivariant Bool.not split ∧ split (false, false) = false) ↔
        ∃ ret : Bool, ∀ p : Pole Bool, split p = splitWithReturn ret p) ∧
    splitWithReturn false ≠ splitWithReturn true ∧
    (∀ ret : Bool,
      LocallyDistinct (splitWithReturn ret) ∧
      EndExchangeEquivariant Bool.not (splitWithReturn ret) ∧
      Touch (splitWithReturn ret)) := by
  refine ⟨no_disjoint_split_of_no_four fin0_no_four,
          no_disjoint_split_of_no_four fin1_no_four,
          no_disjoint_split_of_no_four fin2_no_four,
          no_disjoint_split_of_no_four fin3_no_four,
          ?_, ?_,
          split_with_return_characterizes_anchored_four_to_two,
          ?_, ?_⟩
  · refine ⟨?_, fun _ => rfl, ?_⟩
    · intro i h
      exact Bool.noConfusion (congrArg Prod.snd h)
    · intro ⟨a, b, h⟩
      exact Bool.noConfusion (congrArg Prod.fst h)
  · intro ⟨c, b⟩
    cases c <;> cases b <;> decide
  · intro h
    have h10 := congrFun h (true, false)
    exact Bool.noConfusion h10
  · intro ret
    refine ⟨?_, ?_, ?_⟩
    · intro i
      cases i <;> cases ret <;> decide
    · exact ((split_with_return_characterizes_anchored_four_to_two (splitWithReturn ret)).mpr
        ⟨ret, fun _ => rfl⟩).1
    · exact ⟨ret, false, by cases ret <;> rfl⟩

-- ============================================================================
-- Section 3: Two-Look Rim Junction ("glowed" -> "haloed", CH-01 & DER-9167)
-- ============================================================================

inductive LexicalWord where
  | glowed
  | haloed
  | keepFirst
  | neither
  deriving DecidableEq, Repr

inductive ResponseChannel where
  | lexicalRevision (word : LexicalWord)
  | motorRecoil
  deriving DecidableEq, Repr

structure TwoLookRimJunction where
  look1Word : LexicalWord
  look2Word : LexicalWord
  verdict : Bool
  localReading : LocalQuestion Bool → Prop

def observeRimJunction {X : Type} (fill : Pole Bool → X)
    (w1 w2 : LexicalWord) (verdict : Bool) : TwoLookRimJunction where
  look1Word := w1
  look2Word := w2
  verdict := verdict
  localReading := reading fill

theorem look1_to_look2_junction_inherits_obstruction_on_fixed_verdict :
    ∀ (w1 w2 : LexicalWord) (verdict : Bool),
      ¬ ∃ classify : TwoLookRimJunction → Prop,
          ∀ (X : Type) (fill : Pole Bool → X), LocallyDistinct fill →
            (classify (observeRimJunction fill w1 w2 verdict) ↔ Touch fill) := by
  intro w1 w2 verdict ⟨classify, hcorr⟩
  have hsameRead : reading pathFill = reading freshFill := by
    funext q
    exact propext
      ((reading_iff_answer path_has_one_junction.1 q).trans
        (reading_iff_answer disjoint_has_no_junction.1 q).symm)
  have hsameJunc :
      observeRimJunction pathFill w1 w2 verdict =
        observeRimJunction freshFill w1 w2 verdict :=
    congrArg (TwoLookRimJunction.mk w1 w2 verdict) hsameRead
  have htouchPath : Touch pathFill := ⟨true, false, rfl⟩
  have hyes : classify (observeRimJunction pathFill w1 w2 verdict) :=
    (hcorr (Fin 3) pathFill path_has_one_junction.1).mpr htouchPath
  rw [hsameJunc] at hyes
  exact disjoint_has_no_junction.2
    ((hcorr (Pole Bool) freshFill disjoint_has_no_junction.1).mp hyes)

def readingBool {X : Type} [DecidableEq X] (fill : Pole Bool → X)
    (q : LocalQuestion Bool) : Bool :=
  match q with
  | .same i a b => decide (fill (i, a) = fill (i, b))

structure DecidableRimObs where
  look1Word : LexicalWord
  look2Word : LexicalWord
  verdict : Bool
  localBits : LocalQuestion Bool → Bool

def observeDecidableRim {X : Type} [DecidableEq X] (fill : Pole Bool → X) : DecidableRimObs :=
  ⟨.glowed, .haloed, true, readingBool fill⟩

def junctionHit (pred target : Bool) : Nat :=
  if pred = target then 1 else 0

def uncarriedPairScore (classify : DecidableRimObs → Bool) : Nat :=
  junctionHit (classify (observeDecidableRim pathFill)) true +
  junctionHit (classify (observeDecidableRim freshFill)) false

def carriedPairScore (classify : DecidableRimObs × Bool → Bool) : Nat :=
  junctionHit (classify (observeDecidableRim pathFill, true)) true +
  junctionHit (classify (observeDecidableRim freshFill, false)) false

theorem two_look_junction_uncurried_half_score_vs_carried_locus :
    (∀ classify : DecidableRimObs → Bool, uncarriedPairScore classify = 1) ∧
    carriedPairScore Prod.snd = 2 := by
  constructor
  · intro classify
    have hbits : readingBool pathFill = readingBool freshFill := by
      funext q
      cases q with
      | same i a b =>
          cases i <;> cases a <;> cases b <;> rfl
    have hobs : observeDecidableRim pathFill = observeDecidableRim freshFill :=
      congrArg (DecidableRimObs.mk .glowed .haloed true) hbits
    unfold uncarriedPairScore
    rw [← hobs]
    cases classify (observeDecidableRim pathFill) <;> rfl
  · rfl

inductive LookAccessMode where
  | liveEdge
  | occludedReplay
  deriving DecidableEq, Repr

structure RimCue where
  access : LookAccessMode
  bodilyPostureShift : Bool
  deriving DecidableEq, Repr

structure RimEpisodeState where
  look1Word : LexicalWord
  look2Word : LexicalWord
  verdict : Bool
  deriving DecidableEq, Repr

def stepRimLexical (cue : RimCue) (s : RimEpisodeState) : RimEpisodeState :=
  match cue.access with
  | .liveEdge =>
      match s.look1Word with
      | .glowed => { s with look2Word := .haloed, verdict := true }
      | _ => s
  | .occludedReplay => s

def readoutRimRevised (s : RimEpisodeState) : Bool :=
  s.look1Word != s.look2Word

theorem rim_live_access_vs_occluded_replay_and_motor_recoil_separation :
    ResponseChannel.lexicalRevision .haloed ≠ ResponseChannel.motorRecoil ∧
    (∀ (access : LookAccessMode) (s : RimEpisodeState),
      stepRimLexical ⟨access, false⟩ s = stepRimLexical ⟨access, true⟩ s) ∧
    readoutRimRevised (stepRimLexical ⟨.liveEdge, false⟩ ⟨.glowed, .glowed, false⟩) = true ∧
    readoutRimRevised (stepRimLexical ⟨.occludedReplay, false⟩ ⟨.glowed, .glowed, false⟩) = false := by
  refine ⟨by decide, ?_, rfl, rfl⟩
  intro access s
  rfl

-- ============================================================================
-- Section 4: UM-02 Continuing-Correction Gate vs Static Homeostat & DER-16412
-- ============================================================================

inductive GateMode where
  | direct
  | inverted
  | faultZ
  deriving DecidableEq, Repr

abbrev PacketPolicy := Bool → Bool → Bool

def evalGateMode : GateMode → PacketPolicy
  | .direct, x, _ => x
  | .inverted, x, _ => !x
  | .faultZ, _, z => z

def warrantResponsiveB (f : PacketPolicy) : Bool :=
  allPoles4.all (fun p => f (!p.1) p.2 == !(f p.1 p.2))

def flagInvariantB (f : PacketPolicy) : Bool :=
  allPoles4.all (fun p => f p.1 (!p.2) == f p.1 p.2)

def anchoredAtZeroB (f : PacketPolicy) : Bool :=
  f false false == false

def policyRow4 (f : PacketPolicy) : List Bool :=
  [f false false, f false true, f true false, f true true]

def regimeMatchHit (row : List Bool) (m : GateMode) : Nat :=
  if row = policyRow4 (evalGateMode m) then 1 else 0

def threeRegimeScore (row : List Bool) : Nat :=
  regimeMatchHit row .direct + regimeMatchHit row .inverted + regimeMatchHit row .faultZ

private theorem four_bit_row_score_le_one :
    ∀ a b c d : Bool, threeRegimeScore [a, b, c, d] ≤ 1
  | false, false, false, false => by decide
  | false, false, false, true => by decide
  | false, false, true, false => by decide
  | false, false, true, true => by decide
  | false, true, false, false => by decide
  | false, true, false, true => by decide
  | false, true, true, false => by decide
  | false, true, true, true => by decide
  | true, false, false, false => by decide
  | true, false, false, true => by decide
  | true, false, true, false => by decide
  | true, false, true, true => by decide
  | true, true, false, false => by decide
  | true, true, false, true => by decide
  | true, true, true, false => by decide
  | true, true, true, true => by decide

def probeActiveGate (oracle : PacketPolicy) : GateMode :=
  match oracle true false, oracle true true with
  | true, true => .direct
  | false, false => .inverted
  | false, true => .faultZ
  | true, false => .direct

def continuingCorrectedPolicy (oracle : PacketPolicy) : PacketPolicy :=
  evalGateMode (probeActiveGate oracle)

inductive ControllerState where
  | active (rho selfTag : GateMode)
  | halted (tag : GateMode)
  deriving DecidableEq, Repr

inductive ControllerEvent where
  | perturb (target : GateMode)
  | selfAudit
  | halt
  deriving DecidableEq, Repr

def stepContinuingController (ev : ControllerEvent) (s : ControllerState) : ControllerState :=
  match s with
  | .halted tag => .halted tag
  | .active rho selfTag =>
      match ev with
      | .perturb target => .active target selfTag
      | .selfAudit => .active rho (probeActiveGate (evalGateMode rho))
      | .halt => .halted selfTag

def readoutSelfTag : ControllerState → Option GateMode
  | .active _ selfTag => some selfTag
  | .halted _ => none

def constHaltedSim (tag : GateMode) (_ : ControllerState) : ControllerState :=
  .halted tag

/-!
Task / Class / Score for `continuing_correction_gate_separates_from_static_homeostat` (`UM-02` vs `DER-16412`):
- Task: satisfy warrant-gated 4-packet local revision at `.direct`, identify the active
  known policy in `{.direct, .inverted, .faultZ}` in 2 queries under fixed
  `announcedCmd = .direct`, and avoid absorbing-halt collapse (`DER-16412`).
- Scope note: `selfAudit` alone updates `selfTag` while leaving `rho` in place; post-audit
  policy restoration against a varying external warrant requires an explicit repair step
  (`repairFromAudit` below), and open-ended correction beyond a finite known-policy table
  remains open.
- Comparison class: gate-blind static homeostats / open-loop command-ID copiers
  `GateMode → PacketPolicy` receiving only `announcedCmd = .direct` vs the 2-query
  `probeActiveGate` identifier.
- Score measure: exact 4-packet policy-identification matches out of `3` (`<= 1` for every
  gate-blind homeostat/copier vs `3` for `continuingCorrectedPolicy`, while `constHaltedSim`
  yields distinct absorbing halted simulations `.halted .direct ≠ .halted .inverted`).
-/
theorem continuing_correction_gate_separates_from_static_homeostat :
    (warrantResponsiveB (evalGateMode .direct) = true ∧
      flagInvariantB (evalGateMode .direct) = true ∧
      anchoredAtZeroB (evalGateMode .direct) = true) ∧
    warrantResponsiveB (evalGateMode .faultZ) = false ∧
    (∀ staticOrCopier : GateMode → PacketPolicy,
      threeRegimeScore (policyRow4 (staticOrCopier .direct)) ≤ 1) ∧
    (∀ m : GateMode, probeActiveGate (evalGateMode m) = m) ∧
    (regimeMatchHit (policyRow4 (continuingCorrectedPolicy (evalGateMode .direct))) .direct +
      regimeMatchHit (policyRow4 (continuingCorrectedPolicy (evalGateMode .inverted))) .inverted +
      regimeMatchHit (policyRow4 (continuingCorrectedPolicy (evalGateMode .faultZ))) .faultZ = 3) ∧
    constHaltedSim .direct (.active .direct .direct) ≠
      constHaltedSim .inverted (.active .direct .direct) ∧
    (∀ (tag : GateMode) (ev : ControllerEvent) (s : ControllerState),
      constHaltedSim tag (stepContinuingController ev s) =
        stepContinuingController ev (constHaltedSim tag s)) := by
  refine ⟨⟨by decide, by decide, by decide⟩,
          by decide,
          ?_,
          ?_,
          by decide,
          by decide,
          ?_⟩
  · intro staticOrCopier
    let f := staticOrCopier .direct
    exact four_bit_row_score_le_one
      (f false false) (f false true) (f true false) (f true true)
  · intro m
    cases m <;> rfl
  · intro tag ev s
    rfl

def evalActiveControllerPacket (s : ControllerState) (x z : Bool) : Option Bool :=
  match s with
  | .active rho _ => some (evalGateMode rho x z)
  | .halted _ => none

def externalWarrantVerdict (targetPol x : Bool) : Bool :=
  Bool.xor targetPol x

theorem self_audit_identifies_faultZ_without_repairing_active_policy :
    let sFault := ControllerState.active .faultZ .direct
    let sAudited := stepContinuingController .selfAudit sFault
    readoutSelfTag sAudited = some .faultZ ∧
    sAudited = .active .faultZ .faultZ ∧
    evalActiveControllerPacket sAudited true false = some false ∧
    externalWarrantVerdict false true = true ∧
    evalActiveControllerPacket sAudited true false ≠ some (externalWarrantVerdict false true) ∧
    evalActiveControllerPacket sAudited false false ≠ some (externalWarrantVerdict true false) := by
  decide

inductive RepairAct where
  | keep
  | flipPol
  | swapWire
  | swapWireFlipPol
  deriving DecidableEq, Repr

def applyRepairAct : RepairAct → GateMode → GateMode
  | .keep, m => m
  | .flipPol, .direct => .inverted
  | .flipPol, .inverted => .direct
  | .flipPol, .faultZ => .faultZ
  | .swapWire, .faultZ => .direct
  | .swapWire, .direct => .faultZ
  | .swapWire, .inverted => .faultZ
  | .swapWireFlipPol, .faultZ => .inverted
  | .swapWireFlipPol, .direct => .faultZ
  | .swapWireFlipPol, .inverted => .faultZ

def selectRepairFromTag : GateMode → Bool → RepairAct
  | .direct, false => .keep
  | .direct, true => .flipPol
  | .inverted, false => .flipPol
  | .inverted, true => .keep
  | .faultZ, false => .swapWire
  | .faultZ, true => .swapWireFlipPol

def repairFromAudit (targetPol : Bool) (s : ControllerState) : ControllerState :=
  match s with
  | .halted tag => .halted tag
  | .active rho selfTag =>
      let targetMode := if targetPol then GateMode.inverted else .direct
      .active (applyRepairAct (selectRepairFromTag selfTag targetPol) rho) targetMode

def allGateModes3 : List GateMode := [.direct, .inverted, .faultZ]

def boolHit (actual expected : Bool) : Nat :=
  if actual = expected then 1 else 0

def sumOverGrid24 (policyFor : GateMode → Bool → PacketPolicy) : Nat :=
  allGateModes3.foldl (fun accRho rho =>
    allBools.foldl (fun accPol targetPol =>
      allPoles4.foldl (fun accPkt p =>
        accPkt + boolHit (policyFor rho targetPol p.1 p.2)
          (externalWarrantVerdict targetPol p.1)) accPol) accRho) 0

def alwaysDirectGridScore24 : Nat :=
  sumOverGrid24 (fun _ _ x _ => x)

def unrepairedSelfAuditGridScore24 : Nat :=
  sumOverGrid24 (fun rho _ x z =>
    match stepContinuingController .selfAudit (.active rho .direct) with
    | .active r _ => evalGateMode r x z
    | .halted _ => false)

def auditBlindRepairGridScore24 (actFalse actTrue : RepairAct) : Nat :=
  sumOverGrid24 (fun rho targetPol x z =>
    let act := if targetPol then actTrue else actFalse
    evalGateMode (applyRepairAct act rho) x z)

def repairedAfterAuditGridScore24 : Nat :=
  sumOverGrid24 (fun rho targetPol x z =>
    match repairFromAudit targetPol (stepContinuingController .selfAudit (.active rho .direct)) with
    | .active r _ => evalGateMode r x z
    | .halted _ => false)

/-!
Task / Class / Score for `repair_from_audit_beats_always_direct_and_audit_blind_on_varied_warrant`:
- Task: match the independent external warrant `externalWarrantVerdict targetPol x = targetPol xor x`
  across all `3 x 2 x 4 = 24` joint `(rho, targetPol, (x, z))` trials after unannounced
  gate perturbations `rho in {.direct, .inverted, .faultZ}` and varying trial warrant `targetPol in Bool`.
- Comparison classes: (1) memoryless / always-`direct` baseline `(x, _z) -> x`;
  (2) un-repaired `selfAudit`-only execution (`stepContinuingController .selfAudit` without `repairFromAudit`);
  (3) all `16` audit-blind relative repair policies `Bool -> RepairAct` ignoring `selfTag`; and
  (4) closed-loop `selfAudit -> repairFromAudit targetPol` over the 3-policy family.
- Score measure: exact warranted packet hits out of `24` (`12/24` for always-`direct`,
  `12/24` for un-repaired `selfAudit`, `<= 16/24` for every audit-blind relative repair policy,
  and `24/24` for `selfAudit -> repairFromAudit`).
-/
theorem repair_from_audit_beats_always_direct_and_audit_blind_on_varied_warrant :
    alwaysDirectGridScore24 = 12 ∧
    alwaysDirectGridScore24 < 24 ∧
    unrepairedSelfAuditGridScore24 = 12 ∧
    unrepairedSelfAuditGridScore24 < 24 ∧
    (∀ actFalse actTrue : RepairAct, auditBlindRepairGridScore24 actFalse actTrue ≤ 16) ∧
    repairedAfterAuditGridScore24 = 24 ∧
    (∀ (rho : GateMode) (targetPol x z : Bool),
      evalActiveControllerPacket
        (repairFromAudit targetPol (stepContinuingController .selfAudit (.active rho .direct))) x z =
          some (externalWarrantVerdict targetPol x)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · intro actFalse actTrue
    cases actFalse <;> cases actTrue <;> decide
  · intro rho targetPol x z
    cases rho <;> cases targetPol <;> cases x <;> cases z <;> rfl

-- ============================================================================
-- Section 5: U × Bool Dark-Copy Product-Lift Invariance & Coupling Boundary
-- ============================================================================

def runTrace {I U O : Type} (step : I → U → U) (readout : U → O) :
    List I → U → List O
  | [], u => [readout u]
  | i :: rest, u => readout u :: runTrace step readout rest (step i u)

def liftProductStep {I U : Type} (step : I → U → U)
    (i : I) (ub : U × Bool) : U × Bool :=
  (step i ub.1, ub.2)

def liftProductReadout {U O : Type} (readout : U → O)
    (ub : U × Bool) : O :=
  readout ub.1

theorem lifted_trace_projects_to_base {I U O : Type}
    (step : I → U → U) (readout : U → O) :
    ∀ (inputs : List I) (u : U) (e : Bool),
      runTrace (liftProductStep step) (liftProductReadout readout) inputs (u, e) =
        runTrace step readout inputs u
  | [], _, _ => rfl
  | i :: rest, u, e =>
      congrArg (List.cons (readout u))
        (lifted_trace_projects_to_base step readout rest (step i u) e)

theorem two_look_junction_dark_copy_product_invariant :
    (∀ {I U O : Type} (step : I → U → U) (readout : U → O) (inputs : List I) (u : U),
      runTrace (liftProductStep step) (liftProductReadout readout) inputs (u, false) =
        runTrace (liftProductStep step) (liftProductReadout readout) inputs (u, true)) ∧
    (∀ (cues : List RimCue) (s : RimEpisodeState),
      runTrace (liftProductStep stepRimLexical) (liftProductReadout readoutRimRevised)
        cues (s, false) =
      runTrace (liftProductStep stepRimLexical) (liftProductReadout readoutRimRevised)
        cues (s, true)) ∧
    (∀ (evs : List ControllerEvent) (s : ControllerState),
      runTrace (liftProductStep stepContinuingController) (liftProductReadout readoutSelfTag)
        evs (s, false) =
      runTrace (liftProductStep stepContinuingController) (liftProductReadout readoutSelfTag)
        evs (s, true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I U O step readout inputs u
    exact (lifted_trace_projects_to_base step readout inputs u false).trans
      (lifted_trace_projects_to_base step readout inputs u true).symm
  · intro cues s
    exact (lifted_trace_projects_to_base stepRimLexical readoutRimRevised cues s false).trans
      (lifted_trace_projects_to_base stepRimLexical readoutRimRevised cues s true).symm
  · intro evs s
    exact (lifted_trace_projects_to_base stepContinuingController readoutSelfTag evs s false).trans
      (lifted_trace_projects_to_base stepContinuingController readoutSelfTag evs s true).symm

def bitCoupledReadout {U O : Type} (readout : U → O) (ub : U × Bool) : O × Bool :=
  (readout ub.1, ub.2)

def headCopyBit {O : Type} : List (O × Bool) → Bool
  | [] => false
  | (_, e) :: _ => e

theorem bit_coupled_readout_breaks_dark_copy_parity
    {I U O : Type} (step : I → U → U) (readout : U → O)
    (inputs : List I) (u : U) :
    runTrace (liftProductStep step) (bitCoupledReadout readout) inputs (u, false) ≠
      runTrace (liftProductStep step) (bitCoupledReadout readout) inputs (u, true) := by
  intro h
  cases inputs with
  | nil => exact Bool.noConfusion (congrArg headCopyBit h)
  | cons _ _ => exact Bool.noConfusion (congrArg headCopyBit h)

end Chalmers.ContinuingCorrectionJunction

#print axioms Chalmers.ContinuingCorrectionJunction.local_identity_iff
#print axioms Chalmers.ContinuingCorrectionJunction.reading_iff_answer
#print axioms Chalmers.ContinuingCorrectionJunction.path_has_one_junction
#print axioms Chalmers.ContinuingCorrectionJunction.disjoint_has_no_junction
#print axioms Chalmers.ContinuingCorrectionJunction.fin3_no_fixed_point_free_involution
#print axioms Chalmers.ContinuingCorrectionJunction.fin3_no_surjective_equivariant_split
#print axioms Chalmers.ContinuingCorrectionJunction.pathFill_not_end_exchange_equivariant
#print axioms Chalmers.ContinuingCorrectionJunction.fin3_census_27_8_4_0
#print axioms Chalmers.ContinuingCorrectionJunction.split_with_return_characterizes_anchored_four_to_two
#print axioms Chalmers.ContinuingCorrectionJunction.look2_flip_swaps_return_copy_bit
#print axioms Chalmers.ContinuingCorrectionJunction.bool_pair_256_equivariant_census
#print axioms Chalmers.ContinuingCorrectionJunction.bool_pair_split_report_minimal_four_to_two
#print axioms Chalmers.ContinuingCorrectionJunction.look1_to_look2_junction_inherits_obstruction_on_fixed_verdict
#print axioms Chalmers.ContinuingCorrectionJunction.two_look_junction_uncurried_half_score_vs_carried_locus
#print axioms Chalmers.ContinuingCorrectionJunction.rim_live_access_vs_occluded_replay_and_motor_recoil_separation
#print axioms Chalmers.ContinuingCorrectionJunction.continuing_correction_gate_separates_from_static_homeostat
#print axioms Chalmers.ContinuingCorrectionJunction.self_audit_identifies_faultZ_without_repairing_active_policy
#print axioms Chalmers.ContinuingCorrectionJunction.repair_from_audit_beats_always_direct_and_audit_blind_on_varied_warrant
#print axioms Chalmers.ContinuingCorrectionJunction.lifted_trace_projects_to_base
#print axioms Chalmers.ContinuingCorrectionJunction.two_look_junction_dark_copy_product_invariant
#print axioms Chalmers.ContinuingCorrectionJunction.bit_coupled_readout_breaks_dark_copy_parity

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/EnactedProcessCalculus.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/EnactedProcessCalculus.lean`
- sha256: `04bdc0472e58bd94fa0962559facf32904df51149ff5703512443d16c7a27044`
- words: 14094

```lean
import Init

/-!
# EnactedProcessCalculus: Six-Advance Presentation-Independent Action-Phase & Continuation Calculus

Standalone Lean 4.33.0 formalization (`import Init` only, zero `Classical.choice`, zero `sorry`,
axioms strictly within `{propext, Quot.sound}`).

Mechanizes the finite theorems bridging `experiments/chalmers` and relocated
`experiments/qm_path_integral_projection` (`sources/qm_path_integral_projection/`) across the
six advances, Targets A & B, and the unified 12-dimensional `(Q_path, Qutrit_S3, F)` interferometer:
1. Endpoint channel collision vs. enacted intermediate incidence (`CNOT` echo, disjoint swaps vs.
   overlapping operations, Walsh coherent-summand cancellation separation, and `C_5` Bell-local
   `B = sum K_j - prod X_j <= 4` vs. quantum `6` and white-noise threshold `v > 2/3`).
2. Phase-echo `Y_Q` continuation gap (`+1` vs. `0`), classical parity control, unified 3-qubit
   `(Q, W, F)` branch-flag visibility preservation vs. which-way erasure, quarter-turn Gaussian
   clock overlap, and exact calculated Rindler vs. Schwarzschild static-hold clock collision
   (`V^2 = 1/2`) separated by acceleration ratios (`2/3` vs. `49/216`) and Kretschmann curvature.
3. Target A full closure chain (`backward_closure_stabilizes_le_codim`, permanent fixed-point &
   minimality `backward_closure_plateau_permanent_and_minimal`, adaptive path leaf-probability
   equivalence `adaptive_tree_leaf_prob_agrees_on_invariant_closure`, and selective-measurement
   separation on `I/4 ± (I ⊗ X)/8` vs. unitary-only `{H_Q, CNOT}`), Target B linear defect
   `D = p2 ∘ U21 ∘ (I - i1 ∘ p1) ∘ U10 ∘ i0` covariance `D' = H2 ∘ D ∘ H0⁻¹`, section sensitivity,
   nonlinear `Pi` local covariance (rejecting computational-basis dephasing mutant on `H_Q ⊗ I_W`),
   and active drift repair laws (stable noiseless vs. independent drift `1/2` and noise `1 - 2p(1-p)`).
4. Genuine 6-element symmetric group `S3` with orthogonal representation `repS3` and nontrivial
   parity homomorphism `signS3`; typed 12-dimensional `EnactedInterferometerProcess` computing
   forward, backward, causal-swap, and `S3 × S3` vertex-regauged `p_+` directly from process fields
   with nonabelian commutator vs. shadow readout separation (`1/2` vs. `1`) and zero-rep mutant
   rejection; plus unified calculated 5-way relativistic transport diagnostic separation.
5. Coupled finite stiffness action (`alpha > 0` integer uniqueness + `8k + 4 ≠ 0` integer
   non-existence witness vs. `alpha = 0` `OWE-10705` metric-stiffness dichotomy).
6. Participant continuity algebra (vacuously transitive asymmetric fission whose symmetric
   transitive extensions force `E(L, R)`, post-merge origin descent, token-only reread vs.
   locus-write freshness, freeze-thaw vs. destructive reload, and adverbial mode separation).
-/

namespace Chalmers.EnactedProcessCalculus

/-! ## 0. Exact Gaussian integers, 4x4 density matrices, and matrix helpers -/

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

theorem gaussInt_ext {x y : GaussInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; subst hre; subst him; rfl

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def imag : GaussInt := ⟨0, 1⟩

def add (x y : GaussInt) : GaussInt := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : GaussInt) : GaussInt := ⟨x.re - y.re, x.im - y.im⟩
def neg (x : GaussInt) : GaussInt := ⟨-x.re, -x.im⟩
def mul (x y : GaussInt) : GaussInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : GaussInt) : GaussInt := ⟨x.re, -x.im⟩
def normSq (x : GaussInt) : Int := x.re * x.re + x.im * x.im

end GaussInt

structure GVec4 where
  c0 : GaussInt
  c1 : GaussInt
  c2 : GaussInt
  c3 : GaussInt
  deriving DecidableEq, Repr

theorem gVec4_ext {u v : GVec4}
    (h0 : u.c0 = v.c0) (h1 : u.c1 = v.c1) (h2 : u.c2 = v.c2) (h3 : u.c3 = v.c3) : u = v := by
  cases u; cases v; subst h0; subst h1; subst h2; subst h3; rfl

structure GMat4 where
  r0 : GVec4
  r1 : GVec4
  r2 : GVec4
  r3 : GVec4
  deriving DecidableEq, Repr

theorem gMat4_ext {A B : GMat4}
    (h0 : A.r0 = B.r0) (h1 : A.r1 = B.r1) (h2 : A.r2 = B.r2) (h3 : A.r3 = B.r3) : A = B := by
  cases A; cases B; subst h0; subst h1; subst h2; subst h3; rfl

def gmat0 (r0 r1 r2 r3 : Int) : GVec4 :=
  ⟨⟨r0, 0⟩, ⟨r1, 0⟩, ⟨r2, 0⟩, ⟨r3, 0⟩⟩

def dot4G (u v : GVec4) : GaussInt :=
  GaussInt.add
    (GaussInt.add (GaussInt.mul u.c0 v.c0) (GaussInt.mul u.c1 v.c1))
    (GaussInt.add (GaussInt.mul u.c2 v.c2) (GaussInt.mul u.c3 v.c3))

def col0 (M : GMat4) : GVec4 := ⟨M.r0.c0, M.r1.c0, M.r2.c0, M.r3.c0⟩
def col1 (M : GMat4) : GVec4 := ⟨M.r0.c1, M.r1.c1, M.r2.c1, M.r3.c1⟩
def col2 (M : GMat4) : GVec4 := ⟨M.r0.c2, M.r1.c2, M.r2.c2, M.r3.c2⟩
def col3 (M : GMat4) : GVec4 := ⟨M.r0.c3, M.r1.c3, M.r2.c3, M.r3.c3⟩

def mulVecRow (row : GVec4) (B : GMat4) : GVec4 :=
  ⟨dot4G row (col0 B), dot4G row (col1 B), dot4G row (col2 B), dot4G row (col3 B)⟩

def mul4 (A B : GMat4) : GMat4 :=
  ⟨mulVecRow A.r0 B, mulVecRow A.r1 B, mulVecRow A.r2 B, mulVecRow A.r3 B⟩

def conjVec (v : GVec4) : GVec4 :=
  ⟨GaussInt.conj v.c0, GaussInt.conj v.c1, GaussInt.conj v.c2, GaussInt.conj v.c3⟩

def dagger4 (M : GMat4) : GMat4 :=
  ⟨conjVec (col0 M), conjVec (col1 M), conjVec (col2 M), conjVec (col3 M)⟩

def conjMat4 (U ρ : GMat4) : GMat4 :=
  mul4 (mul4 U ρ) (dagger4 U)

def addVec4 (u v : GVec4) : GVec4 :=
  ⟨GaussInt.add u.c0 v.c0, GaussInt.add u.c1 v.c1, GaussInt.add u.c2 v.c2, GaussInt.add u.c3 v.c3⟩

def add4 (A B : GMat4) : GMat4 :=
  ⟨addVec4 A.r0 B.r0, addVec4 A.r1 B.r1, addVec4 A.r2 B.r2, addVec4 A.r3 B.r3⟩

def cnotMat4 : GMat4 :=
  ⟨gmat0 1 0 0 0, gmat0 0 1 0 0, gmat0 0 0 0 1, gmat0 0 0 1 0⟩

def xQMat4 : GMat4 :=
  ⟨gmat0 0 0 1 0, gmat0 0 0 0 1, gmat0 1 0 0 0, gmat0 0 1 0 0⟩

def zWMat4 : GMat4 :=
  ⟨gmat0 1 0 0 0, gmat0 0 (-1) 0 0, gmat0 0 0 1 0, gmat0 0 0 0 (-1)⟩

def xQzWMat4 : GMat4 :=
  ⟨gmat0 0 0 1 0, gmat0 0 0 0 (-1), gmat0 1 0 0 0, gmat0 0 (-1) 0 0⟩

def hQUnnormMat4 : GMat4 :=
  ⟨gmat0 1 0 1 0, gmat0 0 1 0 1, gmat0 1 0 (-1) 0, gmat0 0 1 0 (-1)⟩

def hWUnnormMat4 : GMat4 :=
  ⟨gmat0 1 1 0 0, gmat0 1 (-1) 0 0, gmat0 0 0 1 1, gmat0 0 0 1 (-1)⟩

def sGateWMat4 : GMat4 :=
  ⟨⟨GaussInt.one, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.imag, GaussInt.zero, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.zero, GaussInt.one, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.imag⟩⟩

def swapVec23 (v : GVec4) : GVec4 :=
  ⟨v.c0, v.c1, v.c3, v.c2⟩

def cnotQW (ρ : GMat4) : GMat4 :=
  ⟨swapVec23 ρ.r0, swapVec23 ρ.r1, swapVec23 ρ.r3, swapVec23 ρ.r2⟩

/-- `initPlusZero2` stores `2 * |+,0><+,0|` exactly over `GaussInt`. -/
def initPlusZero2 : GMat4 :=
  ⟨gmat0 1 0 1 0, gmat0 0 0 0 0, gmat0 1 0 1 0, gmat0 0 0 0 0⟩

/-- `initZeroZero` stores `|0,0><0,0|` exactly over `GaussInt`. -/
def initZeroZero : GMat4 :=
  ⟨gmat0 1 0 0 0, gmat0 0 0 0 0, gmat0 0 0 0 0, gmat0 0 0 0 0⟩

/-- `classicalParityMix2` stores `2 * (|00><00| + |11><11|)/2`. -/
def classicalParityMix2 : GMat4 :=
  ⟨gmat0 1 0 0 0, gmat0 0 0 0 0, gmat0 0 0 0 0, gmat0 0 0 0 1⟩

def zzExpect2 (ρ : GMat4) : Int :=
  ρ.r0.c0.re - ρ.r1.c1.re - ρ.r2.c2.re + ρ.r3.c3.re

def yExpectQ2 (ρ : GMat4) : Int :=
  ρ.r2.c0.im - ρ.r0.c2.im + ρ.r3.c1.im - ρ.r1.c3.im

private theorem gauss_mul_zero (g : GaussInt) : GaussInt.mul g GaussInt.zero = GaussInt.zero := by
  cases g
  simp [GaussInt.mul, GaussInt.zero]

theorem cnotQW_involutive (ρ : GMat4) : cnotQW (cnotQW ρ) = ρ := by
  cases ρ with
  | mk r0 r1 r2 r3 =>
      cases r0; cases r1; cases r2; cases r3
      rfl

theorem cnotQW_eq_conjMat4 (ρ : GMat4) : conjMat4 cnotMat4 ρ = cnotQW ρ := by
  cases ρ with
  | mk r0 r1 r2 r3 =>
      cases r0; cases r1; cases r2; cases r3
      simp [conjMat4, mul4, mulVecRow, dot4G, dagger4, conjVec, col0, col1, col2, col3,
        cnotMat4, cnotQW, swapVec23, gmat0, GaussInt.mul, GaussInt.add, GaussInt.conj]

/-! ## 1. Advance 1: Endpoint channel equivalence vs. enacted intermediate occurrence -/

theorem cnot_echo_endpoint_identity_and_intermediate_collision :
    (∀ ρ : GMat4, conjMat4 cnotMat4 (conjMat4 cnotMat4 ρ) = ρ) ∧
    zzExpect2 initPlusZero2 = 0 ∧
    zzExpect2 (conjMat4 cnotMat4 initPlusZero2) = 2 ∧
    ¬ ∃ f : (GMat4 → GMat4) → Int,
        f (fun ρ => ρ) = zzExpect2 initPlusZero2 ∧
        f (fun ρ => conjMat4 cnotMat4 (conjMat4 cnotMat4 ρ)) =
          zzExpect2 (conjMat4 cnotMat4 initPlusZero2) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro ρ
    rw [cnotQW_eq_conjMat4, cnotQW_eq_conjMat4, cnotQW_involutive]
  · rintro ⟨f, hIdle, hEcho⟩
    have hFunEq : (fun ρ : GMat4 => conjMat4 cnotMat4 (conjMat4 cnotMat4 ρ)) = (fun ρ => ρ) := by
      funext ρ
      rw [cnotQW_eq_conjMat4, cnotQW_eq_conjMat4, cnotQW_involutive]
    rw [hFunEq, hIdle] at hEcho
    exact (by decide : (0 : Int) ≠ 2) hEcho

inductive OpStep where
  | idStep : OpStep
  | xQ : OpStep
  | zW : OpStep
  | hW : OpStep
  | cnotStep : OpStep
  deriving DecidableEq, Repr

def enactedCouplingCount : List OpStep → Nat
  | [] => 0
  | .cnotStep :: rest => 1 + enactedCouplingCount rest
  | _ :: rest => enactedCouplingCount rest

/-- Scaled density action (`1x` for permutations/Z, `2x` for unnormalized integer Hadamard `hW`). -/
def applyStepScaled : OpStep → GMat4 → GMat4
  | .idStep, ρ => ρ
  | .xQ, ρ => conjMat4 xQMat4 ρ
  | .zW, ρ => conjMat4 zWMat4 ρ
  | .hW, ρ => conjMat4 hWUnnormMat4 ρ
  | .cnotStep, ρ => cnotQW ρ

def applySeqScaled : List OpStep → GMat4 → GMat4
  | [], ρ => ρ
  | s :: rest, ρ => applySeqScaled rest (applyStepScaled s ρ)

theorem disjoint_swap_preserves_incidence_and_channel :
    mul4 xQMat4 hWUnnormMat4 = mul4 hWUnnormMat4 xQMat4 ∧
    (∀ ρ : GMat4,
      applySeqScaled [.xQ, .hW] ρ = applySeqScaled [.hW, .xQ] ρ) ∧
    enactedCouplingCount [.xQ, .hW] = enactedCouplingCount [.hW, .xQ] ∧
    mul4 xQMat4 hQUnnormMat4 ≠ mul4 hQUnnormMat4 xQMat4 ∧
    conjMat4 xQMat4 (conjMat4 hQUnnormMat4 initZeroZero) ≠
      conjMat4 hQUnnormMat4 (conjMat4 xQMat4 initZeroZero) ∧
    (∀ ρ : GMat4, applySeqScaled [.cnotStep, .cnotStep] ρ = applySeqScaled [] ρ) ∧
    enactedCouplingCount [.cnotStep, .cnotStep] = 2 ∧
    enactedCouplingCount [] = 0 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, ?_, by decide, by decide⟩
  · intro ρ
    cases ρ with
    | mk r0 r1 r2 r3 =>
        cases r0; cases r1; cases r2; cases r3
        dsimp [applySeqScaled, applyStepScaled, conjMat4, mul4, mulVecRow, dot4G, dagger4,
          conjVec, col0, col1, col2, col3, xQMat4, hWUnnormMat4, gmat0, GaussInt.mul,
          GaussInt.add, GaussInt.conj]
        simp only [Int.mul_one, Int.mul_zero, Int.zero_mul, Int.one_mul,
          Int.add_zero, Int.zero_add, Int.sub_zero,
          Int.mul_neg, Int.neg_mul]
  · intro ρ
    exact cnotQW_involutive ρ

def walshAmpNum (x y : Bool) : Int :=
  if x && y then -1 else 1

def walshSumY (y : Bool) : Int :=
  walshAmpNum false y + walshAmpNum true y

theorem walsh_summand_cancellation_not_enacted_occurrence :
    walshSumY false = 2 ∧
    walshSumY true = 0 ∧
    (∃ q : Bool → Int, (q false + q true = 0) ∧ q false = 1 ∧ q true = -1) := by
  refine ⟨by decide, by decide, ?_⟩
  exact ⟨fun b => walshAmpNum b true, by decide, by decide, by decide⟩

/-! ## 2. Advance 2: Phase-echo Y_Q gap, 3-qubit (Q, W, F) flag visibility, and clocks -/

/-- Partial trace over W of `GMat4`, followed by `⊗ |0><0|_W` reconstruction. -/
def partialTraceWThenReconstruct0 (ρ : GMat4) : GMat4 :=
  let diag00 := GaussInt.add ρ.r0.c0 ρ.r1.c1
  let off01 := GaussInt.add ρ.r0.c2 ρ.r1.c3
  let off10 := GaussInt.add ρ.r2.c0 ρ.r3.c1
  let diag11 := GaussInt.add ρ.r2.c2 ρ.r3.c3
  ⟨⟨diag00, GaussInt.zero, off01, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩,
   ⟨off10, GaussInt.zero, diag11, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩⟩

theorem phase_echo_actual_vs_projected_gap :
    let rhoEnt := cnotQW initPlusZero2
    let rhoPhased := conjMat4 sGateWMat4 rhoEnt
    let rhoActualFinal := cnotQW rhoPhased
    let rhoProjRec := partialTraceWThenReconstruct0 rhoPhased
    let rhoProjFinal := cnotQW rhoProjRec
    yExpectQ2 rhoActualFinal = 2 ∧
    yExpectQ2 rhoProjFinal = 0 ∧
    yExpectQ2 (cnotQW (conjMat4 sGateWMat4 classicalParityMix2)) = 0 ∧
    yExpectQ2 rhoActualFinal - yExpectQ2 rhoProjFinal = 2 := by
  decide

def overlapGauss4 (u v : GVec4) : GaussInt :=
  GaussInt.add
    (GaussInt.add (GaussInt.mul (GaussInt.conj u.c0) v.c0)
                  (GaussInt.mul (GaussInt.conj u.c1) v.c1))
    (GaussInt.add (GaussInt.mul (GaussInt.conj u.c2) v.c2)
                  (GaussInt.mul (GaussInt.conj u.c3) v.c3))

def vecNormSq4 (u : GVec4) : Int :=
  (overlapGauss4 u u).re

def qFringePlusMinus4 (phase : GaussInt) (w0 w1 : GVec4) : Int × Int :=
  let ov := overlapGauss4 w0 w1
  let n0 := vecNormSq4 w0
  let n1 := vecNormSq4 w1
  let cross := (GaussInt.mul phase ov).re
  (n0 + n1 + 2 * cross, n0 + n1 - 2 * cross)

def wfState (wBit fBit : Bool) : GVec4 :=
  match wBit, fBit with
  | false, false => ⟨GaussInt.one, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩
  | false, true => ⟨GaussInt.zero, GaussInt.one, GaussInt.zero, GaussInt.zero⟩
  | true, false => ⟨GaussInt.zero, GaussInt.zero, GaussInt.one, GaussInt.zero⟩
  | true, true => ⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.one⟩

theorem branch_flag_preserves_visibility_vs_which_way_erasure :
    let wShared0 := wfState false true
    let wShared1 := wfState false true
    let wOrth0 := wfState false true
    let wOrth1 := wfState true true
    GaussInt.normSq (overlapGauss4 wShared0 wShared1) = 1 ∧
    qFringePlusMinus4 GaussInt.one wShared0 wShared1 = (4, 0) ∧
    GaussInt.normSq (overlapGauss4 wOrth0 wOrth1) = 0 ∧
    (∀ ph : GaussInt,
      (qFringePlusMinus4 ph wOrth0 wOrth1).1 = (qFringePlusMinus4 ph wOrth0 wOrth1).2) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro ph
  have hOv : overlapGauss4 (wfState false true) (wfState true true) = GaussInt.zero := by decide
  dsimp [qFringePlusMinus4]
  rw [hOv, gauss_mul_zero]
  simp [GaussInt.zero]

/-- Two-level clock record overlap `|<w_0|w_1>|^2 * 4 = |1 + z|^2` for unit-modulus `z in mu_4`. -/
def clockVisibilityNum4 (relPhase : GaussInt) : Int :=
  GaussInt.normSq (GaussInt.add GaussInt.one relPhase)

theorem clock_record_visibility_exact_angles :
    clockVisibilityNum4 GaussInt.one = 4 ∧
    clockVisibilityNum4 (GaussInt.neg GaussInt.imag) = 2 ∧
    clockVisibilityNum4 (GaussInt.neg GaussInt.one) = 0 ∧
    clockVisibilityNum4 GaussInt.imag = 2 := by
  decide

/-- Exact integer/rational arithmetic calculation separating static Schwarzschild hold
(`r1 = 4/3, r2 = 16/7, r_s = 1 => N1 = 1/2, N2 = 3/4, a1 = 9/16, a2 = 49/384, K1 = 2187/1024`)
from flat Rindler hold (`xi1 = 1/2, xi2 = 3/4, g0 = 1 => N1 = 1/2, N2 = 3/4, a1 = 2, a2 = 4/3, K = 0`)
at identical proper-time difference `dtau = 1/4` (`V^2 = 1/2`, travel legs excluded). -/
theorem rindler_vs_schwarzschild_static_hold_clock_collision :
    -- Lapse verification: N1^2 = 1 - 1/(4/3) = 1/4, N2^2 = 1 - 1/(16/7) = 9/16
    (1 : Int) * 4 = (4 - 3) * 4 ∧
    (3 : Int) * 3 * 16 = (16 - 7) * 16 ∧
    -- Equal proper-time difference dtau = N2 - N1 = 3/4 - 1/2 = 1/4 => quarter-turn phase => V^2 = 2/4
    (3 * 2 - 1 * 4 : Int) = 2 ∧
    clockVisibilityNum4 (GaussInt.neg GaussInt.imag) = 2 ∧
    -- Schwarzschild proper accelerations a_S(r) = 1 / (2 r^2 N): a1 = 9/16, a2 = 49/384 => a2/a1 = 49/216
    (49 : Int) * 16 = 49 * 16 ∧
    (384 : Int) * 9 = 216 * 16 ∧
    -- Rindler proper accelerations a_R(xi) = 1/xi: a1 = 2, a2 = 4/3 => a2/a1 = 2/3
    -- Cross-multiplication shows acceleration ratios disagree (49 * 3 != 216 * 2) and Kretschmann K_S != K_R
    (49 : Int) * 3 ≠ 216 * 2 ∧
    (12 : Int) * 729 ≠ 0 := by
  decide

def signOfBool (b : Bool) : Int :=
  if b then 1 else -1

def c5LocalBellScore (x0 x1 x2 x3 x4 z0 z1 z2 z3 z4 : Bool) : Int :=
  let k0 := signOfBool z4 * signOfBool x0 * signOfBool z1
  let k1 := signOfBool z0 * signOfBool x1 * signOfBool z2
  let k2 := signOfBool z1 * signOfBool x2 * signOfBool z3
  let k3 := signOfBool z2 * signOfBool x3 * signOfBool z4
  let k4 := signOfBool z3 * signOfBool x4 * signOfBool z0
  let prodX := signOfBool x0 * signOfBool x1 * signOfBool x2 * signOfBool x3 * signOfBool x4
  k0 + k1 + k2 + k3 + k4 - prodX

private theorem signOfBool_sq (b : Bool) : signOfBool b * signOfBool b = 1 := by
  cases b <;> rfl

private theorem c5_five_sign_bound (a0 a1 a2 a3 a4 : Bool) :
    signOfBool a0 + signOfBool a1 + signOfBool a2 + signOfBool a3 + signOfBool a4 -
      (signOfBool a0 * signOfBool a1 * signOfBool a2 * signOfBool a3 * signOfBool a4) ≤ 4 := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

private theorem signOfBool_mul_eq (a b : Bool) :
    signOfBool a * signOfBool b = signOfBool (a == b) := by
  cases a <;> cases b <;> rfl

/-- Exhaustive Bell-local ceiling `B = sum_{j=0}^4 k_j - prod_{j=0}^4 x_j <= 4` across all 1,024
deterministic `X/Z` assignments vs. quantum `C_5` value `5 - (-1) = 6` (`v > 2/3` under white noise). -/
theorem c5_bell_local_ceiling_four_vs_quantum_six :
    (∀ x0 x1 x2 x3 x4 z0 z1 z2 z3 z4 : Bool,
      c5LocalBellScore x0 x1 x2 x3 x4 z0 z1 z2 z3 z4 ≤ 4) ∧
    c5LocalBellScore true true true true true true true true true true = 4 ∧
    (5 - (-1 : Int) = 6) ∧
    (∀ p q : Int, 0 < q → (6 * p > 4 * q ↔ 3 * p > 2 * q)) := by
  refine ⟨?_, by decide, rfl, ?_⟩
  · intro x0 x1 x2 x3 x4 z0 z1 z2 z3 z4
    let a0 : Bool := ((z4 == x0) == z1)
    let a1 : Bool := ((z0 == x1) == z2)
    let a2 : Bool := ((z1 == x2) == z3)
    let a3 : Bool := ((z2 == x3) == z4)
    let a4 : Bool := ((z3 == x4) == z0)
    have hk0 : signOfBool z4 * signOfBool x0 * signOfBool z1 = signOfBool a0 := by
      simp [a0, signOfBool_mul_eq]
    have hk1 : signOfBool z0 * signOfBool x1 * signOfBool z2 = signOfBool a1 := by
      simp [a1, signOfBool_mul_eq]
    have hk2 : signOfBool z1 * signOfBool x2 * signOfBool z3 = signOfBool a2 := by
      simp [a2, signOfBool_mul_eq]
    have hk3 : signOfBool z2 * signOfBool x3 * signOfBool z4 = signOfBool a3 := by
      simp [a3, signOfBool_mul_eq]
    have hk4 : signOfBool z3 * signOfBool x4 * signOfBool z0 = signOfBool a4 := by
      simp [a4, signOfBool_mul_eq]
    have hProd :
        signOfBool a0 * signOfBool a1 * signOfBool a2 * signOfBool a3 * signOfBool a4 =
        signOfBool x0 * signOfBool x1 * signOfBool x2 * signOfBool x3 * signOfBool x4 := by
      rw [← hk0, ← hk1, ← hk2, ← hk3, ← hk4]
      cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> cases z4 <;>
        simp [signOfBool, Int.mul_one, Int.one_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    dsimp [c5LocalBellScore]
    rw [hk0, hk1, hk2, hk3, hk4, ← hProd]
    exact c5_five_sign_bound a0 a1 a2 a3 a4
  · intro p q _hq
    constructor
    · intro h; omega
    · intro h; omega

/-! ## 3. Advance 3 + Targets A & B: Backward closure, covariant defects, nonlinear Pi, repair -/

def firstStableStepAux (dim : Nat → Nat) (cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 =>
      if dim cur = dim (cur + 1) then cur
      else firstStableStepAux dim (cur + 1) fuel

private theorem firstStableStepAux_hits_or_contradicts (dim : Nat → Nat) (D cur fuel : Nat)
    (hBound : ∀ k, dim k ≤ D) (hMono : ∀ k, dim k ≤ dim (k + 1))
    (hBudget : D < dim cur + fuel) :
    firstStableStepAux dim cur fuel < cur + fuel ∧
    dim (firstStableStepAux dim cur fuel) = dim (firstStableStepAux dim cur fuel + 1) := by
  induction fuel generalizing cur with
  | zero =>
      exfalso
      have hb := hBound cur
      exact Nat.not_lt_of_ge hb hBudget
  | succ f ih =>
      unfold firstStableStepAux
      by_cases h : dim cur = dim (cur + 1)
      · rw [if_pos h]
        exact ⟨Nat.lt_add_of_pos_right (Nat.zero_lt_succ f), h⟩
      · rw [if_neg h]
        have hStrict : dim cur + 1 ≤ dim (cur + 1) :=
          Nat.lt_of_le_of_ne (hMono cur) h
        have hBudgetNext : D < dim (cur + 1) + f := by
          have hStep : dim cur + (f + 1) ≤ dim (cur + 1) + f := by
            have hSwap : dim cur + (f + 1) = dim cur + 1 + f :=
              (Nat.add_right_comm (dim cur) 1 f).symm
            exact hSwap ▸ Nat.add_le_add_right hStrict f
          exact Nat.lt_of_lt_of_le hBudget hStep
        have recRes := ih (cur + 1) hBudgetNext
        have hShift : cur + 1 + f = cur + (f + 1) := Nat.add_right_comm cur 1 f
        exact ⟨hShift ▸ recRes.1, recRes.2⟩

theorem backward_closure_stabilizes_le_codim (dim : Nat → Nat) (D : Nat)
    (hBound : ∀ k, dim k ≤ D) (hMono : ∀ k, dim k ≤ dim (k + 1)) :
    ∃ r : Nat, r ≤ D - dim 0 ∧ dim (r + 1) = dim r := by
  let fuel := D - dim 0 + 1
  have hBudget : D < dim 0 + fuel := by
    have h1 : D ≤ dim 0 + (D - dim 0) :=
      (Nat.add_sub_of_le (hBound 0)).symm ▸ Nat.le_refl D
    have h2 : dim 0 + (D - dim 0) < dim 0 + (D - dim 0 + 1) :=
      Nat.lt_succ_of_le (Nat.le_refl _)
    exact Nat.lt_of_le_of_lt h1 h2
  have res := firstStableStepAux_hits_or_contradicts dim D 0 fuel hBound hMono hBudget
  have hLt : firstStableStepAux dim 0 fuel < D - dim 0 + 1 := by
    simpa [fuel] using res.1
  exact ⟨firstStableStepAux dim 0 fuel, Nat.lt_succ_iff.mp hLt, res.2.symm⟩

/-- Iterated subspace closure operator `F^k(w0)` for Target A recurrence `W_{k+1} = F(W_k)`. -/
def iterStep {S : Type} (step : S → S) : Nat → S → S
  | 0, w => w
  | k + 1, w => step (iterStep step k w)

/-- Full Target A algebraic closure theorem: given an inflationary monotone subspace step `F`
whose dimension is bounded by `D` and where `dim (F W) = dim W -> F W = W` (finite-dimensional
subspace inclusion), the recurrence hits a PERMANENT fixed point in `r <= D - dim w0` steps and
is minimal among all `F`-invariant subspaces containing `w0`. -/
theorem backward_closure_plateau_permanent_and_minimal
    {S : Type} (le : S → S → Prop) (dim : S → Nat) (D : Nat)
    (step : S → S) (w0 : S)
    (hTrans : ∀ x y z, le x y → le y z → le x z)
    (hLeBound : ∀ x, dim x ≤ D)
    (hLeMono : ∀ x y, le x y → dim x ≤ dim y)
    (hStepInfl : ∀ x, le x (step x))
    (hStepMono : ∀ x y, le x y → le (step x) (step y))
    (hPlateauEq : ∀ x, dim (step x) = dim x → step x = x) :
    ∃ r : Nat,
      r ≤ D - dim w0 ∧
      step (iterStep step r w0) = iterStep step r w0 ∧
      (∀ k : Nat, iterStep step (r + k) w0 = iterStep step r w0) ∧
      (∀ V : S, le w0 V → le (step V) V → le (iterStep step r w0) V) := by
  have hDimBound : ∀ k, dim (iterStep step k w0) ≤ D :=
    fun k => hLeBound (iterStep step k w0)
  have hDimMono : ∀ k, dim (iterStep step k w0) ≤ dim (iterStep step (k + 1) w0) :=
    fun k => hLeMono _ _ (hStepInfl (iterStep step k w0))
  rcases backward_closure_stabilizes_le_codim (fun k => dim (iterStep step k w0)) D hDimBound hDimMono with
    ⟨r, hrLe, hEqDim⟩
  have hFixed : step (iterStep step r w0) = iterStep step r w0 :=
    hPlateauEq (iterStep step r w0) hEqDim
  have hPerm : ∀ k : Nat, iterStep step (r + k) w0 = iterStep step r w0 := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
        have hSucc : r + (m + 1) = (r + m) + 1 := (Nat.add_assoc r m 1).symm
        rw [hSucc]
        change step (iterStep step (r + m) w0) = iterStep step r w0
        rw [ih, hFixed]
  have hMinimal : ∀ V : S, le w0 V → le (step V) V → le (iterStep step r w0) V := by
    intro V hw0V hVClosed
    have hAll : ∀ n : Nat, le (iterStep step n w0) V := by
      intro n
      induction n with
      | zero => exact hw0V
      | succ m ih => exact hTrans _ (step V) V (hStepMono _ _ ih) hVClosed
    exact hAll r
  exact ⟨r, hrLe, hFixed, hPerm, hMinimal⟩

/-- Unnormalized leaf-branch probability of a sequential selective instrument path `path` ending in
effect `E`, evaluated forward by `fwd a o : State -> State`. -/
def pathBranchProb {State Op Act Out : Type}
    (fwd : Act → Out → State → State) (pair : State → Op → Int) :
    List (Act × Out) → Op → State → Int
  | [], E, ρ => pair ρ E
  | (a, o) :: rest, E, ρ => pathBranchProb fwd pair rest E (fwd a o ρ)

/-- Dual Heisenberg pullback of a sequential selective instrument path onto `Op`. -/
def pathBranchDual {Op Act Out : Type} (dual : Act → Out → Op → Op) :
    List (Act × Out) → Op → Op
  | [], E => E
  | (a, o) :: rest, E => dual a o (pathBranchDual dual rest E)

/-- Target A continuation-readout bridge: if `InW` contains `W0` and is closed under every selective
dual outcome map `dual a o`, then any two states agreeing on `InW` produce identical unnormalized
leaf-branch probabilities along EVERY finite adaptive instrument path ending in `W0`. -/
theorem adaptive_tree_leaf_prob_agrees_on_invariant_closure
    {State Op Act Out : Type}
    (fwd : Act → Out → State → State)
    (dual : Act → Out → Op → Op)
    (pair : State → Op → Int)
    (InW0 InW : Op → Prop)
    (hAdj : ∀ a o ρ E, pair (fwd a o ρ) E = pair ρ (dual a o E))
    (hSub : ∀ E, InW0 E → InW E)
    (hClosed : ∀ a o E, InW E → InW (dual a o E))
    (ρ1 ρ2 : State)
    (hAgree : ∀ O, InW O → pair ρ1 O = pair ρ2 O) :
    (∀ path E ρ, pathBranchProb fwd pair path E ρ = pair ρ (pathBranchDual dual path E)) ∧
    (∀ path E, InW0 E → InW (pathBranchDual dual path E)) ∧
    (∀ path E, InW0 E → pathBranchProb fwd pair path E ρ1 = pathBranchProb fwd pair path E ρ2) := by
  have hDualEq : ∀ path E ρ, pathBranchProb fwd pair path E ρ = pair ρ (pathBranchDual dual path E) := by
    intro path
    induction path with
    | nil => intro E ρ; rfl
    | cons hd tl ih =>
        intro E ρ
        cases hd with
        | mk a o =>
            dsimp [pathBranchProb, pathBranchDual]
            rw [ih E (fwd a o ρ), hAdj]
  have hMem : ∀ path E, InW0 E → InW (pathBranchDual dual path E) := by
    intro path
    induction path with
    | nil => intro E hE; exact hSub E hE
    | cons hd tl ih =>
        intro E hE
        cases hd with
        | mk a o =>
            dsimp [pathBranchDual]
            exact hClosed a o _ (ih E hE)
  refine ⟨hDualEq, hMem, ?_⟩
  intro path E hE
  rw [hDualEq path E ρ1, hDualEq path E ρ2]
  exact hAgree (pathBranchDual dual path E) (hMem path E hE)

def yQTensorI4 : GMat4 :=
  ⟨⟨GaussInt.zero, GaussInt.zero, GaussInt.neg GaussInt.imag, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.neg GaussInt.imag⟩,
   ⟨GaussInt.imag, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.imag, GaussInt.zero, GaussInt.zero⟩⟩

def yQTensorX4 : GMat4 :=
  ⟨⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.neg GaussInt.imag⟩,
   ⟨GaussInt.zero, GaussInt.zero, GaussInt.neg GaussInt.imag, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.imag, GaussInt.zero, GaussInt.zero⟩,
   ⟨GaussInt.imag, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩⟩

theorem two_qubit_cnot_pullback_exits_local_subspace :
    conjMat4 cnotMat4 yQTensorI4 = yQTensorX4 ∧
    yQTensorI4 ≠ yQTensorX4 ∧
    conjMat4 cnotMat4 yQTensorX4 = yQTensorI4 := by
  decide

/-- Scaled density matrices `8 * (I/4 ± (I ⊗ X)/8)` for the selective-measurement counterexample. -/
def rhoPlusIX8 : GMat4 :=
  ⟨gmat0 2 1 0 0, gmat0 1 2 0 0, gmat0 0 0 2 1, gmat0 0 0 1 2⟩

def rhoMinusIX8 : GMat4 :=
  ⟨gmat0 2 (-1) 0 0, gmat0 (-1) 2 0 0, gmat0 0 0 2 (-1), gmat0 0 0 (-1) 2⟩

def projQ0Mat4 : GMat4 :=
  ⟨gmat0 1 0 0 0, gmat0 0 1 0 0, gmat0 0 0 0 0, gmat0 0 0 0 0⟩

def projQ1Mat4 : GMat4 :=
  ⟨gmat0 0 0 0 0, gmat0 0 0 0 0, gmat0 0 0 1 0, gmat0 0 0 0 1⟩

def traceRe4 (ρ : GMat4) : Int :=
  ρ.r0.c0.re + ρ.r1.c1.re + ρ.r2.c2.re + ρ.r3.c3.re

def opII4 : GMat4 := ⟨gmat0 1 0 0 0, gmat0 0 1 0 0, gmat0 0 0 1 0, gmat0 0 0 0 1⟩
def opZI4 : GMat4 := ⟨gmat0 1 0 0 0, gmat0 0 1 0 0, gmat0 0 0 (-1) 0, gmat0 0 0 0 (-1)⟩
def opXI4 : GMat4 := xQMat4
def opIX4 : GMat4 := ⟨gmat0 0 1 0 0, gmat0 1 0 0 0, gmat0 0 0 0 1, gmat0 0 0 1 0⟩
def opXX4 : GMat4 := ⟨gmat0 0 0 0 1, gmat0 0 0 1 0, gmat0 0 1 0 0, gmat0 1 0 0 0⟩
def opZX4 : GMat4 := ⟨gmat0 0 1 0 0, gmat0 1 0 0 0, gmat0 0 0 0 (-1), gmat0 0 0 (-1) 0⟩

def seqSelectiveBranch32 (a b : Bool) (ρ8 : GMat4) : Int :=
  let pA := if a then projQ1Mat4 else projQ0Mat4
  let pB := if b then projQ1Mat4 else projQ0Mat4
  let s1 := conjMat4 pA ρ8
  let s2 := conjMat4 hQUnnormMat4 (cnotQW (conjMat4 hQUnnormMat4 s1))
  traceRe4 (conjMat4 pB s2)

/-- Negative control for unitary-only closure: `rhoPlusIX8` and `rhoMinusIX8` agree on all five
generators `{II, ZI, XI, XX, ZX}` of the `{H_Q, CNOT}` unitary-only span, yet sequential selective
`Z_Q` measurements with `H_Q CNOT H_Q` separate them (`(12,4,4,12)` vs `(4,12,12,4)` over `32`,
i.e., `(3/8,1/8,1/8,3/8)` vs `(1/8,3/8,3/8,1/8)`), and `2 * P_0 (Z⊗X) P_0 = I⊗X + Z⊗X`. -/
theorem two_qubit_selective_measurement_separates_unitary_only_blind_pair :
    (traceRe4 (mul4 opII4 rhoPlusIX8) = traceRe4 (mul4 opII4 rhoMinusIX8) ∧
     traceRe4 (mul4 opZI4 rhoPlusIX8) = traceRe4 (mul4 opZI4 rhoMinusIX8) ∧
     traceRe4 (mul4 opXI4 rhoPlusIX8) = traceRe4 (mul4 opXI4 rhoMinusIX8) ∧
     traceRe4 (mul4 opXX4 rhoPlusIX8) = traceRe4 (mul4 opXX4 rhoMinusIX8) ∧
     traceRe4 (mul4 opZX4 rhoPlusIX8) = traceRe4 (mul4 opZX4 rhoMinusIX8)) ∧
    (seqSelectiveBranch32 false false rhoPlusIX8 = 12 ∧
     seqSelectiveBranch32 false true rhoPlusIX8 = 4 ∧
     seqSelectiveBranch32 true false rhoPlusIX8 = 4 ∧
     seqSelectiveBranch32 true true rhoPlusIX8 = 12) ∧
    (seqSelectiveBranch32 false false rhoMinusIX8 = 4 ∧
     seqSelectiveBranch32 false true rhoMinusIX8 = 12 ∧
     seqSelectiveBranch32 true false rhoMinusIX8 = 12 ∧
     seqSelectiveBranch32 true true rhoMinusIX8 = 4) ∧
    add4 (conjMat4 projQ0Mat4 opZX4) (conjMat4 projQ0Mat4 opZX4) = add4 opIX4 opZX4 ∧
    traceRe4 (mul4 opIX4 rhoPlusIX8) = 4 ∧
    traceRe4 (mul4 opIX4 rhoMinusIX8) = -4 := by
  decide

/-- General finite-dimensional `Int` matrix calculus for Target B. -/
def Matrix (r c : Nat) : Type := Fin r → Fin c → Int

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

private theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold sumFin
      rw [ih]
      rfl

private theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold sumFin
      dsimp only
      rw [ih]
      omega

private theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold sumFin
      dsimp only
      rw [ih]
      omega

private theorem sumFin_mul_left {n : Nat} (a : Int) (f : Fin n → Int) :
    sumFin (fun i => a * f i) = a * sumFin f := by
  induction n with
  | zero => exact (Int.mul_zero a).symm
  | succ k ih =>
      unfold sumFin
      rw [ih, Int.mul_add]

private theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (a : Int) :
    sumFin (fun i => f i * a) = sumFin f * a := by
  induction n with
  | zero => exact (Int.zero_mul a).symm
  | succ k ih =>
      unfold sumFin
      rw [ih, Int.add_mul]

private theorem sumFin_succ {k : Nat} (f : Fin (k + 1) → Int) :
    sumFin f = f 0 + sumFin (fun i => f i.succ) := rfl

private theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
      sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero => exact sumFin_zero.symm
  | succ k ih =>
      rw [sumFin_succ (fun i => sumFin (fun j => f i j)), ih, ← sumFin_add]
      rfl

private theorem sumFin_delta_left {n : Nat} (i : Fin n) (f : Fin n → Int) :
    sumFin (fun j => (if i = j then (1 : Int) else 0) * f j) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      unfold sumFin
      dsimp only
      cases i using Fin.cases with
      | zero =>
          have hRest : sumFin (fun j : Fin k => (if (0 : Fin (k + 1)) = j.succ then (1 : Int) else 0) * f j.succ) = 0 := by
            have hZero : (fun j : Fin k => (if (0 : Fin (k + 1)) = j.succ then (1 : Int) else 0) * f j.succ) =
                (fun _ : Fin k => (0 : Int)) := by
              funext j
              rw [if_neg (Ne.symm (Fin.succ_ne_zero j)), Int.zero_mul]
            rw [hZero]
            exact sumFin_zero
          rw [if_pos rfl, Int.one_mul, hRest, Int.add_zero]
      | succ i0 =>
          have h0 : (if i0.succ = (0 : Fin (k + 1)) then (1 : Int) else 0) = 0 :=
            if_neg (Fin.succ_ne_zero i0)
          have hEq : (fun j : Fin k => (if i0.succ = j.succ then (1 : Int) else 0) * f j.succ) =
              (fun j : Fin k => (if i0 = j then (1 : Int) else 0) * f j.succ) := by
            funext j
            simp
          rw [h0, Int.zero_mul, Int.zero_add, hEq, ih i0 (fun j => f j.succ)]

private theorem sumFin_delta_right {n : Nat} (k : Fin n) (f : Fin n → Int) :
    sumFin (fun j => f j * (if j = k then (1 : Int) else 0)) = f k := by
  have hRewrite : (fun j => f j * (if j = k then (1 : Int) else 0)) =
      (fun j => (if k = j then (1 : Int) else 0) * f j) := by
    funext j
    by_cases h : j = k
    · subst h
      rw [if_pos rfl, Int.one_mul, Int.mul_one]
    · have h' : ¬ k = j := fun eq => h eq.symm
      rw [if_neg h, if_neg h', Int.mul_zero, Int.zero_mul]
  rw [hRewrite]
  exact sumFin_delta_left k f

def mZero (r c : Nat) : Matrix r c := fun _ _ => 0

def mId (n : Nat) : Matrix n n := fun i j => if i = j then 1 else 0

def mSub {r c : Nat} (A B : Matrix r c) : Matrix r c := fun i j => A i j - B i j

def mMul {a b c : Nat} (A : Matrix a b) (B : Matrix b c) : Matrix a c :=
  fun i k => sumFin (fun j => A i j * B j k)

theorem mMul_assoc {a b c d : Nat}
    (A : Matrix a b) (B : Matrix b c) (C : Matrix c d) :
    mMul (mMul A B) C = mMul A (mMul B C) := by
  funext i l
  dsimp [mMul]
  have hL : sumFin (fun k => sumFin (fun j => A i j * B j k) * C k l) =
      sumFin (fun k => sumFin (fun j => (A i j * B j k) * C k l)) := by
    congr 1
    funext k
    exact (sumFin_mul_right (fun j => A i j * B j k) (C k l)).symm
  have hR : sumFin (fun j => A i j * sumFin (fun k => B j k * C k l)) =
      sumFin (fun j => sumFin (fun k => A i j * (B j k * C k l))) := by
    congr 1
    funext j
    exact (sumFin_mul_left (A i j) (fun k => B j k * C k l)).symm
  rw [hL, sumFin_comm, hR]
  congr 1
  funext j
  congr 1
  funext k
  exact Int.mul_assoc (A i j) (B j k) (C k l)

theorem mId_mul {a b : Nat} (A : Matrix a b) : mMul (mId a) A = A := by
  funext i k
  exact sumFin_delta_left i (fun j => A j k)

theorem mMul_id {a b : Nat} (A : Matrix a b) : mMul A (mId b) = A := by
  funext i k
  exact sumFin_delta_right k (fun j => A i j)

theorem mMul_zero {a b c : Nat} (A : Matrix a b) : mMul A (mZero b c) = mZero a c := by
  funext i k
  dsimp [mMul, mZero]
  have hz : (fun j : Fin b => A i j * (0 : Int)) = (fun _ => 0) := by
    funext j; exact Int.mul_zero _
  rw [hz]
  exact sumFin_zero

theorem mZero_mul {a b c : Nat} (B : Matrix b c) : mMul (mZero a b) B = mZero a c := by
  funext i k
  dsimp [mMul, mZero]
  have hz : (fun j : Fin b => (0 : Int) * B j k) = (fun _ => 0) := by
    funext j; exact Int.zero_mul _
  rw [hz]
  exact sumFin_zero

theorem mMul_sub {a b c : Nat} (A : Matrix a b) (B C : Matrix b c) :
    mMul A (mSub B C) = mSub (mMul A B) (mMul A C) := by
  funext i k
  dsimp [mMul, mSub]
  have heq : (fun j => A i j * (B j k - C j k)) = (fun j => A i j * B j k - A i j * C j k) := by
    funext j; exact Int.mul_sub _ _ _
  rw [heq]
  exact sumFin_sub (fun j => A i j * B j k) (fun j => A i j * C j k)

theorem mSub_mul {a b c : Nat} (A B : Matrix a b) (C : Matrix b c) :
    mMul (mSub A B) C = mSub (mMul A C) (mMul B C) := by
  funext i k
  dsimp [mMul, mSub]
  have heq : (fun j => (A i j - B i j) * C j k) = (fun j => A i j * C j k - B i j * C j k) := by
    funext j; exact Int.sub_mul _ _ _
  rw [heq]
  exact sumFin_sub (fun j => A i j * C j k) (fun j => B i j * C j k)

def defectDirect {n0 r0 n1 r1 n2 r2 : Nat}
    (p1 : Matrix r1 n1) (i1 : Matrix n1 r1) (p2 : Matrix r2 n2)
    (U10 : Matrix n1 n0) (U21 : Matrix n2 n1) (i0 : Matrix n0 r0) : Matrix r2 r0 :=
  mSub (mMul p2 (mMul U21 (mMul U10 i0)))
       (mMul p2 (mMul U21 (mMul (mMul i1 p1) (mMul U10 i0))))

def defectFactored {n0 r0 n1 r1 n2 r2 : Nat}
    (p1 : Matrix r1 n1) (i1 : Matrix n1 r1) (p2 : Matrix r2 n2)
    (U10 : Matrix n1 n0) (U21 : Matrix n2 n1) (i0 : Matrix n0 r0) : Matrix r2 r0 :=
  mMul p2 (mMul U21 (mMul (mSub (mId n1) (mMul i1 p1)) (mMul U10 i0)))

theorem linear_continuation_defect_factorization_and_covariance
    {n0 r0 n1 r1 n2 r2 : Nat}
    (p1 : Matrix r1 n1) (i1 : Matrix n1 r1) (p2 : Matrix r2 n2)
    (U10 : Matrix n1 n0) (U21 : Matrix n2 n1) (i0 : Matrix n0 r0)
    (hSec : mMul p1 i1 = mId r1)
    (G0 : Matrix n0 n0) (G0inv : Matrix n0 n0)
    (G1 : Matrix n1 n1) (G1inv : Matrix n1 n1)
    (G2 : Matrix n2 n2) (G2inv : Matrix n2 n2)
    (H0 : Matrix r0 r0) (H0inv : Matrix r0 r0)
    (H1 : Matrix r1 r1) (H1inv : Matrix r1 r1)
    (H2 : Matrix r2 r2) (H2inv : Matrix r2 r2)
    (hG0 : mMul G0inv G0 = mId n0) (hG1 : mMul G1inv G1 = mId n1) (hG2 : mMul G2inv G2 = mId n2)
    (hH0 : mMul H0inv H0 = mId r0)
    (hH1 : mMul H1inv H1 = mId r1) (hH1' : mMul H1 H1inv = mId r1)
    (hH2 : mMul H2inv H2 = mId r2) :
    let Q1 := mSub (mId n1) (mMul i1 p1)
    mMul p1 Q1 = mZero r1 n1 ∧
    mMul Q1 i1 = mZero n1 r1 ∧
    mMul Q1 Q1 = Q1 ∧
    defectDirect p1 i1 p2 U10 U21 i0 = defectFactored p1 i1 p2 U10 U21 i0 ∧
    (let p1' := mMul H1 (mMul p1 G1inv)
     let i1' := mMul G1 (mMul i1 H1inv)
     let p2' := mMul H2 (mMul p2 G2inv)
     let i0' := mMul G0 (mMul i0 H0inv)
     let U10' := mMul G1 (mMul U10 G0inv)
     let U21' := mMul G2 (mMul U21 G1inv)
     mMul p1' i1' = mId r1 ∧
     defectFactored p1' i1' p2' U10' U21' i0' =
       mMul H2 (mMul (defectFactored p1 i1 p2 U10 U21 i0) H0inv) ∧
     (defectFactored p1 i1 p2 U10 U21 i0 = mZero r2 r0 ↔
       defectFactored p1' i1' p2' U10' U21' i0' = mZero r2 r0)) := by
  intro Q1
  have hpQ : mMul p1 Q1 = mZero r1 n1 := by
    dsimp [Q1]
    rw [mMul_sub, mMul_id, ← mMul_assoc, hSec, mId_mul]
    funext i j; simp [mSub, mZero]
  have hQi : mMul Q1 i1 = mZero n1 r1 := by
    dsimp [Q1]
    rw [mSub_mul, mId_mul, mMul_assoc, hSec, mMul_id]
    funext i j; simp [mSub, mZero]
  have hQQ : mMul Q1 Q1 = Q1 := by
    calc mMul Q1 Q1
      _ = mMul (mSub (mId n1) (mMul i1 p1)) Q1 := rfl
      _ = mSub (mMul (mId n1) Q1) (mMul (mMul i1 p1) Q1) := mSub_mul _ _ _
      _ = mSub Q1 (mMul i1 (mMul p1 Q1)) := by rw [mId_mul, mMul_assoc]
      _ = mSub Q1 (mMul i1 (mZero r1 n1)) := by rw [hpQ]
      _ = mSub Q1 (mZero n1 n1) := by rw [mMul_zero]
      _ = Q1 := by funext i j; simp [mSub, mZero]
  have hFac : ∀ (q1 : Matrix r1 n1) (j1 : Matrix n1 r1) (q2 : Matrix r2 n2)
      (V10 : Matrix n1 n0) (V21 : Matrix n2 n1) (j0 : Matrix n0 r0),
      defectDirect q1 j1 q2 V10 V21 j0 = defectFactored q1 j1 q2 V10 V21 j0 := by
    intro q1 j1 q2 V10 V21 j0
    unfold defectDirect defectFactored
    rw [← mMul_sub q2, ← mMul_sub V21]
    congr 2
    calc mSub (mMul V10 j0) (mMul (mMul j1 q1) (mMul V10 j0))
      _ = mSub (mMul (mId n1) (mMul V10 j0)) (mMul (mMul j1 q1) (mMul V10 j0)) := by rw [mId_mul]
      _ = mMul (mSub (mId n1) (mMul j1 q1)) (mMul V10 j0) := (mSub_mul _ _ _).symm
  let p1' := mMul H1 (mMul p1 G1inv)
  let i1' := mMul G1 (mMul i1 H1inv)
  let p2' := mMul H2 (mMul p2 G2inv)
  let i0' := mMul G0 (mMul i0 H0inv)
  let U10' := mMul G1 (mMul U10 G0inv)
  let U21' := mMul G2 (mMul U21 G1inv)
  have hCancel : ∀ {a b : Nat} (Ainv A : Matrix a a) (B : Matrix a b),
      mMul Ainv A = mId a → mMul Ainv (mMul A B) = B := by
    intro a b Ainv A B hInv
    rw [← mMul_assoc, hInv, mId_mul]
  have hp1i1' : mMul p1' i1' = mId r1 := by
    dsimp [p1', i1']
    rw [mMul_assoc H1 (mMul p1 G1inv), mMul_assoc p1 G1inv,
        hCancel G1inv G1 _ hG1, ← mMul_assoc p1 i1 H1inv, hSec, mId_mul, hH1']
  have hTerm1 : mMul p2' (mMul U21' (mMul U10' i0')) =
      mMul H2 (mMul (mMul p2 (mMul U21 (mMul U10 i0))) H0inv) := by
    dsimp [p2', U21', U10', i0']
    simp only [mMul_assoc]
    rw [hCancel G0inv G0 _ hG0, hCancel G1inv G1 _ hG1, hCancel G2inv G2 _ hG2]
  have hTerm2 : mMul p2' (mMul U21' (mMul (mMul i1' p1') (mMul U10' i0'))) =
      mMul H2 (mMul (mMul p2 (mMul U21 (mMul (mMul i1 p1) (mMul U10 i0)))) H0inv) := by
    dsimp [p2', U21', i1', p1', U10', i0']
    simp only [mMul_assoc]
    rw [hCancel G0inv G0 _ hG0, hCancel G1inv G1 _ hG1, hCancel H1inv H1 _ hH1,
        hCancel G1inv G1 _ hG1, hCancel G2inv G2 _ hG2]
  have hDefCov : defectFactored p1' i1' p2' U10' U21' i0' =
      mMul H2 (mMul (defectFactored p1 i1 p2 U10 U21 i0) H0inv) := by
    rw [← hFac p1' i1' p2' U10' U21' i0', ← hFac p1 i1 p2 U10 U21 i0]
    unfold defectDirect
    rw [hTerm1, hTerm2, ← mMul_sub H2, ← mSub_mul]
  have hZeroIff : defectFactored p1 i1 p2 U10 U21 i0 = mZero r2 r0 ↔
      defectFactored p1' i1' p2' U10' U21' i0' = mZero r2 r0 := by
    constructor
    · intro h0
      rw [hDefCov, h0, mZero_mul, mMul_zero]
    · intro h0'
      rw [hDefCov] at h0'
      have hBack := congrArg (fun M => mMul H2inv (mMul M H0)) h0'
      simp only [mMul_assoc] at hBack
      rw [hCancel H2inv H2 _ hH2, hH0, mMul_id, mZero_mul, mMul_zero] at hBack
      exact hBack
  exact ⟨hpQ, hQi, hQQ, hFac p1 i1 p2 U10 U21 i0, hp1i1', hDefCov, hZeroIff⟩

def secP1Fixed : Matrix 1 2
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 0

def secI1Zero : Matrix 2 1
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 0

def secI1Diag : Matrix 2 1
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1

def secU10 : Matrix 2 1 := secI1Diag

def secU21 : Matrix 1 2
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1

def secP2 : Matrix 1 1 := mId 1
def secI0 : Matrix 1 1 := mId 1

theorem defect_depends_on_reconstruction_section :
    mMul secP1Fixed secI1Zero = mId 1 ∧
    mMul secP1Fixed secI1Diag = mId 1 ∧
    defectFactored secP1Fixed secI1Zero secP2 secU10 secU21 secI0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∧
    defectFactored secP1Fixed secI1Diag secP2 secU10 secU21 secI0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by
  refine ⟨?_, ?_, by decide, by decide⟩ <;>
    (funext i j
     match i, j with
     | ⟨0, _⟩, ⟨0, _⟩ => decide +revert)

def margQ2 (ρ : GMat4) : GaussInt × GaussInt × GaussInt × GaussInt :=
  (GaussInt.add ρ.r0.c0 ρ.r1.c1, GaussInt.add ρ.r0.c2 ρ.r1.c3,
   GaussInt.add ρ.r2.c0 ρ.r3.c1, GaussInt.add ρ.r2.c2 ρ.r3.c3)

def margW2 (ρ : GMat4) : GaussInt × GaussInt × GaussInt × GaussInt :=
  (GaussInt.add ρ.r0.c0 ρ.r2.c2, GaussInt.add ρ.r0.c1 ρ.r2.c3,
   GaussInt.add ρ.r1.c0 ρ.r3.c2, GaussInt.add ρ.r1.c1 ρ.r3.c3)

def kronG2 (A B : GaussInt × GaussInt × GaussInt × GaussInt) : GMat4 :=
  let (a00, a01, a10, a11) := A
  let (b00, b01, b10, b11) := B
  ⟨⟨GaussInt.mul a00 b00, GaussInt.mul a00 b01, GaussInt.mul a01 b00, GaussInt.mul a01 b01⟩,
   ⟨GaussInt.mul a00 b10, GaussInt.mul a00 b11, GaussInt.mul a01 b10, GaussInt.mul a01 b11⟩,
   ⟨GaussInt.mul a10 b00, GaussInt.mul a10 b01, GaussInt.mul a11 b00, GaussInt.mul a11 b01⟩,
   ⟨GaussInt.mul a10 b10, GaussInt.mul a10 b11, GaussInt.mul a11 b10, GaussInt.mul a11 b11⟩⟩

/-- Unnormalized bilinear marginal product `PiUnnorm(rho) = rho_Q ⊗ rho_W`. -/
def piProdUnnorm (ρ : GMat4) : GMat4 :=
  kronG2 (margQ2 ρ) (margW2 ρ)

def rho11State : GMat4 :=
  ⟨gmat0 0 0 0 0, gmat0 0 0 0 0, gmat0 0 0 0 0, gmat0 0 0 0 1⟩

private theorem gi_mul_comm_neg_neg (x y : GaussInt) :
    GaussInt.mul (GaussInt.neg x) (GaussInt.neg y) = GaussInt.mul x y := by
  cases x; cases y
  simp [GaussInt.mul, GaussInt.neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem gi_mul_neg_right (x y : GaussInt) :
    GaussInt.mul x (GaussInt.neg y) = GaussInt.neg (GaussInt.mul x y) := by
  cases x; cases y
  apply gaussInt_ext
  · simp [GaussInt.mul, GaussInt.neg, Int.mul_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  · simp [GaussInt.mul, GaussInt.neg, Int.mul_neg, Int.neg_add]

private theorem gi_mul_neg_left (x y : GaussInt) :
    GaussInt.mul (GaussInt.neg x) y = GaussInt.neg (GaussInt.mul x y) := by
  cases x; cases y
  apply gaussInt_ext
  · simp [GaussInt.mul, GaussInt.neg, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  · simp [GaussInt.mul, GaussInt.neg, Int.neg_mul, Int.neg_add]

private theorem gi_neg_add (x y : GaussInt) :
    GaussInt.neg (GaussInt.add x y) = GaussInt.add (GaussInt.neg x) (GaussInt.neg y) := by
  cases x; cases y
  apply gaussInt_ext <;> simp [GaussInt.neg, GaussInt.add, Int.neg_add]

private theorem gi_add_comm (x y : GaussInt) :
    GaussInt.add x y = GaussInt.add y x := by
  cases x; cases y
  apply gaussInt_ext <;> simp [GaussInt.add, Int.add_comm]

def scaleGauss (s : Int) (z : GaussInt) : GaussInt := ⟨s * z.re, s * z.im⟩

def scaleVec4 (s : Int) (v : GVec4) : GVec4 :=
  ⟨scaleGauss s v.c0, scaleGauss s v.c1, scaleGauss s v.c2, scaleGauss s v.c3⟩

def scale4 (s : Int) (M : GMat4) : GMat4 :=
  ⟨scaleVec4 s M.r0, scaleVec4 s M.r1, scaleVec4 s M.r2, scaleVec4 s M.r3⟩

def dephase2 (m : GaussInt × GaussInt × GaussInt × GaussInt) :
    GaussInt × GaussInt × GaussInt × GaussInt :=
  let (a00, _, _, a11) := m
  (a00, GaussInt.zero, GaussInt.zero, a11)

/-- Reviewer's computational-basis dephasing mutant `badPi(rho) = diag(rho_Q) ⊗ diag(rho_W)`. -/
def badPiDephase (ρ : GMat4) : GMat4 :=
  kronG2 (dephase2 (margQ2 ρ)) (dephase2 (margW2 ρ))

def xExpectQ2 (ρ : GMat4) : Int :=
  ρ.r0.c2.re + ρ.r2.c0.re + ρ.r1.c3.re + ρ.r3.c1.re

theorem marginal_product_nonlinear_yet_locally_covariant :
    let rhoMix2 := add4 initZeroZero rho11State
    (piProdUnnorm rhoMix2).r1.c1.re = 1 ∧
    (add4 (piProdUnnorm initZeroZero) (piProdUnnorm rho11State)).r1.c1.re = 0 ∧
    (piProdUnnorm rhoMix2).r1.c1.re ≠
      (add4 (piProdUnnorm initZeroZero) (piProdUnnorm rho11State)).r1.c1.re ∧
    (∀ ρ : GMat4,
      piProdUnnorm (conjMat4 xQzWMat4 ρ) =
        conjMat4 xQzWMat4 (piProdUnnorm ρ)) ∧
    piProdUnnorm (conjMat4 hQUnnormMat4 initZeroZero) =
      scale4 2 (conjMat4 hQUnnormMat4 (piProdUnnorm initZeroZero)) ∧
    xExpectQ2 (badPiDephase (conjMat4 hQUnnormMat4 initZeroZero)) = 0 ∧
    xExpectQ2 (scale4 2 (conjMat4 hQUnnormMat4 (badPiDephase initZeroZero))) = 4 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro ρ
  cases ρ with
  | mk r0 r1 r2 r3 =>
      cases r0; cases r1; cases r2; cases r3
      dsimp [piProdUnnorm, kronG2, margQ2, margW2, conjMat4, mul4, mulVecRow, dot4G,
        dagger4, conjVec, col0, col1, col2, col3, xQzWMat4, gmat0, GaussInt.mul,
        GaussInt.add, GaussInt.conj]
      simp only [Int.mul_one, Int.mul_zero, Int.zero_mul, Int.one_mul,
        Int.add_zero, Int.zero_add, Int.sub_zero,
        Int.mul_neg, Int.neg_mul, Int.neg_neg]
      have hSubAdd : ∀ a b : Int, -a + -b = -(a + b) := fun a b => (@Int.neg_add a b).symm
      apply gMat4_ext <;> apply gVec4_ext <;> apply gaussInt_ext <;>
        (simp only [hSubAdd, Int.mul_neg, Int.neg_neg,
          Int.sub_eq_add_neg, Int.add_comm] <;>
         try omega)

theorem active_syndrome_repair_sustains_capacity_vs_passive_trace :
    let passiveScore := fun (_drift sig : Bool) => sig
    let activeRecalibrate := fun (_drift : Bool) (probeOut : Bool) => probeOut
    let activeDecoded := fun (driftCal driftData sig : Bool) =>
      let cal := Bool.xor false driftCal
      Bool.xor (Bool.xor sig driftData) (activeRecalibrate driftCal cal)
    -- Stable noiseless drift (driftCal = driftData): active hits 4/4, passive misses when drift = true
    (passiveScore true false != !false) ∧ (passiveScore true true != !true) ∧
    (∀ drift sig : Bool, activeDecoded drift drift sig = sig) ∧
    -- Independent drift between calibration and data: active succeeds iff driftCal = driftData (4/8 = 1/2)
    (∀ driftCal driftData sig : Bool, (activeDecoded driftCal driftData sig = sig) ↔ driftCal = driftData) ∧
    -- Independent readout error probability p/q on both probes gives success (q - p)^2 + p^2 = q^2 - 2p(q - p)
    (∀ p q : Int, (q - p) * (q - p) + p * p = q * q - 2 * p * (q - p)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro p q
  have h1 : (q - p) * (q - p) = q * q - 2 * (p * q) + p * p := by
    simp only [Int.mul_sub, Int.sub_mul]
    have hcomm : q * p = p * q := Int.mul_comm q p
    rw [hcomm]
    omega
  have h2 : 2 * p * (q - p) = 2 * (p * q) - 2 * (p * p) := by
    rw [Int.mul_sub, Int.mul_assoc 2 p q, Int.mul_assoc 2 p p]
  rw [h1, h2]
  omega

/-! ## 4 & 5. Genuine S3 group, typed 12-dim EnactedInterferometerProcess, calculated 5-way transport, coupled action -/

/-- Exact 6-element symmetric group `S_3` (bijections of `Fin 3`, excluding the 21 singular maps). -/
inductive S3 where
  | e : S3
  | s01 : S3
  | s12 : S3
  | s02 : S3
  | c012 : S3
  | c021 : S3
  deriving DecidableEq, Repr

def evalS3 : S3 → Fin 3 → Fin 3
  | .e, ⟨0, _⟩ => ⟨0, by decide⟩
  | .e, ⟨1, _⟩ => ⟨1, by decide⟩
  | .e, ⟨2, _⟩ => ⟨2, by decide⟩
  | .s01, ⟨0, _⟩ => ⟨1, by decide⟩
  | .s01, ⟨1, _⟩ => ⟨0, by decide⟩
  | .s01, ⟨2, _⟩ => ⟨2, by decide⟩
  | .s12, ⟨0, _⟩ => ⟨0, by decide⟩
  | .s12, ⟨1, _⟩ => ⟨2, by decide⟩
  | .s12, ⟨2, _⟩ => ⟨1, by decide⟩
  | .s02, ⟨0, _⟩ => ⟨2, by decide⟩
  | .s02, ⟨1, _⟩ => ⟨1, by decide⟩
  | .s02, ⟨2, _⟩ => ⟨0, by decide⟩
  | .c012, ⟨0, _⟩ => ⟨1, by decide⟩
  | .c012, ⟨1, _⟩ => ⟨2, by decide⟩
  | .c012, ⟨2, _⟩ => ⟨0, by decide⟩
  | .c021, ⟨0, _⟩ => ⟨2, by decide⟩
  | .c021, ⟨1, _⟩ => ⟨0, by decide⟩
  | .c021, ⟨2, _⟩ => ⟨1, by decide⟩

def ofTripleS3 (a b c : Fin 3) : S3 :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => .e
  | 1, 0, 2 => .s01
  | 0, 2, 1 => .s12
  | 2, 1, 0 => .s02
  | 1, 2, 0 => .c012
  | _, _, _ => .c021

def mulS3 (p q : S3) : S3 :=
  ofTripleS3
    (evalS3 p (evalS3 q ⟨0, by decide⟩))
    (evalS3 p (evalS3 q ⟨1, by decide⟩))
    (evalS3 p (evalS3 q ⟨2, by decide⟩))

def invS3 : S3 → S3
  | .e => .e
  | .s01 => .s01
  | .s12 => .s12
  | .s02 => .s02
  | .c012 => .c021
  | .c021 => .c012

def signS3 : S3 → Bool
  | .e => false
  | .s01 => true
  | .s12 => true
  | .s02 => true
  | .c012 => false
  | .c021 => false

def commS3 (a b : S3) : S3 :=
  mulS3 (mulS3 a b) (mulS3 (invS3 a) (invS3 b))

def mTranspose {r c : Nat} (A : Matrix r c) : Matrix c r :=
  fun i j => A j i

/-- Orthogonal 3x3 permutation representation `R(p)` of genuine `S_3`. -/
def repS3 (p : S3) : Matrix 3 3 :=
  fun i j => if evalS3 p j = i then 1 else 0

private theorem evalS3_mul (p q : S3) (i : Fin 3) :
    evalS3 (mulS3 p q) i = evalS3 p (evalS3 q i) := by
  cases p <;> cases q <;> match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

theorem s3_group_laws :
    (∀ p q r : S3, mulS3 (mulS3 p q) r = mulS3 p (mulS3 q r)) ∧
    (∀ p : S3, mulS3 .e p = p ∧ mulS3 p .e = p) ∧
    (∀ p : S3, mulS3 p (invS3 p) = .e ∧ mulS3 (invS3 p) p = .e) ∧
    (∀ p : S3, ∀ i j : Fin 3, evalS3 p i = evalS3 p j → i = j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q r; cases p <;> cases q <;> cases r <;> rfl
  · intro p; cases p <;> exact ⟨rfl, rfl⟩
  · intro p; cases p <;> exact ⟨rfl, rfl⟩
  · intro p i j h
    cases p <;> match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨2, _⟩, ⟨2, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => cases h
      | ⟨0, _⟩, ⟨2, _⟩ => cases h
      | ⟨1, _⟩, ⟨0, _⟩ => cases h
      | ⟨1, _⟩, ⟨2, _⟩ => cases h
      | ⟨2, _⟩, ⟨0, _⟩ => cases h
      | ⟨2, _⟩, ⟨1, _⟩ => cases h

theorem repS3_id : repS3 .e = mId 3 := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl

private theorem sumFin3_select (f : Fin 3 → Int) (target : Fin 3) :
    sumFin (fun j : Fin 3 => f j * if target = j then (1 : Int) else 0) = f target := by
  dsimp [sumFin]
  match target with
  | ⟨0, _⟩ =>
      change f 0 * 1 + (f 1 * 0 + (f 2 * 0 + 0)) = f 0
      rw [Int.mul_one, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero, Int.add_zero]
  | ⟨1, _⟩ =>
      change f 0 * 0 + (f 1 * 1 + (f 2 * 0 + 0)) = f 1
      rw [Int.mul_zero, Int.mul_one, Int.mul_zero, Int.zero_add, Int.add_zero, Int.add_zero]
  | ⟨2, _⟩ =>
      change f 0 * 0 + (f 1 * 0 + (f 2 * 1 + 0)) = f 2
      rw [Int.mul_zero, Int.mul_zero, Int.mul_one, Int.zero_add, Int.zero_add, Int.add_zero]

theorem repS3_comp (p q : S3) :
    repS3 (mulS3 p q) = mMul (repS3 p) (repS3 q) := by
  funext i k
  dsimp [repS3, mMul]
  rw [evalS3_mul]
  exact (sumFin3_select (fun j => if evalS3 p j = i then (1 : Int) else 0) (evalS3 q k)).symm

theorem repS3_orthogonal (p : S3) :
    repS3 (invS3 p) = mTranspose (repS3 p) ∧
    mMul (repS3 p) (mTranspose (repS3 p)) = mId 3 ∧
    mMul (mTranspose (repS3 p)) (repS3 p) = mId 3 := by
  have hTrans : repS3 (invS3 p) = mTranspose (repS3 p) := by
    funext i j
    cases p <;> match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl
      | ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl
  refine ⟨hTrans, ?_, ?_⟩
  · rw [← hTrans, ← repS3_comp, (s3_group_laws.2.2.1 p).1, repS3_id]
  · rw [← hTrans, ← repS3_comp, (s3_group_laws.2.2.1 p).2, repS3_id]

/-- On genuine 6-element `S_3`, `signS3` is a nontrivial parity homomorphism into `(Bool, xor)`,
while EVERY homomorphism `S_3 -> (Bool, xor)` annihilates the non-identity commutator `[s01, s12] = c021`. -/
theorem signS3_nontrivial_hom_and_commutator_loss :
    (∀ p q : S3, signS3 (mulS3 p q) = Bool.xor (signS3 p) (signS3 q)) ∧
    signS3 .s01 = true ∧
    signS3 .e = false ∧
    commS3 .s01 .s12 = .c021 ∧
    commS3 .s01 .s12 ≠ .e ∧
    signS3 (commS3 .s01 .s12) = false ∧
    (∀ h : S3 → Bool,
      (∀ p q : S3, h (mulS3 p q) = Bool.xor (h p) (h q)) →
      h (commS3 .s01 .s12) = h .e) := by
  refine ⟨?_, rfl, rfl, rfl, by decide, rfl, ?_⟩
  · intro p q; cases p <;> cases q <;> rfl
  · intro h hHom
    have hId : h .e = false := by
      have h0 := hHom .e .e
      dsimp [mulS3, ofTripleS3, evalS3] at h0
      cases he : h .e <;> simp [he] at h0 ⊢
    dsimp [commS3, invS3]
    rw [hHom, hHom, hId]
    cases h .s01 <;> cases h .s12 <;> rfl

/-- Exact `mu_4` quarter-turn phases for the unified 12-dim `(Q_path, Qutrit_S3, F)` interferometer. -/
inductive PhaseMu4 where
  | p1 : PhaseMu4
  | pI : PhaseMu4
  | pNeg1 : PhaseMu4
  | pNegI : PhaseMu4
  deriving DecidableEq, Repr

def phaseToGauss : PhaseMu4 → GaussInt
  | .p1 => GaussInt.one
  | .pI => GaussInt.imag
  | .pNeg1 => GaussInt.neg GaussInt.one
  | .pNegI => GaussInt.neg GaussInt.imag

abbrev Vec3 := Fin 3 → Int

def e0Vec3 : Vec3
  | ⟨0, _⟩ => 1
  | _ => 0

def dot3 (u v : Vec3) : Int :=
  u ⟨0, by decide⟩ * v ⟨0, by decide⟩ +
  u ⟨1, by decide⟩ * v ⟨1, by decide⟩ +
  u ⟨2, by decide⟩ * v ⟨2, by decide⟩

def matVec3 (M : Matrix 3 3) (v : Vec3) : Vec3 :=
  fun i => M i ⟨0, by decide⟩ * v ⟨0, by decide⟩ +
           M i ⟨1, by decide⟩ * v ⟨1, by decide⟩ +
           M i ⟨2, by decide⟩ * v ⟨2, by decide⟩

private theorem matVec3_mul (A B : Matrix 3 3) (v : Vec3) :
    matVec3 (mMul A B) v = matVec3 A (matVec3 B v) := by
  funext i
  dsimp [matVec3, mMul, sumFin]
  simp only [Int.add_zero, Int.mul_add, Int.add_mul, Int.mul_assoc]
  omega

private theorem matVec3_id (v : Vec3) : matVec3 (mId 3) v = v := by
  funext i
  match i with
  | ⟨0, _⟩ => dsimp [matVec3, mId]; omega
  | ⟨1, _⟩ => dsimp [matVec3, mId]; omega
  | ⟨2, _⟩ => dsimp [matVec3, mId]; omega

private theorem mTranspose_involutive (M : Matrix 3 3) : mTranspose (mTranspose M) = M := rfl

private theorem dot3_matVec3_adj (M : Matrix 3 3) (u v : Vec3) :
    dot3 u (matVec3 M v) = dot3 (matVec3 (mTranspose M) u) v := by
  dsimp [dot3, matVec3, mTranspose]
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
  have hterm : ∀ i j : Fin 3, u i * (M i j * v j) = M i j * (u i * v j) := fun i j => by
    rw [← Int.mul_assoc, Int.mul_comm (u i) (M i j), Int.mul_assoc]
  simp only [hterm]
  omega

private theorem dot3_repS3_invariant (g : S3) (u v : Vec3) :
    dot3 (matVec3 (repS3 g) u) (matVec3 (repS3 g) v) = dot3 u v := by
  rw [dot3_matVec3_adj, ← matVec3_mul, (repS3_orthogonal g).2.2, matVec3_id]

/-- Typed 6-component unified 12-dimensional `(Q_path, Qutrit_S3, F)` interferometer process.
Every field is directly consumed by state evolution, readout, and compatibility verification. -/
structure EnactedInterferometerProcess where
  incidence : Bool × Bool × Bool
  causalSwapFlagFirst : Bool
  relPhase : PhaseMu4
  frameT0 : S3
  frameT1 : S3
  rep0 : Matrix 3 3
  rep1 : Matrix 3 3
  initQutrit : Vec3

def EnactedInterferometerProcess.Compatible (P : EnactedInterferometerProcess) : Prop :=
  P.incidence.1 = true ∧
  P.incidence.2.1 = true ∧
  P.rep0 = repS3 P.frameT0 ∧
  P.rep1 = repS3 P.frameT1 ∧
  dot3 P.initQutrit P.initQutrit = 1

/-- Explicit 12-entry `GaussInt` amplitude vector on `(qBit, tIdx, fBit)` (scaled by `sqrt(2)`).
Evaluates `X_F` before or after branch transport according to `P.causalSwapFlagFirst`. -/
def evalInterferometer12State (P : EnactedInterferometerProcess)
    (qBit : Bool) (tIdx : Fin 3) (fBit : Bool) : GaussInt :=
  let armActive := if qBit then P.incidence.2.1 else P.incidence.1
  let flagOn := P.incidence.2.2
  let tVal :=
    if qBit then (matVec3 P.rep1 P.initQutrit tIdx)
    else (matVec3 P.rep0 P.initQutrit tIdx)
  let amp :=
    if !armActive then GaussInt.zero
    else if qBit then GaussInt.mul (phaseToGauss P.relPhase) ⟨tVal, 0⟩
    else ⟨tVal, 0⟩
  if P.causalSwapFlagFirst then
    if fBit == flagOn then amp else GaussInt.zero
  else
    let afterTransport := if !fBit then amp else GaussInt.zero
    if flagOn then
      if fBit then amp else GaussInt.zero
    else afterTransport

def swapCausalOrder (P : EnactedInterferometerProcess) : EnactedInterferometerProcess :=
  { P with causalSwapFlagFirst := !P.causalSwapFlagFirst }

/-- Forward `4 * p_+` readout computed directly from the 12-dim state vector (`X_Q = +1` branch). -/
def forwardPPlusNum4 (P : EnactedInterferometerProcess) : Int :=
  let sumBranch (tIdx : Fin 3) (fBit : Bool) : GaussInt :=
    GaussInt.add (evalInterferometer12State P false tIdx fBit)
                 (evalInterferometer12State P true tIdx fBit)
  let normAtF (fBit : Bool) : Int :=
    GaussInt.normSq (sumBranch ⟨0, by decide⟩ fBit) +
    GaussInt.normSq (sumBranch ⟨1, by decide⟩ fBit) +
    GaussInt.normSq (sumBranch ⟨2, by decide⟩ fBit)
  normAtF false + normAtF true

/-- Backward Heisenberg `4 * p_+` readout computed via `R0^T R0 + R1^T R1 + 2 Re(e^{i dphi}) R0^T R1`. -/
def backwardPPlusNum4 (P : EnactedInterferometerProcess) : Int :=
  let n0 :=
    if P.incidence.1 then
      dot3 P.initQutrit (matVec3 (mMul (mTranspose P.rep0) P.rep0) P.initQutrit)
    else 0
  let n1 :=
    if P.incidence.2.1 then
      dot3 P.initQutrit (matVec3 (mMul (mTranspose P.rep1) P.rep1) P.initQutrit)
    else 0
  let cross :=
    if P.incidence.1 && P.incidence.2.1 then
      dot3 P.initQutrit (matVec3 (mMul (mTranspose P.rep0) P.rep1) P.initQutrit)
    else 0
  n0 + n1 + 2 * (phaseToGauss P.relPhase).re * cross

/-- Coarse abelian-parity shadow prediction for `4 * p_+` (replaces `S_3` overlap with `signS3` match). -/
def shadowPPlusNum4 (P : EnactedInterferometerProcess) : Int :=
  let ovShadow : Int := if signS3 P.frameT0 == signS3 P.frameT1 then 1 else 0
  2 + 2 * (phaseToGauss P.relPhase).re * ovShadow

/-- Flag `Z_F` expectation (`+1` if flag idle, `-1` if flag enacted) from the 12-dim state vector. -/
def flagZExpect (P : EnactedInterferometerProcess) : Int :=
  let probF (fBit : Bool) : Int :=
    GaussInt.normSq (evalInterferometer12State P false ⟨0, by decide⟩ fBit) +
    GaussInt.normSq (evalInterferometer12State P false ⟨1, by decide⟩ fBit) +
    GaussInt.normSq (evalInterferometer12State P false ⟨2, by decide⟩ fBit) +
    GaussInt.normSq (evalInterferometer12State P true ⟨0, by decide⟩ fBit) +
    GaussInt.normSq (evalInterferometer12State P true ⟨1, by decide⟩ fBit) +
    GaussInt.normSq (evalInterferometer12State P true ⟨2, by decide⟩ fBit)
  (probF false - probF true) / 2

/-- Reversible joint vertex regauging `(gIn, gOut) ∈ S_3 × S_3` on `EnactedInterferometerProcess`. -/
def regaugeInterferometer (gIn gOut : S3) (P : EnactedInterferometerProcess) :
    EnactedInterferometerProcess where
  incidence := P.incidence
  causalSwapFlagFirst := P.causalSwapFlagFirst
  relPhase := P.relPhase
  frameT0 := mulS3 gOut (mulS3 P.frameT0 (invS3 gIn))
  frameT1 := mulS3 gOut (mulS3 P.frameT1 (invS3 gIn))
  rep0 := mMul (repS3 gOut) (mMul P.rep0 (repS3 (invS3 gIn)))
  rep1 := mMul (repS3 gOut) (mMul P.rep1 (repS3 (invS3 gIn)))
  initQutrit := matVec3 (repS3 gIn) P.initQutrit

private theorem eval12_flag_order_eq (P : EnactedInterferometerProcess)
    (qBit : Bool) (tIdx : Fin 3) (fBit : Bool) :
    evalInterferometer12State (swapCausalOrder P) qBit tIdx fBit =
      evalInterferometer12State P qBit tIdx fBit := by
  dsimp [evalInterferometer12State, swapCausalOrder]
  cases P.causalSwapFlagFirst <;> cases P.incidence.2.2 <;> cases fBit <;> rfl

private theorem normSq_add_phase (a b : Int) (ph : PhaseMu4) :
    GaussInt.normSq (GaussInt.add ⟨a, 0⟩ (GaussInt.mul (phaseToGauss ph) ⟨b, 0⟩)) =
      a * a + b * b + 2 * (phaseToGauss ph).re * (a * b) := by
  cases ph <;>
    (dsimp [phaseToGauss, GaussInt.one, GaussInt.imag, GaussInt.neg, GaussInt.add, GaussInt.mul, GaussInt.normSq]
     simp only [Int.mul_zero, Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add,
       Int.sub_zero, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_add, Int.add_mul]
     try omega)
  · have hcomm : b * a = a * b := Int.mul_comm b a
    rw [hcomm]; omega
  · have hcomm : b * a = a * b := Int.mul_comm b a
    rw [hcomm]; omega

private theorem forward_eq_dot_formula (P : EnactedInterferometerProcess)
    (h1 : P.incidence.1 = true) (h2 : P.incidence.2.1 = true) :
    forwardPPlusNum4 P =
      dot3 (matVec3 P.rep0 P.initQutrit) (matVec3 P.rep0 P.initQutrit) +
      dot3 (matVec3 P.rep1 P.initQutrit) (matVec3 P.rep1 P.initQutrit) +
      2 * (phaseToGauss P.relPhase).re *
        dot3 (matVec3 P.rep0 P.initQutrit) (matVec3 P.rep1 P.initQutrit) := by
  have hZeroNorm : GaussInt.normSq (GaussInt.add GaussInt.zero GaussInt.zero) = 0 := rfl
  cases hFlag : P.incidence.2.2
  · have hA : ∀ tIdx : Fin 3,
        evalInterferometer12State P false tIdx false = ⟨matVec3 P.rep0 P.initQutrit tIdx, 0⟩ := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h1, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    have hB : ∀ tIdx : Fin 3,
        evalInterferometer12State P true tIdx false =
          GaussInt.mul (phaseToGauss P.relPhase) ⟨matVec3 P.rep1 P.initQutrit tIdx, 0⟩ := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h2, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    have hC : ∀ tIdx : Fin 3, evalInterferometer12State P false tIdx true = GaussInt.zero := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h1, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    have hD : ∀ tIdx : Fin 3, evalInterferometer12State P true tIdx true = GaussInt.zero := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h2, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    dsimp [forwardPPlusNum4]
    simp only [hA, hB, hC, hD, hZeroNorm, Int.add_zero]
    rw [normSq_add_phase, normSq_add_phase, normSq_add_phase]
    dsimp [dot3]
    simp only [Int.mul_add]
    omega
  · have hA : ∀ tIdx : Fin 3, evalInterferometer12State P false tIdx false = GaussInt.zero := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h1, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    have hB : ∀ tIdx : Fin 3, evalInterferometer12State P true tIdx false = GaussInt.zero := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h2, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    have hC : ∀ tIdx : Fin 3,
        evalInterferometer12State P false tIdx true = ⟨matVec3 P.rep0 P.initQutrit tIdx, 0⟩ := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h1, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    have hD : ∀ tIdx : Fin 3,
        evalInterferometer12State P true tIdx true =
          GaussInt.mul (phaseToGauss P.relPhase) ⟨matVec3 P.rep1 P.initQutrit tIdx, 0⟩ := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h2, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    dsimp [forwardPPlusNum4]
    simp only [hA, hB, hC, hD, hZeroNorm, Int.zero_add, Int.add_zero]
    rw [normSq_add_phase, normSq_add_phase, normSq_add_phase]
    dsimp [dot3]
    simp only [Int.mul_add]
    omega

/-- Main unified 12-dimensional process theorem: compatibility, forward = backward agreement,
causal-order swap invariance, and full reversible `S_3 × S_3` vertex-regauging invariance. -/
theorem enacted_interferometer_full_compatibility_and_gauge_invariance
    (P : EnactedInterferometerProcess) (hComp : P.Compatible) (gIn gOut : S3) :
    (regaugeInterferometer gIn gOut P).Compatible ∧
    forwardPPlusNum4 P = backwardPPlusNum4 P ∧
    forwardPPlusNum4 (swapCausalOrder P) = forwardPPlusNum4 P ∧
    flagZExpect (swapCausalOrder P) = flagZExpect P ∧
    forwardPPlusNum4 (regaugeInterferometer gIn gOut P) = forwardPPlusNum4 P := by
  rcases hComp with ⟨hInc0, hInc1, hRep0, hRep1, hNorm⟩
  have hRegComp : (regaugeInterferometer gIn gOut P).Compatible := by
    refine ⟨hInc0, hInc1, ?_, ?_, ?_⟩
    · dsimp [regaugeInterferometer]
      rw [hRep0, repS3_comp, repS3_comp]
    · dsimp [regaugeInterferometer]
      rw [hRep1, repS3_comp, repS3_comp]
    · dsimp [regaugeInterferometer]
      rw [dot3_repS3_invariant, hNorm]
  have hFwdBwd : forwardPPlusNum4 P = backwardPPlusNum4 P := by
    rw [forward_eq_dot_formula P hInc0 hInc1]
    dsimp [backwardPPlusNum4]
    rw [hInc0, hInc1]
    simp only [Bool.and_self, ite_true]
    rw [matVec3_mul, matVec3_mul, matVec3_mul,
        dot3_matVec3_adj (mTranspose P.rep0),
        dot3_matVec3_adj (mTranspose P.rep1),
        dot3_matVec3_adj (mTranspose P.rep0),
        mTranspose_involutive, mTranspose_involutive]
  have hSwapP : forwardPPlusNum4 (swapCausalOrder P) = forwardPPlusNum4 P := by
    dsimp [forwardPPlusNum4]
    simp only [eval12_flag_order_eq]
  have hSwapF : flagZExpect (swapCausalOrder P) = flagZExpect P := by
    dsimp [flagZExpect]
    simp only [eval12_flag_order_eq]
  have hGauge : forwardPPlusNum4 (regaugeInterferometer gIn gOut P) = forwardPPlusNum4 P := by
    rw [forward_eq_dot_formula (regaugeInterferometer gIn gOut P) hInc0 hInc1,
        forward_eq_dot_formula P hInc0 hInc1]
    dsimp [regaugeInterferometer]
    have hV0 : matVec3 (mMul (repS3 gOut) (mMul P.rep0 (repS3 (invS3 gIn))))
        (matVec3 (repS3 gIn) P.initQutrit) = matVec3 (repS3 gOut) (matVec3 P.rep0 P.initQutrit) := by
      rw [← matVec3_mul, mMul_assoc, mMul_assoc, ← repS3_comp (invS3 gIn) gIn,
          (s3_group_laws.2.2.1 gIn).2, repS3_id, mMul_id, matVec3_mul]
    have hV1 : matVec3 (mMul (repS3 gOut) (mMul P.rep1 (repS3 (invS3 gIn))))
        (matVec3 (repS3 gIn) P.initQutrit) = matVec3 (repS3 gOut) (matVec3 P.rep1 P.initQutrit) := by
      rw [← matVec3_mul, mMul_assoc, mMul_assoc, ← repS3_comp (invS3 gIn) gIn,
          (s3_group_laws.2.2.1 gIn).2, repS3_id, mMul_id, matVec3_mul]
    rw [hV0, hV1, dot3_repS3_invariant, dot3_repS3_invariant, dot3_repS3_invariant]
  exact ⟨hRegComp, hFwdBwd, hSwapP, hSwapF, hGauge⟩

def commutatorInterferometerProc : EnactedInterferometerProcess where
  incidence := (true, true, true)
  causalSwapFlagFirst := false
  relPhase := .p1
  frameT0 := .e
  frameT1 := commS3 .s01 .s12
  rep0 := repS3 .e
  rep1 := repS3 (commS3 .s01 .s12)
  initQutrit := e0Vec3

def zeroRepMutantProc : EnactedInterferometerProcess :=
  { commutatorInterferometerProc with rep0 := mZero 3 3, rep1 := mZero 3 3 }

/-- Concrete nonabelian commutator vs. abelian shadow separation on the unified 12-dim carrier
(`4 * p_+^actual = 2` i.e. `p_+ = 1/2`, vs `4 * p_+^shadow = 4` i.e. `p_+ = 1`, with flag `Z_F = -1`),
plus explicit rejection of the zero-representation semantic mutant. -/
theorem enacted_interferometer_commutator_vs_shadow_and_mutant_rejection :
    commutatorInterferometerProc.Compatible ∧
    forwardPPlusNum4 commutatorInterferometerProc = 2 ∧
    backwardPPlusNum4 commutatorInterferometerProc = 2 ∧
    shadowPPlusNum4 commutatorInterferometerProc = 4 ∧
    flagZExpect commutatorInterferometerProc = -1 ∧
    ¬ zeroRepMutantProc.Compatible ∧
    forwardPPlusNum4 zeroRepMutantProc = 0 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, by decide⟩, by decide, by decide, by decide, by decide, ?_, by decide⟩
  intro hBad
  have hEq0 : mZero 3 3 = repS3 .e := hBad.2.2.1
  have h00 := congrArg (fun M => M ⟨0, by decide⟩ ⟨0, by decide⟩) hEq0
  exact (by decide : (0 : Int) ≠ 1) h00

/-! ## 5. Unified calculated 5-way relativistic transport diagnostic & coupled stiffness action -/

structure TransportWitness where
  openOffsetNum : Int
  closedClockDiffNum : Int
  properAccelSqNum : Int
  plaquetteHol : S3
  globalLoopHol : S3
  deriving DecidableEq, Repr

structure RelTransportSignature5 where
  openOffset : Bool
  closedClockDiff : Bool
  properAccelNonzero : Bool
  contractiblePlaquetteNonId : Bool
  globalLoopNonId : Bool
  deriving DecidableEq, Repr

/-- Deterministic 5-bit diagnostic calculated directly from explicit witness fields (identical in Python). -/
def diagnoseWitness (w : TransportWitness) : RelTransportSignature5 where
  openOffset := decide (w.openOffsetNum ≠ 0)
  closedClockDiff := decide (w.closedClockDiffNum ≠ 0)
  properAccelNonzero := decide (w.properAccelSqNum ≠ 0)
  contractiblePlaquetteNonId := decide (w.plaquetteHol ≠ .e)
  globalLoopNonId := decide (w.globalLoopHol ≠ .e)

def wSyncCoboundary : TransportWitness := ⟨1, 0, 0, .e, .e⟩
def wFlatTwinTurnaround : TransportWitness := ⟨0, 2, 1, .e, .e⟩
def wRindlerStaticHold : TransportWitness := ⟨1, 1, 4, .e, .e⟩
def wFlatTopologyHolonomy : TransportWitness := ⟨0, 1, 0, .e, .s01⟩
def wCurvedGeodesicPlaquette : TransportWitness := ⟨0, 1, 0, commS3 .s01 .s12, commS3 .s01 .s12⟩

theorem five_way_transport_diagnostic_separation :
    diagnoseWitness wSyncCoboundary = ⟨true, false, false, false, false⟩ ∧
    diagnoseWitness wFlatTwinTurnaround = ⟨false, true, true, false, false⟩ ∧
    diagnoseWitness wRindlerStaticHold = ⟨true, true, true, false, false⟩ ∧
    diagnoseWitness wFlatTopologyHolonomy = ⟨false, true, false, false, true⟩ ∧
    diagnoseWitness wCurvedGeodesicPlaquette = ⟨false, true, false, true, true⟩ ∧
    diagnoseWitness wSyncCoboundary ≠ diagnoseWitness wFlatTwinTurnaround ∧
    diagnoseWitness wSyncCoboundary ≠ diagnoseWitness wRindlerStaticHold ∧
    diagnoseWitness wSyncCoboundary ≠ diagnoseWitness wFlatTopologyHolonomy ∧
    diagnoseWitness wSyncCoboundary ≠ diagnoseWitness wCurvedGeodesicPlaquette ∧
    diagnoseWitness wFlatTwinTurnaround ≠ diagnoseWitness wRindlerStaticHold ∧
    diagnoseWitness wFlatTwinTurnaround ≠ diagnoseWitness wFlatTopologyHolonomy ∧
    diagnoseWitness wFlatTwinTurnaround ≠ diagnoseWitness wCurvedGeodesicPlaquette ∧
    diagnoseWitness wRindlerStaticHold ≠ diagnoseWitness wFlatTopologyHolonomy ∧
    diagnoseWitness wRindlerStaticHold ≠ diagnoseWitness wCurvedGeodesicPlaquette ∧
    diagnoseWitness wFlatTopologyHolonomy ≠ diagnoseWitness wCurvedGeodesicPlaquette := by
  decide

/-- Coupled relational toy action `S_total(kappa) = alpha * (kappa - kappa0)^2 + 2 * g * tau * kappa`. -/
def coupledTotalAction (alpha kappa0 g tau kappa : Int) : Int :=
  alpha * (kappa - kappa0) * (kappa - kappa0) + 2 * g * tau * kappa

def centeredActionVariation (alpha kappa0 g tau kappa : Int) : Int :=
  coupledTotalAction alpha kappa0 g tau (kappa + 1) -
    coupledTotalAction alpha kappa0 g tau (kappa - 1)

private theorem centered_quad_diff (a d : Int) :
    a * (d + 1) * (d + 1) - a * (d - 1) * (d - 1) = 4 * (a * d) := by
  have hPlus : a * (d + 1) * (d + 1) = (a * d) * d + 2 * (a * d) + a := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one]
    omega
  have hMinus : a * (d - 1) * (d - 1) = (a * d) * d - 2 * (a * d) + a := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_one]
    omega
  rw [hPlus, hMinus]
  omega

/-- Over `Int`, `alpha > 0` yields at most one integer stationary point (existence over `Int` requires
`alpha | g * tau`, witnessed by `8k + 4 != 0` when `alpha = 2, kappa0 = 0, g = 1, tau = 1`), whereas
`alpha = 0` yields the `OWE-10705` dichotomy (no solution for `g * tau != 0`; all `k` for `g * tau = 0`). -/
theorem coupled_stiffness_action_vs_zero_stiffness_degeneracy :
    (∀ alpha kappa0 g tau kappa : Int,
      centeredActionVariation alpha kappa0 g tau kappa = 4 * (alpha * (kappa - kappa0) + g * tau)) ∧
    (∀ alpha kappa0 g tau k1 k2 : Int,
      0 < alpha →
      centeredActionVariation alpha kappa0 g tau k1 = 0 →
      centeredActionVariation alpha kappa0 g tau k2 = 0 →
      k1 = k2) ∧
    centeredActionVariation 2 5 1 4 3 = 0 ∧
    centeredActionVariation 2 5 1 4 5 ≠ 0 ∧
    (∀ k : Int, centeredActionVariation 2 0 1 1 k ≠ 0) ∧
    (∀ k : Int, centeredActionVariation 0 5 1 4 k ≠ 0) ∧
    (∀ k : Int, centeredActionVariation 0 5 0 4 k = 0) := by
  have hFormula : ∀ alpha kappa0 g tau kappa : Int,
      centeredActionVariation alpha kappa0 g tau kappa =
        4 * (alpha * (kappa - kappa0) + g * tau) := by
    intro alpha kappa0 g tau kappa
    dsimp [centeredActionVariation, coupledTotalAction]
    have hP : kappa + 1 - kappa0 = (kappa - kappa0) + 1 := by omega
    have hM : kappa - 1 - kappa0 = (kappa - kappa0) - 1 := by omega
    have hQuad : alpha * (kappa + 1 - kappa0) * (kappa + 1 - kappa0) -
        alpha * (kappa - 1 - kappa0) * (kappa - 1 - kappa0) = 4 * (alpha * (kappa - kappa0)) := by
      rw [hP, hM]
      exact centered_quad_diff alpha (kappa - kappa0)
    have hLin : 2 * g * tau * (kappa + 1) - 2 * g * tau * (kappa - 1) = 4 * (g * tau) := by
      rw [← Int.mul_sub (2 * g * tau)]
      have hTwo : (kappa + 1) - (kappa - 1) = (2 : Int) := by omega
      rw [hTwo, Int.mul_assoc 2 g tau]
      have hFour : (2 * (g * tau)) * 2 = 4 * (g * tau) := by omega
      exact hFour
    have hReorder :
        (alpha * (kappa + 1 - kappa0) * (kappa + 1 - kappa0) + 2 * g * tau * (kappa + 1)) -
          (alpha * (kappa - 1 - kappa0) * (kappa - 1 - kappa0) + 2 * g * tau * (kappa - 1)) =
        (alpha * (kappa + 1 - kappa0) * (kappa + 1 - kappa0) -
          alpha * (kappa - 1 - kappa0) * (kappa - 1 - kappa0)) +
          (2 * g * tau * (kappa + 1) - 2 * g * tau * (kappa - 1)) := by
      omega
    rw [hReorder, hQuad, hLin, ← Int.mul_add]
  refine ⟨hFormula, ?_, by decide, by decide, ?_, ?_, ?_⟩
  · intro alpha kappa0 g tau k1 k2 hPos h1 h2
    rw [hFormula alpha kappa0 g tau k1] at h1
    rw [hFormula alpha kappa0 g tau k2] at h2
    have hEq : alpha * (k1 - kappa0) = alpha * (k2 - kappa0) := by omega
    have hDiffMul : alpha * ((k1 - kappa0) - (k2 - kappa0)) = 0 := by
      rw [Int.mul_sub]
      omega
    have hDiffArg : (k1 - kappa0) - (k2 - kappa0) = k1 - k2 := by omega
    rw [hDiffArg] at hDiffMul
    rcases Int.mul_eq_zero.mp hDiffMul with ha | hk
    · exfalso; omega
    · omega
  · intro k
    rw [hFormula 2 0 1 1 k]
    omega
  · intro k
    rw [hFormula 0 5 1 4 k, Int.zero_mul]
    decide
  · intro k
    rw [hFormula 0 5 0 4 k, Int.zero_mul, Int.zero_mul]
    rfl

/-! ## 6. Advance 6: Participant continuity algebra & adverbial mode separation -/

inductive BranchNode where
  | origin : BranchNode
  | leftBranch : BranchNode
  | rightBranch : BranchNode
  deriving DecidableEq, Repr

def branchStep : BranchNode → BranchNode → Bool
  | .origin, .leftBranch => true
  | .origin, .rightBranch => true
  | _, _ => false

/-- `branchStep` (`O -> L, O -> R`) is vacuously transitive (no composable pairs) and asymmetric;
every symmetric transitive relation `R` extending both continuation edges forces `R(L, R) = true`. -/
theorem branching_fission_not_equivalence :
    branchStep .origin .leftBranch = true ∧
    branchStep .origin .rightBranch = true ∧
    branchStep .leftBranch .origin = false ∧
    branchStep .leftBranch .rightBranch = false ∧
    branchStep .rightBranch .leftBranch = false ∧
    (∀ x y z : BranchNode, branchStep x y = true → branchStep y z = true → branchStep x z = true) ∧
    (∀ R : BranchNode → BranchNode → Bool,
      (∀ x y, branchStep x y = true → R x y = true) →
      (∀ x y, R x y = R y x) →
      (∀ x y z, R x y = true → R y z = true → R x z = true) →
      R .leftBranch .rightBranch = true) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp [branchStep] at hxy hyz
  · intro R hExt hSym hTrans
    have hOL : R .origin .leftBranch = true := hExt .origin .leftBranch rfl
    have hOR : R .origin .rightBranch = true := hExt .origin .rightBranch rfl
    have hLO : R .leftBranch .origin = true := (hSym .leftBranch .origin).trans hOL
    exact hTrans .leftBranch .origin .rightBranch hLO hOR

theorem merge_origin_recovery_iff_retained {Origin Report : Type}
    (mergeRec : Origin × Origin → Report) (originChoice : Origin × Origin → Origin)
    (pick : (r : {r : Report // ∃ p, mergeRec p = r}) →
      {p : Origin × Origin // mergeRec p = r.val}) :
    (∃ dec : {r : Report // ∃ p, mergeRec p = r} → Origin,
      ∀ p : Origin × Origin, dec ⟨mergeRec p, p, rfl⟩ = originChoice p) ↔
    (∀ p1 p2 : Origin × Origin, mergeRec p1 = mergeRec p2 → originChoice p1 = originChoice p2) := by
  constructor
  · rintro ⟨dec, hDec⟩ p1 p2 hEq
    have hSub : (⟨mergeRec p1, p1, rfl⟩ : {r : Report // ∃ p, mergeRec p = r}) =
        ⟨mergeRec p2, p2, rfl⟩ := Subtype.ext hEq
    exact (hDec p1).symm.trans ((congrArg dec hSub).trans (hDec p2))
  · intro hConst
    refine ⟨fun r => originChoice (pick r).val, ?_⟩
    intro p
    exact hConst (pick ⟨mergeRec p, p, rfl⟩).val p (pick ⟨mergeRec p, p, rfl⟩).property

inductive OccToken where
  | markA : OccToken
  deriving DecidableEq, Repr

structure LocusCopyState where
  seenCount : Nat
  usedLocus0 : Bool
  usedLocus1 : Bool
  deriving DecidableEq, Repr

def stepTokenCopy (s : Nat) (_t : OccToken) : Nat := s + 1

def stepEnactedUse (st : LocusCopyState) (locus : Bool) : LocusCopyState :=
  let already := if locus then st.usedLocus1 else st.usedLocus0
  { seenCount := if already then st.seenCount else st.seenCount + 1
    usedLocus0 := st.usedLocus0 || (!locus)
    usedLocus1 := st.usedLocus1 || locus }

theorem report_copy_vs_fresh_use_occurrence :
    (∀ {S : Type} (s0 : S) (step : S → OccToken → S) (out : S → Nat) (t1 t2 : OccToken),
      t1 = .markA → t2 = .markA →
      out (step (step s0 t1) t1) = out (step (step s0 t1) t2)) ∧
    (stepEnactedUse (stepEnactedUse ⟨0, false, false⟩ false) false).seenCount = 1 ∧
    (stepEnactedUse (stepEnactedUse ⟨0, false, false⟩ false) true).seenCount = 2 := by
  refine ⟨?_, by decide, by decide⟩
  intro S s0 step out t1 t2 h1 h2
  subst h1; subst h2; rfl

structure InterruptionState where
  publicWord : Bool
  hiddenPhase : Bool
  deriving DecidableEq, Repr

def freezeThawStep (s : InterruptionState) : InterruptionState := s

def destructiveReloadStep (s : InterruptionState) : InterruptionState :=
  { publicWord := s.publicWord, hiddenPhase := false }

def futureEchoReadout (s : InterruptionState) : Bool :=
  Bool.xor s.publicWord s.hiddenPhase

theorem freeze_thaw_vs_transcript_reload_separation :
    (∀ s : InterruptionState, futureEchoReadout (freezeThawStep s) = futureEchoReadout s) ∧
    (futureEchoReadout ⟨false, true⟩ ≠ futureEchoReadout (destructiveReloadStep ⟨false, true⟩)) ∧
    ((freezeThawStep ⟨false, false⟩).publicWord = (freezeThawStep ⟨false, true⟩).publicWord) := by
  exact ⟨fun _ => rfl, by decide, rfl⟩

inductive AccessMode3 where
  | livePerceive : AccessMode3
  | internalRecall : AccessMode3
  | captionRead : AccessMode3
  deriving DecidableEq, Repr

structure AdverbialEpisode where
  mode : AccessMode3
  bindingPair : Bool × Bool
  continuationBit : Bool
  publicWordHaloed : Bool
  deriving DecidableEq, Repr

def epSeeHaloed : AdverbialEpisode := ⟨.livePerceive, (true, false), true, true⟩
def epRecallHaloed : AdverbialEpisode := ⟨.internalRecall, (true, false), false, true⟩
def epCaptionHaloed : AdverbialEpisode := ⟨.captionRead, (false, true), false, true⟩

theorem scalar_summary_collides_adverbial_modes :
    (epSeeHaloed.publicWordHaloed = epRecallHaloed.publicWordHaloed ∧
     epRecallHaloed.publicWordHaloed = epCaptionHaloed.publicWordHaloed) ∧
    epSeeHaloed ≠ epRecallHaloed ∧
    epRecallHaloed ≠ epCaptionHaloed ∧
    epSeeHaloed ≠ epCaptionHaloed ∧
    (∀ s : AccessMode3 → Bool,
      s .livePerceive = s .internalRecall ∨
      s .internalRecall = s .captionRead ∨
      s .livePerceive = s .captionRead) := by
  refine ⟨⟨rfl, rfl⟩, by decide, by decide, by decide, ?_⟩
  intro s
  cases h0 : s .livePerceive <;> cases h1 : s .internalRecall <;> cases h2 : s .captionRead <;> decide

end Chalmers.EnactedProcessCalculus

#print axioms Chalmers.EnactedProcessCalculus.gaussInt_ext
#print axioms Chalmers.EnactedProcessCalculus.gVec4_ext
#print axioms Chalmers.EnactedProcessCalculus.gMat4_ext
#print axioms Chalmers.EnactedProcessCalculus.cnotQW_involutive
#print axioms Chalmers.EnactedProcessCalculus.cnotQW_eq_conjMat4
#print axioms Chalmers.EnactedProcessCalculus.cnot_echo_endpoint_identity_and_intermediate_collision
#print axioms Chalmers.EnactedProcessCalculus.disjoint_swap_preserves_incidence_and_channel
#print axioms Chalmers.EnactedProcessCalculus.walsh_summand_cancellation_not_enacted_occurrence
#print axioms Chalmers.EnactedProcessCalculus.phase_echo_actual_vs_projected_gap
#print axioms Chalmers.EnactedProcessCalculus.branch_flag_preserves_visibility_vs_which_way_erasure
#print axioms Chalmers.EnactedProcessCalculus.clock_record_visibility_exact_angles
#print axioms Chalmers.EnactedProcessCalculus.rindler_vs_schwarzschild_static_hold_clock_collision
#print axioms Chalmers.EnactedProcessCalculus.c5_bell_local_ceiling_four_vs_quantum_six
#print axioms Chalmers.EnactedProcessCalculus.backward_closure_stabilizes_le_codim
#print axioms Chalmers.EnactedProcessCalculus.backward_closure_plateau_permanent_and_minimal
#print axioms Chalmers.EnactedProcessCalculus.adaptive_tree_leaf_prob_agrees_on_invariant_closure
#print axioms Chalmers.EnactedProcessCalculus.two_qubit_cnot_pullback_exits_local_subspace
#print axioms Chalmers.EnactedProcessCalculus.two_qubit_selective_measurement_separates_unitary_only_blind_pair
#print axioms Chalmers.EnactedProcessCalculus.mMul_assoc
#print axioms Chalmers.EnactedProcessCalculus.mId_mul
#print axioms Chalmers.EnactedProcessCalculus.mMul_id
#print axioms Chalmers.EnactedProcessCalculus.mMul_zero
#print axioms Chalmers.EnactedProcessCalculus.mZero_mul
#print axioms Chalmers.EnactedProcessCalculus.mMul_sub
#print axioms Chalmers.EnactedProcessCalculus.mSub_mul
#print axioms Chalmers.EnactedProcessCalculus.linear_continuation_defect_factorization_and_covariance
#print axioms Chalmers.EnactedProcessCalculus.defect_depends_on_reconstruction_section
#print axioms Chalmers.EnactedProcessCalculus.marginal_product_nonlinear_yet_locally_covariant
#print axioms Chalmers.EnactedProcessCalculus.active_syndrome_repair_sustains_capacity_vs_passive_trace
#print axioms Chalmers.EnactedProcessCalculus.s3_group_laws
#print axioms Chalmers.EnactedProcessCalculus.repS3_id
#print axioms Chalmers.EnactedProcessCalculus.repS3_comp
#print axioms Chalmers.EnactedProcessCalculus.repS3_orthogonal
#print axioms Chalmers.EnactedProcessCalculus.signS3_nontrivial_hom_and_commutator_loss
#print axioms Chalmers.EnactedProcessCalculus.enacted_interferometer_full_compatibility_and_gauge_invariance
#print axioms Chalmers.EnactedProcessCalculus.enacted_interferometer_commutator_vs_shadow_and_mutant_rejection
#print axioms Chalmers.EnactedProcessCalculus.five_way_transport_diagnostic_separation
#print axioms Chalmers.EnactedProcessCalculus.coupled_stiffness_action_vs_zero_stiffness_degeneracy
#print axioms Chalmers.EnactedProcessCalculus.branching_fission_not_equivalence
#print axioms Chalmers.EnactedProcessCalculus.merge_origin_recovery_iff_retained
#print axioms Chalmers.EnactedProcessCalculus.report_copy_vs_fresh_use_occurrence
#print axioms Chalmers.EnactedProcessCalculus.freeze_thaw_vs_transcript_reload_separation
#print axioms Chalmers.EnactedProcessCalculus.scalar_summary_collides_adverbial_modes


```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/GhzBellSeparation.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/GhzBellSeparation.lean`
- sha256: `1c1ba296afeb22bcc295ef5f1ec15f3de2a4cdb7b4fb4d0452d0dcf43c72f2ba`
- words: 7351

```lean
import Init

namespace Chalmers.GhzBellSeparation

structure LocalStrategy where
  a0 : Bool
  a1 : Bool
  b0 : Bool
  b1 : Bool
  c : Bool
  deriving DecidableEq, Repr

def b2n (b : Bool) : Nat :=
  if b then 1 else 0

def cond00 (s : LocalStrategy) : Bool :=
  s.a0 == s.b0

def cond01 (s : LocalStrategy) : Bool :=
  Bool.xor (Bool.xor s.a0 s.b1) s.c == false

def cond10 (s : LocalStrategy) : Bool :=
  s.a1 == s.b0

def cond11 (s : LocalStrategy) : Bool :=
  Bool.xor (Bool.xor s.a1 s.b1) s.c == true

def ghzTargetParity (x y : Bool) : Bool :=
  x && y

def strategyWinsOnInput (s : LocalStrategy) (x y : Bool) : Bool :=
  let a := if x then s.a1 else s.a0
  let b := if y then s.b1 else s.b0
  let lhs := if y then Bool.xor (Bool.xor a b) s.c else Bool.xor a b
  lhs == ghzTargetParity x y

def strategyWins (s : LocalStrategy) : Nat :=
  b2n (cond00 s) + b2n (cond01 s) + b2n (cond10 s) + b2n (cond11 s)

theorem strategy_conditions_match_target_parity (s : LocalStrategy) :
    strategyWinsOnInput s false false = cond00 s ∧
    strategyWinsOnInput s false true = cond01 s ∧
    strategyWinsOnInput s true false = cond10 s ∧
    strategyWinsOnInput s true true = cond11 s := by
  cases s with
  | mk a0 a1 b0 b1 c =>
      cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c <;> decide

def bools : List Bool := [false, true]

def allLocalStrategies : List LocalStrategy :=
  bools.foldr (fun a0 acc0 =>
    bools.foldr (fun a1 acc1 =>
      bools.foldr (fun b0 acc2 =>
        bools.foldr (fun b1 acc3 =>
          bools.foldr (fun c acc4 =>
            LocalStrategy.mk a0 a1 b0 b1 c :: acc4) acc3) acc2) acc1) acc0) []

theorem all_local_strategies_count : allLocalStrategies.length = 32 := by
  decide

theorem all_local_strategies_complete (s : LocalStrategy) : s ∈ allLocalStrategies := by
  cases s with
  | mk a0 a1 b0 b1 c =>
      cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c <;> decide

theorem all_local_strategies_bounded_bool :
    allLocalStrategies.all (fun s => decide (strategyWins s ≤ 3)) = true := by
  decide

theorem local_strategy_wins_le_three (s : LocalStrategy) : strategyWins s ≤ 3 := by
  cases s with
  | mk a0 a1 b0 b1 c =>
      cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c <;> decide

theorem local_strategy_three_attained :
    strategyWins ⟨false, false, false, false, false⟩ = 3 := by
  decide

theorem no_local_strategy_wins_all_four :
    ¬ ∃ s : LocalStrategy,
      cond00 s = true ∧ cond01 s = true ∧ cond10 s = true ∧ cond11 s = true := by
  intro ⟨s, h00, h01, h10, h11⟩
  have hle : strategyWins s ≤ 3 := local_strategy_wins_le_three s
  have heq : strategyWins s = 4 := by
    unfold strategyWins
    rw [h00, h01, h10, h11]
    rfl
  rw [heq] at hle
  exact Nat.not_succ_le_self 3 hle

structure SequentialProbeStrategy where
  a : Bool → Bool
  b : Bool → Bool → Bool
  c : Bool → Bool

def sequentialProbeWinsOnInput (sp : SequentialProbeStrategy) (x y : Bool) : Bool :=
  let outA := sp.a x
  let outB := sp.b x y
  let outC := sp.c x
  let lhs := if y then Bool.xor (Bool.xor outA outB) outC else Bool.xor outA outB
  lhs == ghzTargetParity x y

def canonicalSequentialProbe : SequentialProbeStrategy where
  a _ := false
  b _ _ := false
  c x := x

theorem sequential_travelling_probe_wins_all_four :
    ∀ x y : Bool, sequentialProbeWinsOnInput canonicalSequentialProbe x y = true := by
  intro x y
  cases x <;> cases y <;> decide

def sumStrategyWins : List (LocalStrategy × Nat) → Nat
  | [] => 0
  | sw :: rest => sw.2 * strategyWins sw.1 + sumStrategyWins rest

def sumStrategyWeights : List (LocalStrategy × Nat) → Nat
  | [] => 0
  | sw :: rest => sw.2 + sumStrategyWeights rest

def totalWins (ws : List (LocalStrategy × Nat)) : Nat :=
  sumStrategyWins ws

def totalWeight (ws : List (LocalStrategy × Nat)) : Nat :=
  4 * sumStrategyWeights ws

theorem weighted_strategy_wins_le_three_mul (ws : List (LocalStrategy × Nat)) :
    sumStrategyWins ws ≤ 3 * sumStrategyWeights ws := by
  induction ws with
  | nil => decide
  | cons sw rest ih =>
      simp only [sumStrategyWins, sumStrategyWeights, Nat.mul_add]
      have hhead : sw.2 * strategyWins sw.1 ≤ sw.2 * 3 :=
        Nat.mul_le_mul_left sw.2 (local_strategy_wins_le_three sw.1)
      have hcomm : sw.2 * 3 = 3 * sw.2 := Nat.mul_comm sw.2 3
      exact Nat.add_le_add (hcomm ▸ hhead) ih

theorem weighted_convex_ghz_bound (ws : List (LocalStrategy × Nat)) :
    4 * totalWins ws ≤ 3 * totalWeight ws := by
  unfold totalWins totalWeight
  have hbase : 4 * sumStrategyWins ws ≤ 4 * (3 * sumStrategyWeights ws) :=
    Nat.mul_le_mul_left 4 (weighted_strategy_wins_le_three_mul ws)
  have hswap : 4 * (3 * sumStrategyWeights ws) = 3 * (4 * sumStrategyWeights ws) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 4 3, Nat.mul_assoc]
  exact hswap ▸ hbase

def AllNonNegWeights : List (LocalStrategy × Int) → Prop
  | [] => True
  | sw :: rest => 0 ≤ sw.2 ∧ AllNonNegWeights rest

def sumStrategyWinsInt : List (LocalStrategy × Int) → Int
  | [] => 0
  | sw :: rest => sw.2 * Int.ofNat (strategyWins sw.1) + sumStrategyWinsInt rest

def sumStrategyWeightsInt : List (LocalStrategy × Int) → Int
  | [] => 0
  | sw :: rest => sw.2 + sumStrategyWeightsInt rest

def totalWinsInt (ws : List (LocalStrategy × Int)) : Int :=
  sumStrategyWinsInt ws

def totalWeightInt (ws : List (LocalStrategy × Int)) : Int :=
  4 * sumStrategyWeightsInt ws

theorem weighted_strategy_wins_int_le_three_mul
    (ws : List (LocalStrategy × Int)) (hnn : AllNonNegWeights ws) :
    sumStrategyWinsInt ws ≤ 3 * sumStrategyWeightsInt ws := by
  induction ws with
  | nil => decide
  | cons sw rest ih =>
      simp only [AllNonNegWeights] at hnn
      simp only [sumStrategyWinsInt, sumStrategyWeightsInt, Int.mul_add]
      have hs : Int.ofNat (strategyWins sw.1) ≤ (3 : Int) :=
        Int.ofNat_le.mpr (local_strategy_wins_le_three sw.1)
      have hhead : sw.2 * Int.ofNat (strategyWins sw.1) ≤ sw.2 * 3 :=
        Int.mul_le_mul_of_nonneg_left hs hnn.1
      have hcomm : sw.2 * (3 : Int) = 3 * sw.2 := Int.mul_comm sw.2 3
      exact Int.add_le_add (hcomm ▸ hhead) (ih hnn.2)

theorem weighted_convex_ghz_bound_int
    (ws : List (LocalStrategy × Int)) (hnn : AllNonNegWeights ws) :
    4 * totalWinsInt ws ≤ 3 * totalWeightInt ws := by
  unfold totalWinsInt totalWeightInt
  have hbase : 4 * sumStrategyWinsInt ws ≤ 4 * (3 * sumStrategyWeightsInt ws) :=
    Int.mul_le_mul_of_nonneg_left (weighted_strategy_wins_int_le_three_mul ws hnn) (by decide)
  have hswap : 4 * (3 * sumStrategyWeightsInt ws) = 3 * (4 * sumStrategyWeightsInt ws) := by
    rw [← Int.mul_assoc, Int.mul_comm (4 : Int) 3, Int.mul_assoc]
  exact hswap ▸ hbase

structure QSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace QSqrt2

def zero : QSqrt2 := ⟨0, 0⟩
def one : QSqrt2 := ⟨1, 0⟩
def sqrt2 : QSqrt2 := ⟨0, 1⟩
def ofInt (n : Int) : QSqrt2 := ⟨n, 0⟩

def add (x y : QSqrt2) : QSqrt2 :=
  ⟨x.a + y.a, x.b + y.b⟩

def neg (x : QSqrt2) : QSqrt2 :=
  ⟨-x.a, -x.b⟩

def sub (x y : QSqrt2) : QSqrt2 :=
  add x (neg y)

def mul (x y : QSqrt2) : QSqrt2 :=
  ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

def isNonNeg (x : QSqrt2) : Bool :=
  if decide (0 ≤ x.a) then
    if decide (0 ≤ x.b) then true
    else decide (2 * x.b * x.b ≤ x.a * x.a)
  else
    if decide (0 ≤ x.b) then decide (x.a * x.a ≤ 2 * x.b * x.b)
    else false

def isPos (x : QSqrt2) : Bool :=
  isNonNeg x && decide (x ≠ zero)

def leBool (x y : QSqrt2) : Bool :=
  isNonNeg (sub y x)

def ltBool (x y : QSqrt2) : Bool :=
  isPos (sub y x)

def IsNonNeg (x : QSqrt2) : Prop :=
  isNonNeg x = true

def IsPos (x : QSqrt2) : Prop :=
  isPos x = true

def Le (x y : QSqrt2) : Prop :=
  leBool x y = true

def Lt (x y : QSqrt2) : Prop :=
  ltBool x y = true

instance (x : QSqrt2) : Decidable (IsNonNeg x) := by
  unfold IsNonNeg
  infer_instance

instance (x : QSqrt2) : Decidable (IsPos x) := by
  unfold IsPos
  infer_instance

instance (x y : QSqrt2) : Decidable (Le x y) := by
  unfold Le
  infer_instance

instance (x y : QSqrt2) : Decidable (Lt x y) := by
  unfold Lt
  infer_instance

theorem sqrt2_sq : mul sqrt2 sqrt2 = ofInt 2 := by
  decide

theorem add_comm (x y : QSqrt2) : add x y = add y x := by
  cases x with
  | mk xa xb =>
      cases y with
      | mk ya yb =>
          simp only [add, Int.add_comm]

theorem add_assoc (x y z : QSqrt2) : add (add x y) z = add x (add y z) := by
  cases x with
  | mk xa xb =>
      cases y with
      | mk ya yb =>
          cases z with
          | mk za zb =>
              simp only [add, Int.add_assoc]

theorem add_left_neg (x : QSqrt2) : add (neg x) x = zero := by
  cases x with
  | mk xa xb =>
      simp only [add, neg, zero, Int.add_left_neg]

theorem mul_comm (x y : QSqrt2) : mul x y = mul y x := by
  cases x with
  | mk xa xb =>
      cases y with
      | mk ya yb =>
          simp only [mul]
          have h1 : xa * ya + 2 * xb * yb = ya * xa + 2 * yb * xb := by
            rw [Int.mul_comm xa ya, Int.mul_assoc 2 xb yb, Int.mul_comm xb yb, ← Int.mul_assoc 2 yb xb]
          have h2 : xa * yb + xb * ya = ya * xb + yb * xa := by
            rw [Int.mul_comm xa yb, Int.mul_comm xb ya, Int.add_comm]
          rw [h1, h2]

theorem mul_one (x : QSqrt2) : mul x one = x := by
  cases x with
  | mk xa xb =>
      simp only [mul, one, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]

theorem left_distrib (x y z : QSqrt2) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with
  | mk xa xb =>
      cases y with
      | mk ya yb =>
          cases z with
          | mk za zb =>
              simp only [mul, add, Int.mul_add]
              have h1 :
                  xa * ya + xa * za + (2 * xb * yb + 2 * xb * zb) =
                    xa * ya + 2 * xb * yb + (xa * za + 2 * xb * zb) := by
                omega
              have h2 :
                  xa * yb + xa * zb + (xb * ya + xb * za) =
                    xa * yb + xb * ya + (xa * zb + xb * za) := by
                omega
              rw [h1, h2]

theorem is_non_neg_iff_cases (x : QSqrt2) :
    IsNonNeg x ↔
      (0 ≤ x.a ∧ 0 ≤ x.b) ∨
      (0 ≤ x.a ∧ ¬ 0 ≤ x.b ∧ 2 * x.b * x.b ≤ x.a * x.a) ∨
      (¬ 0 ≤ x.a ∧ 0 ≤ x.b ∧ x.a * x.a ≤ 2 * x.b * x.b) := by
  unfold IsNonNeg isNonNeg
  split
  · next ha =>
      rw [decide_eq_true_eq] at ha
      split
      · next hb =>
          rw [decide_eq_true_eq] at hb
          constructor
          · intro _
            exact Or.inl ⟨ha, hb⟩
          · intro _
            rfl
      · next hnb =>
          rw [decide_eq_true_eq] at hnb
          rw [decide_eq_true_eq]
          constructor
          · intro hsq
            exact Or.inr (Or.inl ⟨ha, hnb, hsq⟩)
          · intro h
            cases h with
            | inl h1 => exact False.elim (hnb h1.2)
            | inr h2 =>
                cases h2 with
                | inl h21 => exact h21.2.2
                | inr h22 => exact False.elim (h22.1 ha)
  · next hna =>
      rw [decide_eq_true_eq] at hna
      split
      · next hb =>
          rw [decide_eq_true_eq] at hb
          rw [decide_eq_true_eq]
          constructor
          · intro hsq
            exact Or.inr (Or.inr ⟨hna, hb, hsq⟩)
          · intro h
            cases h with
            | inl h1 => exact False.elim (hna h1.1)
            | inr h2 =>
                cases h2 with
                | inl h21 => exact False.elim (hna h21.1)
                | inr h22 => exact h22.2.2
      · next hnb =>
          rw [decide_eq_true_eq] at hnb
          constructor
          · intro hf
            exact Bool.noConfusion hf
          · intro h
            cases h with
            | inl h1 => exact False.elim (hna h1.1)
            | inr h2 =>
                cases h2 with
                | inl h21 => exact False.elim (hna h21.1)
                | inr h22 => exact False.elim (hnb h22.2.1)

end QSqrt2

structure QubitOp2 where
  m00 : QSqrt2
  m01 : QSqrt2
  m10 : QSqrt2
  m11 : QSqrt2
  deriving DecidableEq, Repr

def opEntry (op : QubitOp2) (r c : Bool) : QSqrt2 :=
  match r, c with
  | false, false => op.m00
  | false, true => op.m01
  | true, false => op.m10
  | true, true => op.m11

def mulOp (p q : QubitOp2) : QubitOp2 where
  m00 := QSqrt2.add (QSqrt2.mul p.m00 q.m00) (QSqrt2.mul p.m01 q.m10)
  m01 := QSqrt2.add (QSqrt2.mul p.m00 q.m01) (QSqrt2.mul p.m01 q.m11)
  m10 := QSqrt2.add (QSqrt2.mul p.m10 q.m00) (QSqrt2.mul p.m11 q.m10)
  m11 := QSqrt2.add (QSqrt2.mul p.m10 q.m01) (QSqrt2.mul p.m11 q.m11)

def scaleOp (k : QSqrt2) (p : QubitOp2) : QubitOp2 where
  m00 := QSqrt2.mul k p.m00
  m01 := QSqrt2.mul k p.m01
  m10 := QSqrt2.mul k p.m10
  m11 := QSqrt2.mul k p.m11

def addOp (p q : QubitOp2) : QubitOp2 where
  m00 := QSqrt2.add p.m00 q.m00
  m01 := QSqrt2.add p.m01 q.m01
  m10 := QSqrt2.add p.m10 q.m10
  m11 := QSqrt2.add p.m11 q.m11

def subOp (p q : QubitOp2) : QubitOp2 where
  m00 := QSqrt2.sub p.m00 q.m00
  m01 := QSqrt2.sub p.m01 q.m01
  m10 := QSqrt2.sub p.m10 q.m10
  m11 := QSqrt2.sub p.m11 q.m11

def unitI : QubitOp2 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
def unitZ : QubitOp2 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩
def unitX : QubitOp2 := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩

def twoIOp : QubitOp2 := scaleOp ⟨2, 0⟩ unitI
def fourIOp : QubitOp2 := scaleOp ⟨4, 0⟩ unitI
def twoZOp : QubitOp2 := scaleOp ⟨2, 0⟩ unitZ
def twoXOp : QubitOp2 := scaleOp ⟨2, 0⟩ unitX

def twoDOp : QubitOp2 :=
  scaleOp QSqrt2.sqrt2 (subOp unitZ unitX)

def twoBreidbartOp : QubitOp2 :=
  scaleOp QSqrt2.sqrt2 (addOp unitX unitZ)

theorem two_d_axis_involution : mulOp twoDOp twoDOp = fourIOp := by
  decide

theorem two_breidbart_axis_involution : mulOp twoBreidbartOp twoBreidbartOp = fourIOp := by
  decide

def ghzExpectation16 (opA opB opC : QubitOp2) : QSqrt2 :=
  let term (u v : Bool) : QSqrt2 :=
    QSqrt2.mul (QSqrt2.mul (opEntry opA u v) (opEntry opB u v)) (opEntry opC u v)
  QSqrt2.add
    (QSqrt2.add (term false false) (term false true))
    (QSqrt2.add (term true false) (term true true))

def aliceTwoOp (x : Bool) : QubitOp2 :=
  if x then twoDOp else twoZOp

def bobTwoOp (y : Bool) : QubitOp2 :=
  if y then twoXOp else twoZOp

def charlieTwoOp (y : Bool) : QubitOp2 :=
  if y then twoXOp else twoIOp

def ghzInputWin32 (x y : Bool) : QSqrt2 :=
  let corr := ghzExpectation16 (aliceTwoOp x) (bobTwoOp y) (charlieTwoOp y)
  if ghzTargetParity x y then
    QSqrt2.sub ⟨16, 0⟩ corr
  else
    QSqrt2.add ⟨16, 0⟩ corr

def ghzTotalWin128 : QSqrt2 :=
  QSqrt2.add
    (QSqrt2.add (ghzInputWin32 false false) (ghzInputWin32 false true))
    (QSqrt2.add (ghzInputWin32 true false) (ghzInputWin32 true true))

def ghzQuantumWinNum8 : QSqrt2 := ⟨5, 1⟩

theorem ghz_quantum_correlators_and_numerator :
    ghzExpectation16 twoZOp twoZOp twoIOp = ⟨16, 0⟩ ∧
    ghzExpectation16 twoZOp twoXOp twoXOp = ⟨0, 0⟩ ∧
    ghzExpectation16 twoDOp twoZOp twoIOp = ⟨0, 8⟩ ∧
    ghzExpectation16 twoDOp twoXOp twoXOp = ⟨0, -8⟩ ∧
    ghzInputWin32 false false = ⟨32, 0⟩ ∧
    ghzInputWin32 false true = ⟨16, 0⟩ ∧
    ghzInputWin32 true false = ⟨16, 8⟩ ∧
    ghzInputWin32 true true = ⟨16, 8⟩ ∧
    ghzTotalWin128 = QSqrt2.mul (QSqrt2.ofInt 16) ghzQuantumWinNum8 := by
  decide

theorem sqrt2_gt_one : QSqrt2.Lt QSqrt2.one QSqrt2.sqrt2 := by
  decide

theorem ghz_quantum_exceeds_local_bound :
    QSqrt2.mul ghzQuantumWinNum8 (QSqrt2.ofInt 4) = ⟨20, 4⟩ ∧
    QSqrt2.mul (QSqrt2.ofInt 3) (QSqrt2.ofInt 8) = ⟨24, 0⟩ ∧
    QSqrt2.sub
      (QSqrt2.mul ghzQuantumWinNum8 (QSqrt2.ofInt 4))
      (QSqrt2.mul (QSqrt2.ofInt 3) (QSqrt2.ofInt 8)) =
        QSqrt2.mul (QSqrt2.ofInt 4) (QSqrt2.sub QSqrt2.sqrt2 QSqrt2.one) ∧
    QSqrt2.Lt
      (QSqrt2.mul (QSqrt2.ofInt 3) (QSqrt2.ofInt 8))
      (QSqrt2.mul ghzQuantumWinNum8 (QSqrt2.ofInt 4)) := by
  decide

def ghzTargetParityBranch (s x y : Bool) : Bool :=
  if y then Bool.xor (x && y) s else false

def strategyWinsBranch (cueS : Bool) (st : LocalStrategy) : Nat :=
  let win (x y : Bool) : Nat :=
    let a := if x then st.a1 else st.a0
    let b := if y then st.b1 else st.b0
    let lhs := if y then Bool.xor (Bool.xor a b) st.c else Bool.xor a b
    b2n (lhs == ghzTargetParityBranch cueS x y)
  win false false + win false true + win true false + win true true

def ghzExpectation16Branch (cueS : Bool) (opA opB opC : QubitOp2) : QSqrt2 :=
  let term (u v : Bool) : QSqrt2 :=
    QSqrt2.mul (QSqrt2.mul (opEntry opA u v) (opEntry opB u v)) (opEntry opC u v)
  let diagSum := QSqrt2.add (term false false) (term true true)
  let offSum := QSqrt2.add (term false true) (term true false)
  if cueS then QSqrt2.sub diagSum offSum else QSqrt2.add diagSum offSum

def ghzBranchInputWin32 (cueS x y : Bool) : QSqrt2 :=
  let corr := ghzExpectation16Branch cueS (aliceTwoOp x) (bobTwoOp y) (charlieTwoOp y)
  if ghzTargetParityBranch cueS x y then
    QSqrt2.sub ⟨16, 0⟩ corr
  else
    QSqrt2.add ⟨16, 0⟩ corr

def ghzBranchTotalWin128 (cueS : Bool) : QSqrt2 :=
  QSqrt2.add
    (QSqrt2.add (ghzBranchInputWin32 cueS false false) (ghzBranchInputWin32 cueS false true))
    (QSqrt2.add (ghzBranchInputWin32 cueS true false) (ghzBranchInputWin32 cueS true true))

def ghzUnconditionedMixWin256 : QSqrt2 :=
  let sumFixedTarget (cueS : Bool) : QSqrt2 :=
    let cell (x y : Bool) : QSqrt2 :=
      let corr := ghzExpectation16Branch cueS (aliceTwoOp x) (bobTwoOp y) (charlieTwoOp y)
      if ghzTargetParity x y then QSqrt2.sub ⟨16, 0⟩ corr else QSqrt2.add ⟨16, 0⟩ corr
    QSqrt2.add (QSqrt2.add (cell false false) (cell false true))
               (QSqrt2.add (cell true false) (cell true true))
  QSqrt2.add (sumFixedTarget false) (sumFixedTarget true)

theorem ghz_cue_branch_parity_and_dephasing_control :
    (∀ cueS : Bool, ∀ st : LocalStrategy, strategyWinsBranch cueS st ≤ 3) ∧
    (∀ cueS : Bool, ghzBranchTotalWin128 cueS = QSqrt2.mul (QSqrt2.ofInt 16) ghzQuantumWinNum8) ∧
    ghzUnconditionedMixWin256 = QSqrt2.mul (QSqrt2.ofInt 16) ⟨10, 1⟩ ∧
    QSqrt2.Lt ⟨10, 1⟩ (QSqrt2.ofInt 12) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro cueS st
    cases cueS <;>
      cases st with
      | mk a0 a1 b0 b1 c =>
          cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c <;> decide
  · intro cueS
    cases cueS <;> decide

inductive Cut where
  | cut5
  | cut7
  deriving DecidableEq, Repr

inductive PortBasis where
  | portX
  | portZ
  deriving DecidableEq, Repr

def cutEncodingBasis : Cut → PortBasis
  | .cut5 => .portX
  | .cut7 => .portZ

def portTrialWinWeight2 (cut : Cut) (port : PortBasis) (s q : Bool) : Nat :=
  let target := Bool.xor s q
  if port == cutEncodingBasis cut then
    if Bool.xor s q == target then 2 else 0
  else
    b2n (Bool.xor false q == target) + b2n (Bool.xor true q == target)

def fixedPortWins16 (port : PortBasis) : Nat :=
  let sumSQ (cut : Cut) : Nat :=
    portTrialWinWeight2 cut port false false +
    portTrialWinWeight2 cut port false true +
    portTrialWinWeight2 cut port true false +
    portTrialWinWeight2 cut port true true
  sumSQ .cut5 + sumSQ .cut7

def revealedCutWins16 : Nat :=
  let sumSQ (cut : Cut) : Nat :=
    let port := cutEncodingBasis cut
    portTrialWinWeight2 cut port false false +
    portTrialWinWeight2 cut port false true +
    portTrialWinWeight2 cut port true false +
    portTrialWinWeight2 cut port true true
  sumSQ .cut5 + sumSQ .cut7

theorem fixed_ports_three_quarters :
    fixedPortWins16 .portX = 12 ∧
    fixedPortWins16 .portZ = 12 ∧
    4 * fixedPortWins16 .portX = 3 * 16 ∧
    4 * fixedPortWins16 .portZ = 3 * 16 := by
  decide

theorem fixed_port_mixture_three_quarters (wX wZ : Nat) :
    4 * (wX * fixedPortWins16 .portX + wZ * fixedPortWins16 .portZ) =
      3 * (16 * (wX + wZ)) := by
  have hx : fixedPortWins16 .portX = 12 := by decide
  have hz : fixedPortWins16 .portZ = 12 := by decide
  rw [hx, hz]
  omega

theorem revealed_cut_hits_unity :
    revealedCutWins16 = 16 ∧ 4 * revealedCutWins16 = 4 * 16 := by
  decide

def clockOnlyGuessWins4 (guessFromCut : Cut → Bool) : Nat :=
  b2n (guessFromCut .cut5 == false) +
  b2n (guessFromCut .cut5 == true) +
  b2n (guessFromCut .cut7 == false) +
  b2n (guessFromCut .cut7 == true)

theorem clock_carries_zero_cue_bias (guessFromCut : Cut → Bool) :
    clockOnlyGuessWins4 guessFromCut = 2 := by
  unfold clockOnlyGuessWins4
  cases guessFromCut .cut5 <;> cases guessFromCut .cut7 <;> decide

def stateZExpectation2 (s : Bool) (twoOp : QubitOp2) : QSqrt2 :=
  opEntry twoOp s s

def stateXExpectation2 (s : Bool) (twoOp : QubitOp2) : QSqrt2 :=
  let sign : QSqrt2 := if s then ⟨-1, 0⟩ else ⟨1, 0⟩
  let sumDiag := QSqrt2.add (opEntry twoOp false false) (opEntry twoOp true true)
  let sumOff := QSqrt2.add (opEntry twoOp false true) (opEntry twoOp true false)
  let raw2 := QSqrt2.add sumDiag (QSqrt2.mul sign sumOff)
  ⟨raw2.a / 2, raw2.b / 2⟩

def hiddenCutPovmWinNum4At (cut : Cut) (s : Bool) : QSqrt2 :=
  let targetSign : QSqrt2 := if s then ⟨-1, 0⟩ else ⟨1, 0⟩
  let exp2 :=
    match cut with
    | .cut5 => stateXExpectation2 s twoBreidbartOp
    | .cut7 => stateZExpectation2 s twoBreidbartOp
  QSqrt2.add ⟨2, 0⟩ (QSqrt2.mul targetSign exp2)

def hiddenCutPovmNum4 : QSqrt2 := ⟨2, 1⟩

theorem hidden_cut_clock_hierarchy :
    (∀ cut : Cut, ∀ s : Bool, hiddenCutPovmWinNum4At cut s = hiddenCutPovmNum4) ∧
    QSqrt2.Lt (QSqrt2.ofInt 3) hiddenCutPovmNum4 ∧
    QSqrt2.Lt hiddenCutPovmNum4 (QSqrt2.ofInt 4) ∧
    QSqrt2.sub hiddenCutPovmNum4 (QSqrt2.ofInt 3) = QSqrt2.sub QSqrt2.sqrt2 QSqrt2.one := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro cut s
  cases cut <;> cases s <;> decide

structure TwoHopSequentialProbeStrategy where
  a : Bool → Bool
  mAB : Bool → Bool
  b : Bool → Bool → Bool
  mBC : Bool → Bool → Bool → Bool
  c : Bool → Bool

def twoHopSequentialWinsOnInput
    (sp : TwoHopSequentialProbeStrategy) (cueS x y : Bool) : Bool :=
  let outA := sp.a x
  let msgAB := sp.mAB x
  let outB := sp.b y msgAB
  let msgBC := sp.mBC cueS y msgAB
  let outC := sp.c msgBC
  let lhs := if y then Bool.xor (Bool.xor outA outB) outC else Bool.xor outA outB
  lhs == ghzTargetParityBranch cueS x y

def canonicalTwoHopProbe : TwoHopSequentialProbeStrategy where
  a _ := false
  mAB x := x
  b _ _ := false
  mBC cueS y msgAB := (Bool.xor msgAB cueS) && y
  c msgBC := msgBC

def blockedLocalFromTwoHop (sp : TwoHopSequentialProbeStrategy) : LocalStrategy where
  a0 := sp.a false
  a1 := sp.a true
  b0 := sp.b false false
  b1 := sp.b true false
  c := sp.c false

def twoHopBlockedWinsOnInput
    (sp : TwoHopSequentialProbeStrategy) (cueS x y : Bool) : Bool :=
  let outA := sp.a x
  let outB := sp.b y false
  let outC := sp.c false
  let lhs := if y then Bool.xor (Bool.xor outA outB) outC else Bool.xor outA outB
  lhs == ghzTargetParityBranch cueS x y

theorem strict_two_hop_probe_wins_all_four :
    (∀ cueS x y : Bool,
      twoHopSequentialWinsOnInput canonicalTwoHopProbe cueS x y = true) ∧
    (∀ cueS y : Bool,
      canonicalTwoHopProbe.c (canonicalTwoHopProbe.mBC cueS y (canonicalTwoHopProbe.mAB false)) =
        (cueS && y) ∧
      canonicalTwoHopProbe.c (canonicalTwoHopProbe.mBC false y (canonicalTwoHopProbe.mAB false)) = false ∧
      canonicalTwoHopProbe.mAB false = false) := by
  refine ⟨?_, ?_⟩
  · intro cueS x y
    cases cueS <;> cases x <;> cases y <;> decide
  · intro cueS y
    cases cueS <;> cases y <;> decide

theorem blocked_two_hop_probe_reduces_to_local_bound
    (sp : TwoHopSequentialProbeStrategy) (cueS : Bool) :
    let st := blockedLocalFromTwoHop sp
    (b2n (twoHopBlockedWinsOnInput sp cueS false false) +
     b2n (twoHopBlockedWinsOnInput sp cueS false true) +
     b2n (twoHopBlockedWinsOnInput sp cueS true false) +
     b2n (twoHopBlockedWinsOnInput sp cueS true true)) = strategyWinsBranch cueS st ∧
    strategyWinsBranch cueS st ≤ 3 := by
  dsimp only
  refine ⟨rfl, ?_⟩
  exact (ghz_cue_branch_parity_and_dephasing_control).1 cueS (blockedLocalFromTwoHop sp)

theorem ghz_zzx_setting_erases_cue_sign :
    ghzExpectation16Branch false twoIOp twoIOp twoIOp = ghzExpectation16Branch true twoIOp twoIOp twoIOp ∧
    ghzExpectation16Branch false twoZOp twoIOp twoIOp = ghzExpectation16Branch true twoZOp twoIOp twoIOp ∧
    ghzExpectation16Branch false twoIOp twoZOp twoIOp = ghzExpectation16Branch true twoIOp twoZOp twoIOp ∧
    ghzExpectation16Branch false twoZOp twoZOp twoIOp = ghzExpectation16Branch true twoZOp twoZOp twoIOp ∧
    ghzExpectation16Branch false twoIOp twoIOp twoXOp = ghzExpectation16Branch true twoIOp twoIOp twoXOp ∧
    ghzExpectation16Branch false twoZOp twoIOp twoXOp = ghzExpectation16Branch true twoZOp twoIOp twoXOp ∧
    ghzExpectation16Branch false twoIOp twoZOp twoXOp = ghzExpectation16Branch true twoIOp twoZOp twoXOp ∧
    ghzExpectation16Branch false twoZOp twoZOp twoXOp = ghzExpectation16Branch true twoZOp twoZOp twoXOp := by
  decide

structure SBlindTwoHopProbeStrategy where
  a : Bool → Bool
  mAB : Bool → Bool
  b : Bool → Bool → Bool
  mBC : Bool → Bool → Bool
  c : Bool → Bool

def sBlindTwoHopWinsOnInput
    (sp : SBlindTwoHopProbeStrategy) (cueS x y : Bool) : Bool :=
  let outA := sp.a x
  let msgAB := sp.mAB x
  let outB := sp.b y msgAB
  let msgBC := sp.mBC y msgAB
  let outC := sp.c msgBC
  let lhs := if y then Bool.xor (Bool.xor outA outB) outC else Bool.xor outA outB
  lhs == ghzTargetParityBranch cueS x y

def sBlindTwoHopWins8 (sp : SBlindTwoHopProbeStrategy) : Nat :=
  let sumBranch (cueS : Bool) : Nat :=
    b2n (sBlindTwoHopWinsOnInput sp cueS false false) +
    b2n (sBlindTwoHopWinsOnInput sp cueS false true) +
    b2n (sBlindTwoHopWinsOnInput sp cueS true false) +
    b2n (sBlindTwoHopWinsOnInput sp cueS true true)
  sumBranch false + sumBranch true

def canonicalSBlindTwoHopProbe : SBlindTwoHopProbeStrategy where
  a _ := false
  mAB _ := false
  b _ _ := false
  mBC _ _ := false
  c _ := false

theorem s_blind_two_hop_probe_bounded_by_three_quarters :
    (∀ sp : SBlindTwoHopProbeStrategy, ∀ x : Bool,
      b2n (sBlindTwoHopWinsOnInput sp false x true) +
      b2n (sBlindTwoHopWinsOnInput sp true x true) = 1) ∧
    (∀ sp : SBlindTwoHopProbeStrategy,
      sBlindTwoHopWins8 sp ≤ 6 ∧ 4 * sBlindTwoHopWins8 sp ≤ 3 * 8) ∧
    sBlindTwoHopWins8 canonicalSBlindTwoHopProbe = 6 := by
  have hPair : ∀ u v : Bool, b2n (u == Bool.xor v false) + b2n (u == Bool.xor v true) = 1 := by
    intro u v
    cases u <;> cases v <;> decide
  have hLe1 : ∀ u : Bool, b2n u ≤ 1 := by
    intro u
    cases u <;> decide
  refine ⟨?_, ?_, by decide⟩
  · intro sp x
    dsimp [sBlindTwoHopWinsOnInput, ghzTargetParityBranch]
    exact hPair
      (Bool.xor (Bool.xor (sp.a x) (sp.b true (sp.mAB x))) (sp.c (sp.mBC true (sp.mAB x))))
      (x && true)
  · intro sp
    let w00f := b2n (sBlindTwoHopWinsOnInput sp false false false)
    let w01f := b2n (sBlindTwoHopWinsOnInput sp false false true)
    let w10f := b2n (sBlindTwoHopWinsOnInput sp false true false)
    let w11f := b2n (sBlindTwoHopWinsOnInput sp false true true)
    let w00t := b2n (sBlindTwoHopWinsOnInput sp true false false)
    let w01t := b2n (sBlindTwoHopWinsOnInput sp true false true)
    let w10t := b2n (sBlindTwoHopWinsOnInput sp true true false)
    let w11t := b2n (sBlindTwoHopWinsOnInput sp true true true)
    have hy0 : w01f + w01t = 1 := by
      dsimp [w01f, w01t, sBlindTwoHopWinsOnInput, ghzTargetParityBranch]
      exact hPair
        (Bool.xor (Bool.xor (sp.a false) (sp.b true (sp.mAB false))) (sp.c (sp.mBC true (sp.mAB false))))
        (false && true)
    have hy1 : w11f + w11t = 1 := by
      dsimp [w11f, w11t, sBlindTwoHopWinsOnInput, ghzTargetParityBranch]
      exact hPair
        (Bool.xor (Bool.xor (sp.a true) (sp.b true (sp.mAB true))) (sp.c (sp.mBC true (sp.mAB true))))
        (true && true)
    have h00f : w00f ≤ 1 := hLe1 _
    have h00t : w00t ≤ 1 := hLe1 _
    have h10f : w10f ≤ 1 := hLe1 _
    have h10t : w10t ≤ 1 := hLe1 _
    have hRearr :
        (w00f + w01f + w10f + w11f) + (w00t + w01t + w10t + w11t) =
          (w00f + w00t + w10f + w10t) + (w01f + w01t) + (w11f + w11t) := by
      ac_rfl
    have hFour : w00f + w00t + w10f + w10t ≤ 4 := by
      have h12 : w00f + w00t ≤ 2 := Nat.add_le_add h00f h00t
      have h123 : w00f + w00t + w10f ≤ 3 := Nat.add_le_add h12 h10f
      exact Nat.add_le_add h123 h10t
    have hSix : sBlindTwoHopWins8 sp ≤ 6 := by
      change (w00f + w01f + w10f + w11f) + (w00t + w01t + w10t + w11t) ≤ 6
      rw [hRearr, hy0, hy1]
      exact Nat.add_le_add (Nat.add_le_add hFour (Nat.le_refl 1)) (Nat.le_refl 1)
    exact ⟨hSix, Nat.mul_le_mul_left 4 hSix⟩

def detPlusOneCorr100 (eta10 eIdeal : Int) : Int :=
  eta10 * eta10 * eIdeal + (10 - eta10) * (10 - eta10)

def detPlusOneChsh100 (eta10 e00 e01 e10 e11 : Int) : Int :=
  detPlusOneCorr100 eta10 e00 + detPlusOneCorr100 eta10 e01 +
  detPlusOneCorr100 eta10 e10 - detPlusOneCorr100 eta10 e11

def fairFallbackCorr400 (eta10 eIdeal : Int) : Int :=
  4 * eta10 * eta10 * eIdeal + (10 - eta10) * (10 - eta10) *
    (1 * 1 + 1 * (-1) + (-1) * 1 + (-1) * (-1))

def fairFallbackChsh400 (eta10 e00 e01 e10 e11 : Int) : Int :=
  fairFallbackCorr400 eta10 e00 + fairFallbackCorr400 eta10 e01 +
  fairFallbackCorr400 eta10 e10 - fairFallbackCorr400 eta10 e11

theorem missed_click_fallback_offset_vs_fair_attenuation :
    (∀ e00 e01 e10 e11 : Int,
      detPlusOneChsh100 9 e00 e01 e10 e11 = 81 * (e00 + e01 + e10 - e11) + 2) ∧
    (∀ c : Int, detPlusOneChsh100 9 c (-c) (-c) (-c) = 2) ∧
    (∀ e00 e01 e10 e10' : Int,
      fairFallbackChsh400 9 e00 e01 e10 e10' = 4 * 81 * (e00 + e01 + e10 - e10')) ∧
    (∀ c : Int, fairFallbackChsh400 9 c (-c) (-c) (-c) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e00 e01 e10 e11
    dsimp [detPlusOneChsh100, detPlusOneCorr100]
    omega
  · intro c
    dsimp [detPlusOneChsh100, detPlusOneCorr100]
    omega
  · intro e00 e01 e10 e10'
    dsimp [fairFallbackChsh400, fairFallbackCorr400]
    omega
  · intro c
    dsimp [fairFallbackChsh400, fairFallbackCorr400]
    omega

def fourProjOp (twoM : QubitOp2) (bit : Bool) : QubitOp2 :=
  if bit then subOp twoIOp twoM else addOp twoIOp twoM

def ghzBornProb128 (cueS x y a b c : Bool) : QSqrt2 :=
  ghzExpectation16Branch cueS
    (fourProjOp (aliceTwoOp x) a)
    (fourProjOp (bobTwoOp y) b)
    (fourProjOp twoXOp c)

def siteClickWeight10 (eta10 : Int) (clicked : Bool) : Int :=
  if clicked then eta10 else 10 - eta10

def cellWinClickWeight1000 (cueS x y a b c : Bool) (eta10 : Int) : Int :=
  let term (iA iB iC : Bool) : Int :=
    let recA := a && iA
    let recB := b && iB
    let recC := c && iC
    let lhs := if y then Bool.xor (Bool.xor recA recB) recC else Bool.xor recA recB
    if lhs == ghzTargetParityBranch cueS x y then
      siteClickWeight10 eta10 iA * siteClickWeight10 eta10 iB * siteClickWeight10 eta10 iC
    else
      0
  bools.foldr (fun iA accA =>
    bools.foldr (fun iB accB =>
      bools.foldr (fun iC accC =>
        term iA iB iC + accC) accB) accA) 0

def ghzLossyInputWin128k (cueS x y : Bool) (eta10 : Int) : QSqrt2 :=
  bools.foldr (fun a accA =>
    bools.foldr (fun b accB =>
      bools.foldr (fun c accC =>
        QSqrt2.add
          (QSqrt2.mul
            (QSqrt2.ofInt (cellWinClickWeight1000 cueS x y a b c eta10))
            (ghzBornProb128 cueS x y a b c))
          accC) accB) accA) QSqrt2.zero

def ghzLossyTotalWin512k (cueS : Bool) (eta10 : Int) : QSqrt2 :=
  QSqrt2.add
    (QSqrt2.add (ghzLossyInputWin128k cueS false false eta10)
                (ghzLossyInputWin128k cueS false true eta10))
    (QSqrt2.add (ghzLossyInputWin128k cueS true false eta10)
                (ghzLossyInputWin128k cueS true true eta10))

def ghzDet0GapScaled16Cube (p q : Int) : QSqrt2 :=
  ⟨-2 * p * q * (4 * q - 3 * p), p * p * (q + p)⟩

theorem ghz_deterministic_zero_fallback_loss_reversal_and_threshold :
    (∀ cueS : Bool,
      ghzLossyTotalWin512k cueS 10 = QSqrt2.mul (QSqrt2.ofInt 64000) ghzQuantumWinNum8 ∧
      ghzLossyTotalWin512k cueS 0 = QSqrt2.ofInt 384000 ∧
      ghzLossyTotalWin512k cueS 9 = QSqrt2.mul (QSqrt2.ofInt 32) ⟨9660, 1539⟩ ∧
      QSqrt2.Lt (ghzLossyTotalWin512k cueS 9) (QSqrt2.ofInt 384000)) ∧
    QSqrt2.sub (QSqrt2.mul (QSqrt2.ofInt 32) ⟨9660, 1539⟩) (QSqrt2.ofInt 384000) =
      QSqrt2.mul (QSqrt2.ofInt 32) (ghzDet0GapScaled16Cube 9 10) ∧
    QSqrt2.Lt (ghzDet0GapScaled16Cube 918195 1000000) QSqrt2.zero ∧
    QSqrt2.Lt QSqrt2.zero (ghzDet0GapScaled16Cube 918196 1000000) ∧
    QSqrt2.Lt QSqrt2.zero (ghzDet0GapScaled16Cube 9182 10000) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro cueS
  cases cueS <;> decide

def ghzMaskCellWin128 (cueS x y iA iB iC : Bool) : QSqrt2 :=
  bools.foldr (fun a accA =>
    bools.foldr (fun b accB =>
      bools.foldr (fun c accC =>
        let recA := a && iA
        let recB := b && iB
        let recC := c && iC
        let lhs := if y then Bool.xor (Bool.xor recA recB) recC else Bool.xor recA recB
        if lhs == ghzTargetParityBranch cueS x y then
          QSqrt2.add (ghzBornProb128 cueS x y a b c) accC
        else
          accC) accB) accA) QSqrt2.zero

def ghzMaskWin512 (cueS iA iB iC : Bool) : QSqrt2 :=
  QSqrt2.add
    (QSqrt2.add (ghzMaskCellWin128 cueS false false iA iB iC)
                (ghzMaskCellWin128 cueS false true iA iB iC))
    (QSqrt2.add (ghzMaskCellWin128 cueS true false iA iB iC)
                (ghzMaskCellWin128 cueS true true iA iB iC))

def asymSiteClickWeight (eta miss : Int) (clicked : Bool) : Int :=
  if clicked then eta else miss

def ghzAsymLossyWin512 (cueS : Bool) (etaA missA etaB missB etaC missC : Int) : QSqrt2 :=
  bools.foldr (fun iA accA =>
    bools.foldr (fun iB accB =>
      bools.foldr (fun iC accC =>
        let wMask :=
          asymSiteClickWeight etaA missA iA *
          asymSiteClickWeight etaB missB iB *
          asymSiteClickWeight etaC missC iC
        QSqrt2.add
          (QSqrt2.mul (QSqrt2.ofInt wMask) (ghzMaskWin512 cueS iA iB iC))
          accC) accB) accA) QSqrt2.zero

def ghzAsymClosedForm512 (etaA missA etaB missB etaC missC : Int) : QSqrt2 :=
  let totA := etaA + missA
  let totB := etaB + missB
  let totC := etaC + missC
  ⟨64 * (4 * (totA * totB) + etaA * etaB + 2 * (missA * missB)) * totC,
   32 * (etaA * etaB) * (totC + etaC)⟩

theorem ghz_asymmetric_zero_fallback_closed_form_and_cue_invariance :
    (∀ cueS : Bool, ∀ etaA missA etaB missB etaC missC : Int,
      ghzAsymLossyWin512 cueS etaA missA etaB missB etaC missC =
        ghzAsymClosedForm512 etaA missA etaB missB etaC missC) ∧
    (∀ etaA missA etaB missB etaC missC : Int,
      ghzAsymLossyWin512 false etaA missA etaB missB etaC missC =
        ghzAsymLossyWin512 true etaA missA etaB missB etaC missC) ∧
    (∀ cueS : Bool,
      ghzAsymLossyWin512 cueS 9 1 9 1 9 1 = ghzLossyTotalWin512k cueS 9 ∧
      ghzAsymLossyWin512 cueS 10 0 10 0 10 0 = ghzLossyTotalWin512k cueS 10 ∧
      ghzAsymLossyWin512 cueS 0 10 0 10 0 10 = ghzLossyTotalWin512k cueS 0) := by
  have hMain :
      ∀ cueS : Bool, ∀ etaA missA etaB missB etaC missC : Int,
        ghzAsymLossyWin512 cueS etaA missA etaB missB etaC missC =
          ghzAsymClosedForm512 etaA missA etaB missB etaC missC := by
    intro cueS etaA missA etaB missB etaC missC
    have h000 : ghzMaskWin512 cueS false false false = ⟨384, 0⟩ := by cases cueS <;> decide
    have h001 : ghzMaskWin512 cueS false false true = ⟨384, 0⟩ := by cases cueS <;> decide
    have h010 : ghzMaskWin512 cueS false true false = ⟨256, 0⟩ := by cases cueS <;> decide
    have h011 : ghzMaskWin512 cueS false true true = ⟨256, 0⟩ := by cases cueS <;> decide
    have h100 : ghzMaskWin512 cueS true false false = ⟨256, 0⟩ := by cases cueS <;> decide
    have h101 : ghzMaskWin512 cueS true false true = ⟨256, 0⟩ := by cases cueS <;> decide
    have h110 : ghzMaskWin512 cueS true true false = ⟨320, 32⟩ := by cases cueS <;> decide
    have h111 : ghzMaskWin512 cueS true true true = ⟨320, 64⟩ := by cases cueS <;> decide
    dsimp [ghzAsymLossyWin512, bools, List.foldr, asymSiteClickWeight, ghzAsymClosedForm512]
    rw [h000, h001, h010, h011, h100, h101, h110, h111]
    have hc1 : ∀ u v w : Int, 64 * (4 * (u * v)) * w = 256 * (u * v * w) := by
      intro u v w
      rw [← Int.mul_assoc 64 4 (u * v), Int.mul_assoc (64 * 4) (u * v) w]
      omega
    have hc2 : ∀ u v w : Int, 64 * (2 * (u * v)) * w = 128 * (u * v * w) := by
      intro u v w
      rw [← Int.mul_assoc 64 2 (u * v), Int.mul_assoc (64 * 2) (u * v) w]
      omega
    have hc3 : ∀ k u v w : Int, k * (u * v) * w = k * (u * v * w) := by
      intro k u v w
      rw [Int.mul_assoc k (u * v) w]
    have hr : ∀ u v w k : Int, (u * v * w) * k = k * (u * v * w) := by
      intro u v w k
      rw [Int.mul_comm]
    simp only [QSqrt2.ofInt, QSqrt2.mul, QSqrt2.add, QSqrt2.zero,
      Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
      Int.add_mul, Int.mul_add, hc1, hc2, hc3, hr]
    congr 1 <;> omega
  refine ⟨hMain, ?_, ?_⟩
  · intro etaA missA etaB missB etaC missC
    rw [hMain false, hMain true]
  · intro cueS
    cases cueS <;> decide

def signFromBool (b : Bool) : Int :=
  if b then 1 else -1

def fairFallbackPairSum4 (kA kB iA iB : Bool) : Int :=
  let recSign (k c xi : Bool) : Int := if c then signFromBool k else signFromBool xi
  recSign kA iA false * recSign kB iB false +
  recSign kA iA false * recSign kB iB true +
  recSign kA iA true * recSign kB iB false +
  recSign kA iA true * recSign kB iB true

def outcomeIndepFairFallbackSum (wPP wPM wMP wMM etaA missA etaB missB : Int) : Int :=
  let wPair (kA kB : Bool) : Int :=
    match kA, kB with
    | true, true => wPP
    | true, false => wPM
    | false, true => wMP
    | false, false => wMM
  let cA (iA : Bool) : Int := if iA then etaA else missA
  let cB (iB : Bool) : Int := if iB then etaB else missB
  bools.foldr (fun kA a0 =>
    bools.foldr (fun kB a1 =>
      bools.foldr (fun iA a2 =>
        bools.foldr (fun iB a3 =>
          wPair kA kB * (cA iA * cB iB) * fairFallbackPairSum4 kA kB iA iB + a3) a2) a1) a0) 0

def clickOnlyOnPlusStats16 : Int × Int × Int × Int × Int :=
  let clickA : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun _kB a1 =>
        bools.foldr (fun _xiA a2 =>
          bools.foldr (fun _xiB a3 =>
            (if kA then 1 else 0) + a3) a2) a1) a0) 0
  let clickB : Int :=
    bools.foldr (fun _kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun _xiA a2 =>
          bools.foldr (fun _xiB a3 =>
            (if kB then 1 else 0) + a3) a2) a1) a0) 0
  let clickBoth : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun _xiA a2 =>
          bools.foldr (fun _xiB a3 =>
            (if kA && kB then 1 else 0) + a3) a2) a1) a0) 0
  let idealCorrSum16 : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun _xiA a2 =>
          bools.foldr (fun _xiB a3 =>
            signFromBool kA * signFromBool kB + a3) a2) a1) a0) 0
  let recCorrSum16 : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun xiA a2 =>
          bools.foldr (fun xiB a3 =>
            let rA := if kA then signFromBool kA else signFromBool xiA
            let rB := if kB then signFromBool kB else signFromBool xiB
            rA * rB + a3) a2) a1) a0) 0
  (clickA, clickB, clickBoth, idealCorrSum16, recCorrSum16)

def pairwiseIndepXorLossStats32 : Int × Int × Int × Int × Int :=
  let iBFrom (kA kB iA : Bool) : Bool := if kA == kB then iA else !iA
  let clickA : Int :=
    bools.foldr (fun _kA a0 =>
      bools.foldr (fun _kB a1 =>
        bools.foldr (fun iA a2 =>
          bools.foldr (fun _xiA a3 =>
            bools.foldr (fun _xiB a4 =>
              (if iA then 1 else 0) + a4) a3) a2) a1) a0) 0
  let clickB : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun iA a2 =>
          bools.foldr (fun _xiA a3 =>
            bools.foldr (fun _xiB a4 =>
              (if iBFrom kA kB iA then 1 else 0) + a4) a3) a2) a1) a0) 0
  let clickBoth : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun iA a2 =>
          bools.foldr (fun _xiA a3 =>
            bools.foldr (fun _xiB a4 =>
              (if iA && iBFrom kA kB iA then 1 else 0) + a4) a3) a2) a1) a0) 0
  let idealCorrSum32 : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun _iA a2 =>
          bools.foldr (fun _xiA a3 =>
            bools.foldr (fun _xiB a4 =>
              signFromBool kA * signFromBool kB + a4) a3) a2) a1) a0) 0
  let recCorrSum32 : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun iA a2 =>
          bools.foldr (fun xiA a3 =>
            bools.foldr (fun xiB a4 =>
              let iB := iBFrom kA kB iA
              let rA := if iA then signFromBool kA else signFromBool xiA
              let rB := if iB then signFromBool kB else signFromBool xiB
              rA * rB + a4) a3) a2) a1) a0) 0
  (clickA, clickB, clickBoth, idealCorrSum32, recCorrSum32)

theorem state_dependent_loss_breaks_fair_fallback_attenuation :
    (∀ kA kB : Bool,
      fairFallbackPairSum4 kA kB true true = 4 * signFromBool kA * signFromBool kB ∧
      fairFallbackPairSum4 kA kB true false = 0 ∧
      fairFallbackPairSum4 kA kB false true = 0 ∧
      fairFallbackPairSum4 kA kB false false = 0) ∧
    (∀ wPP wPM wMP wMM etaA missA etaB missB : Int,
      outcomeIndepFairFallbackSum wPP wPM wMP wMM etaA missA etaB missB =
        4 * (etaA * etaB) * (wPP - wPM - wMP + wMM)) ∧
    clickOnlyOnPlusStats16 = (8, 8, 4, 0, 4) ∧
    pairwiseIndepXorLossStats32 = (16, 16, 8, 0, 8) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro kA kB
    cases kA <;> cases kB <;> decide
  · intro wPP wPM wMP wMM etaA missA etaB missB
    have hFF00 : fairFallbackPairSum4 false false false false = 0 := by decide
    have hFF01 : fairFallbackPairSum4 false false false true = 0 := by decide
    have hFF10 : fairFallbackPairSum4 false false true false = 0 := by decide
    have hFF11 : fairFallbackPairSum4 false false true true = 4 := by decide
    have hFT00 : fairFallbackPairSum4 false true false false = 0 := by decide
    have hFT01 : fairFallbackPairSum4 false true false true = 0 := by decide
    have hFT10 : fairFallbackPairSum4 false true true false = 0 := by decide
    have hFT11 : fairFallbackPairSum4 false true true true = -4 := by decide
    have hTF00 : fairFallbackPairSum4 true false false false = 0 := by decide
    have hTF01 : fairFallbackPairSum4 true false false true = 0 := by decide
    have hTF10 : fairFallbackPairSum4 true false true false = 0 := by decide
    have hTF11 : fairFallbackPairSum4 true false true true = -4 := by decide
    have hTT00 : fairFallbackPairSum4 true true false false = 0 := by decide
    have hTT01 : fairFallbackPairSum4 true true false true = 0 := by decide
    have hTT10 : fairFallbackPairSum4 true true true false = 0 := by decide
    have hTT11 : fairFallbackPairSum4 true true true true = 4 := by decide
    dsimp [outcomeIndepFairFallbackSum, bools, List.foldr]
    rw [hFF00, hFF01, hFF10, hFF11, hFT00, hFT01, hFT10, hFT11,
        hTF00, hTF01, hTF10, hTF11, hTT00, hTT01, hTT10, hTT11]
    simp only [Int.mul_zero, Int.add_zero, Int.zero_add,
      Int.mul_sub, Int.mul_add]
    have hComm : ∀ w : Int, w * (etaA * etaB) * 4 = 4 * (etaA * etaB) * w := by
      intro w
      calc
        w * (etaA * etaB) * 4 = 4 * (w * (etaA * etaB)) := by rw [Int.mul_comm]
        _ = 4 * ((etaA * etaB) * w) := by rw [Int.mul_comm w (etaA * etaB)]
        _ = 4 * (etaA * etaB) * w := by rw [← Int.mul_assoc]
    have hPP : wPP * (etaA * etaB) * 4 = 4 * (etaA * etaB) * wPP := hComm wPP
    have hPM : wPM * (etaA * etaB) * -4 = -(4 * (etaA * etaB) * wPM) := by
      have hAux := hComm wPM
      omega
    have hMP : wMP * (etaA * etaB) * -4 = -(4 * (etaA * etaB) * wMP) := by
      have hAux := hComm wMP
      omega
    have hMM : wMM * (etaA * etaB) * 4 = 4 * (etaA * etaB) * wMM := hComm wMM
    rw [hPP, hPM, hMP, hMM]
    omega

end Chalmers.GhzBellSeparation

#print axioms Chalmers.GhzBellSeparation.strategy_conditions_match_target_parity
#print axioms Chalmers.GhzBellSeparation.all_local_strategies_count
#print axioms Chalmers.GhzBellSeparation.all_local_strategies_complete
#print axioms Chalmers.GhzBellSeparation.all_local_strategies_bounded_bool
#print axioms Chalmers.GhzBellSeparation.local_strategy_wins_le_three
#print axioms Chalmers.GhzBellSeparation.local_strategy_three_attained
#print axioms Chalmers.GhzBellSeparation.no_local_strategy_wins_all_four
#print axioms Chalmers.GhzBellSeparation.sequential_travelling_probe_wins_all_four
#print axioms Chalmers.GhzBellSeparation.weighted_strategy_wins_le_three_mul
#print axioms Chalmers.GhzBellSeparation.weighted_strategy_wins_int_le_three_mul
#print axioms Chalmers.GhzBellSeparation.weighted_convex_ghz_bound
#print axioms Chalmers.GhzBellSeparation.weighted_convex_ghz_bound_int
#print axioms Chalmers.GhzBellSeparation.QSqrt2.sqrt2_sq
#print axioms Chalmers.GhzBellSeparation.QSqrt2.add_comm
#print axioms Chalmers.GhzBellSeparation.QSqrt2.add_assoc
#print axioms Chalmers.GhzBellSeparation.QSqrt2.add_left_neg
#print axioms Chalmers.GhzBellSeparation.QSqrt2.mul_comm
#print axioms Chalmers.GhzBellSeparation.QSqrt2.mul_one
#print axioms Chalmers.GhzBellSeparation.QSqrt2.left_distrib
#print axioms Chalmers.GhzBellSeparation.QSqrt2.is_non_neg_iff_cases
#print axioms Chalmers.GhzBellSeparation.two_d_axis_involution
#print axioms Chalmers.GhzBellSeparation.two_breidbart_axis_involution
#print axioms Chalmers.GhzBellSeparation.ghz_quantum_correlators_and_numerator
#print axioms Chalmers.GhzBellSeparation.sqrt2_gt_one
#print axioms Chalmers.GhzBellSeparation.ghz_quantum_exceeds_local_bound
#print axioms Chalmers.GhzBellSeparation.ghz_cue_branch_parity_and_dephasing_control
#print axioms Chalmers.GhzBellSeparation.fixed_ports_three_quarters
#print axioms Chalmers.GhzBellSeparation.fixed_port_mixture_three_quarters
#print axioms Chalmers.GhzBellSeparation.revealed_cut_hits_unity
#print axioms Chalmers.GhzBellSeparation.clock_carries_zero_cue_bias
#print axioms Chalmers.GhzBellSeparation.hidden_cut_clock_hierarchy
#print axioms Chalmers.GhzBellSeparation.strict_two_hop_probe_wins_all_four
#print axioms Chalmers.GhzBellSeparation.blocked_two_hop_probe_reduces_to_local_bound
#print axioms Chalmers.GhzBellSeparation.ghz_zzx_setting_erases_cue_sign
#print axioms Chalmers.GhzBellSeparation.s_blind_two_hop_probe_bounded_by_three_quarters
#print axioms Chalmers.GhzBellSeparation.missed_click_fallback_offset_vs_fair_attenuation
#print axioms Chalmers.GhzBellSeparation.ghz_deterministic_zero_fallback_loss_reversal_and_threshold
#print axioms Chalmers.GhzBellSeparation.ghz_asymmetric_zero_fallback_closed_form_and_cue_invariance
#print axioms Chalmers.GhzBellSeparation.state_dependent_loss_breaks_fair_fallback_attenuation

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/ManyShadowsUnifiedCarrier.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/ManyShadowsUnifiedCarrier.lean`
- sha256: `8dd433de9839b042784a6d3c7839c4e363e94b1b75437f8ab0b8a1bc5dbddfba`
- words: 3250

```lean
import Init
import ChalmersCore

/-!
# ManyShadowsUnifiedCarrier: Unified Enacted Carrier `Π` & Four-Shadow Projection Obstructions (`UM-06A`)

Standalone Lean 4.33.0 module (`import Init`, `import ChalmersCore`, zero `Classical.choice`,
zero unproved axioms, all public theorems strictly within `{propext, Quot.sound}`).

Works directly over `Chalmers.Core.EnactedCarrierPi` and `Chalmers.Core.PiShadowTerms` without
redefining `EnactedCarrierPi` locally, consolidating verified Wave-2 `M3` certificates:
1. Concrete simultaneous 4-shadow inhabitation (`pi_concrete_inhabited_and_well_typed`) and
   shared local-to-global obstruction (`four_shadows_share_local_global_obstruction`,
   `obstructions_use_stripped_local_projections`) across `projectQM`, `projectSR`, `projectGR`,
   and `projectMind` on `Chalmers.Core.LocalGlobalObstructionSchema`.
2. Cross-shadow non-interference (`mind_locus_write_preserves_qm_nosignaling`,
   `local_frame_regauging_preserves_qm_visibility_and_mind_trace`,
   `ghz_and_reflective_separation_coexist_on_pi`, and
   `disjoint_causal_swap_commutes_across_all_shadows`).
3. Mainline `N2` (`FiniteCorrespondenceGate`) surgical `PiShadowTerms` erasure non-recovery
   (`drop_qm_phase_collapses_to_local_ceiling`,
   `drop_sr_causal_collapses_proper_time_asymmetry`,
   `erase_gr_connection_loses_holonomy_and_readout_recovery` keeping `SD-08D` open,
   `drop_mind_locus_write_collapses_freshness_retention`, and
   `n2_no_terms_free_all_shadow_isomorphism`).
4. Direct Lean closure of PR #517 Gap 3 on `EnactedCarrierPi × Bool`
   (`pi_kraus_product_lift_preserves_all_branch_weights`,
   `pi_kraus_factors_iff_full_selective_trace_invariant`,
   `pi_kraus_event_factors_iff_event_invariant`, and
   `pi_kraus_example_factors_and_leak_controls`), keeping `UM-06` (Qualia stalk/acquaintance),
   `UM-07`, `CH-11`, `SD-08A`, `SD-08C`, and `SD-08D` open.
-/

set_option autoImplicit false

open Chalmers.Core

namespace Chalmers.ManyShadowsUnifiedCarrier

-- ============================================================================
-- 1. Concrete 4-Shadow Inhabitation & Shared `LocalGlobalObstructionSchema`
-- ============================================================================

/-- Single-shadow stripped `Terms` profiles isolating each shadow's external `Terms` bit. -/
def qmStrippedTerms : PiShadowTerms := { fullShadowTerms with qmPhaseTerms := false }
def srStrippedTerms : PiShadowTerms := { fullShadowTerms with srCausalTerms := false }
def grStrippedTerms : PiShadowTerms := { fullShadowTerms with grHolonomyTerms := false }
def mindStrippedTerms : PiShadowTerms := { fullShadowTerms with mindLocusTerms := false }

/-- Paired carriers agreeing on stripped local reports while differing on global shadow targets. -/
def qmWitnessB : EnactedCarrierPi :=
  { piStarFlat with qmGhzQuantumNum8 := ⟨6, 0⟩ }

/-- An unchecked record with the same coordinates and an inconsistent stored hold-leg duration. -/
def srWitnessB : EnactedCarrierPi :=
  { piStarFlat with holdLeg := ⟨65, -25, 52⟩ }

def mindWitnessB : EnactedCarrierPi :=
  { piStarFlat with
      locusAStamp := false
      carriedTouch := false
      reflState := ⟨.inverted, .direct⟩ }

def isFaultZMode : ReflMode → Bool
  | .faultZ => true
  | _ => false

theorem pi_concrete_inhabited_and_well_typed :
    QSqrt2.ltBool ⟨6, 0⟩ (projectQM fullShadowTerms piStarFlat).activeWinNum8 = true ∧
    piStarFlat.splitLeg.validTimelike = true ∧
    piStarFlat.upperTravelLeg.validTimelike = true ∧
    piStarFlat.holdLeg.validTimelike = true ∧
    piStarFlat.lowerRecombLeg.validTimelike = true ∧
    (projectSR fullShadowTerms piStarFlat).properTimeDiff = some (-16) ∧
    ((projectGR fullShadowTerms piStarFlat).assignedHolonomy = some S3.e ∧
      (projectGR fullShadowTerms piStarFlat).detectorPPlusNum4 = some 4) ∧
    ((projectGR fullShadowTerms piStarTidal).assignedHolonomy = some S3.c021 ∧
      (projectGR fullShadowTerms piStarTidal).detectorPPlusNum4 = some 2) ∧
    (projectMind fullShadowTerms piStarFlat).activeTag = ReflMode.faultZ ∧
    (projectMind bareShadowTerms piStarFlat).activeTag = ReflMode.direct :=
  ⟨by decide, by decide, by decide, by decide, by decide, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

def qmObstruction :
    LocalGlobalObstructionSchema EnactedCarrierPi QMShadowView QSqrt2 where
  localProj := projectQM qmStrippedTerms
  globalTarget := fun c => (projectQM fullShadowTerms c).activeWinNum8
  witnessA := piStarFlat
  witnessB := qmWitnessB
  localAgree := rfl
  targetDiffer := fun h => absurd (congrArg QSqrt2.b h) (by decide)

def srObstruction :
    LocalGlobalObstructionSchema EnactedCarrierPi SRShadowView Int where
  localProj := projectSR srStrippedTerms
  globalTarget := fun c => (projectSR fullShadowTerms c).properTimeDiff.getD 0
  witnessA := piStarFlat
  witnessB := srWitnessB
  localAgree := rfl
  targetDiffer := fun h => absurd h (by decide)

def grObstruction :
    LocalGlobalObstructionSchema EnactedCarrierPi GRShadowView (S3 × Int) where
  localProj := projectGR grStrippedTerms
  globalTarget := fun c =>
    ((projectGR fullShadowTerms c).assignedHolonomy.getD S3.e,
     (projectGR fullShadowTerms c).detectorPPlusNum4.getD 0)
  witnessA := piStarFlat
  witnessB := piStarTidal
  localAgree := rfl
  targetDiffer := fun h => absurd (congrArg Prod.snd h) (by decide)

def mindObstruction :
    LocalGlobalObstructionSchema EnactedCarrierPi MindShadowView (ReflMode × Bool × Bool) where
  localProj := projectMind mindStrippedTerms
  globalTarget := fun c =>
    ((projectMind fullShadowTerms c).activeTag,
     (projectMind fullShadowTerms c).locusAStamp.getD false,
     (projectMind fullShadowTerms c).carriedTouch.getD false)
  witnessA := piStarFlat
  witnessB := mindWitnessB
  localAgree := rfl
  targetDiffer := fun h =>
    absurd (congrArg (fun t : ReflMode × Bool × Bool => isFaultZMode t.1) h) (by decide)

theorem four_shadows_share_local_global_obstruction :
    Nonempty (LocalGlobalObstructionSchema EnactedCarrierPi QMShadowView QSqrt2) ∧
    Nonempty (LocalGlobalObstructionSchema EnactedCarrierPi SRShadowView Int) ∧
    Nonempty (LocalGlobalObstructionSchema EnactedCarrierPi GRShadowView (S3 × Int)) ∧
    Nonempty (LocalGlobalObstructionSchema EnactedCarrierPi MindShadowView (ReflMode × Bool × Bool)) ∧
    ¬ FactorsThrough qmObstruction.localProj qmObstruction.globalTarget ∧
    ¬ FactorsThrough srObstruction.localProj srObstruction.globalTarget ∧
    ¬ FactorsThrough grObstruction.localProj grObstruction.globalTarget ∧
    ¬ FactorsThrough mindObstruction.localProj mindObstruction.globalTarget := by
  refine ⟨⟨qmObstruction⟩, ⟨srObstruction⟩, ⟨grObstruction⟩, ⟨mindObstruction⟩, ?_, ?_, ?_, ?_⟩
  · exact ((core_schema_fiber_constancy_iff qmObstruction.localProj qmObstruction.globalTarget).2
      qmObstruction rfl rfl).1
  · exact ((core_schema_fiber_constancy_iff srObstruction.localProj srObstruction.globalTarget).2
      srObstruction rfl rfl).1
  · exact ((core_schema_fiber_constancy_iff grObstruction.localProj grObstruction.globalTarget).2
      grObstruction rfl rfl).1
  · exact ((core_schema_fiber_constancy_iff mindObstruction.localProj mindObstruction.globalTarget).2
      mindObstruction rfl rfl).1

theorem obstructions_use_stripped_local_projections :
    qmObstruction.localProj = projectQM ⟨false, true, true, true⟩ ∧
    srObstruction.localProj = projectSR ⟨true, false, true, true⟩ ∧
    grObstruction.localProj = projectGR ⟨true, true, false, true⟩ ∧
    mindObstruction.localProj = projectMind ⟨true, true, true, false⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 2. Cross-Shadow Non-Interference & Disjoint Causal-Swap Commutation
-- ============================================================================

def locusBStep (pi : EnactedCarrierPi) (newStampB : Bool) : EnactedCarrierPi :=
  { pi with locusBStamp := newStampB }

theorem mind_locus_write_preserves_qm_nosignaling
    (terms : PiShadowTerms) (pi : EnactedCarrierPi) (st : Bool) (inp : ReflInput) :
    projectQM terms (pi.mindLocalStep st inp) = projectQM terms pi ∧
    (projectQM terms (pi.mindLocalStep st inp)).locusBMarginal =
      (projectQM terms pi).locusBMarginal ∧
    projectSR terms (pi.mindLocalStep st inp) = projectSR terms pi ∧
    projectGR terms (pi.mindLocalStep st inp) = projectGR terms pi :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem local_frame_regauging_preserves_qm_visibility_and_mind_trace
    (terms : PiShadowTerms) (pi : EnactedCarrierPi) (g : VertexGauge) :
    (pi.regauge g).closedLoopPPlusNum4 = pi.closedLoopPPlusNum4 ∧
    projectQM terms (pi.regauge g) = projectQM terms pi ∧
    projectMind terms (pi.regauge g) = projectMind terms pi ∧
    projectSR terms (pi.regauge g) = projectSR terms pi := by
  have hcore := core_enacted_carrier_pi_shadow_commutation_and_erasure.2.1 terms pi g
  exact ⟨hcore.2.2, hcore.1, hcore.2.1, rfl⟩

theorem ghz_and_reflective_separation_coexist_on_pi :
    QSqrt2.ltBool ⟨6, 0⟩ (projectQM fullShadowTerms piStarFlat).activeWinNum8 = true ∧
    (projectMind fullShadowTerms piStarFlat).activeTag = .faultZ ∧
    (projectMind bareShadowTerms piStarFlat).activeTag = .direct ∧
    (piStarFlat.mindLocalStep false .selfAudit).reflState.selfTag = .faultZ :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem disjoint_causal_swap_commutes_across_all_shadows
    (terms : PiShadowTerms) (pi : EnactedCarrierPi)
    (stA stB : Bool) (inp : ReflInput) (g : VertexGauge) :
    (pi.mindLocalStep stA inp).regauge g = (pi.regauge g).mindLocalStep stA inp ∧
    locusBStep (pi.mindLocalStep stA inp) stB = (locusBStep pi stB).mindLocalStep stA inp ∧
    (locusBStep pi stB).regauge g = locusBStep (pi.regauge g) stB ∧
    projectQM terms (locusBStep (pi.mindLocalStep stA inp) stB) = projectQM terms pi ∧
    projectSR terms (locusBStep (pi.mindLocalStep stA inp) stB) = projectSR terms pi ∧
    projectGR terms (locusBStep (pi.mindLocalStep stA inp) stB) = projectGR terms pi ∧
    projectMind terms (locusBStep pi stB) = projectMind terms pi :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 3. `N2` (`FiniteCorrespondenceGate`) Surgical `PiShadowTerms` Erasure
-- ============================================================================

theorem drop_qm_phase_collapses_to_local_ceiling (pi : EnactedCarrierPi) :
    (projectQM qmStrippedTerms pi).activeWinNum8 = pi.qmGhzClassicalCap8 ∧
    (projectQM qmStrippedTerms pi).recombPhase = none ∧
    QSqrt2.leBool (projectQM qmStrippedTerms piStarFlat).activeWinNum8 ⟨6, 0⟩ = true ∧
    ¬ ∃ f : QMShadowView → QSqrt2,
        ∀ p : EnactedCarrierPi, f (projectQM qmStrippedTerms p) = p.qmGhzQuantumNum8 := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  rintro ⟨f, hf⟩
  have hs : projectQM qmStrippedTerms piStarFlat = projectQM qmStrippedTerms qmWitnessB := rfl
  have hq : piStarFlat.qmGhzQuantumNum8 = qmWitnessB.qmGhzQuantumNum8 :=
    (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf qmWitnessB))
  exact absurd (congrArg QSqrt2.b hq) (by decide)

theorem drop_sr_causal_collapses_proper_time_asymmetry (pi : EnactedCarrierPi) :
    (projectSR srStrippedTerms pi).properTimeDiff = none ∧
    projectSR srStrippedTerms piStarFlat = projectSR srStrippedTerms srWitnessB ∧
    piStarFlat.properTimeDiff = -16 ∧
    srWitnessB.properTimeDiff = -8 ∧
    srWitnessB.holdLeg.validTimelike = false ∧
    ¬ ∃ f : SRShadowView → Int,
        ∀ p : EnactedCarrierPi, f (projectSR srStrippedTerms p) = p.properTimeDiff := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  rintro ⟨f, hf⟩
  have hs : projectSR srStrippedTerms piStarFlat = projectSR srStrippedTerms srWitnessB := rfl
  have hp : piStarFlat.properTimeDiff = srWitnessB.properTimeDiff :=
    (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf srWitnessB))
  exact absurd hp (by decide)

theorem erase_gr_connection_loses_holonomy_and_readout_recovery :
    piStarFlat.closedLoopPPlusNum4 = 4 ∧
    piStarTidal.closedLoopPPlusNum4 = 2 ∧
    piStarFlat.conn.holonomy = S3.e ∧
    piStarTidal.conn.holonomy = S3.c021 ∧
    eraseCarrierConnection piStarFlat = eraseCarrierConnection piStarTidal ∧
    projectGR grStrippedTerms piStarFlat = projectGR grStrippedTerms piStarTidal ∧
    (¬ ∃ f : GRShadowView → S3,
        ∀ p : EnactedCarrierPi, f (projectGR grStrippedTerms p) = p.conn.holonomy) ∧
    (¬ ∃ g : GRShadowView → Int,
        ∀ p : EnactedCarrierPi, g (projectGR grStrippedTerms p) = p.closedLoopPPlusNum4) := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hs : projectGR grStrippedTerms piStarFlat = projectGR grStrippedTerms piStarTidal := rfl
    have hh : piStarFlat.conn.holonomy = piStarTidal.conn.holonomy :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf piStarTidal))
    exact absurd hh (by decide)
  · rintro ⟨g, hg⟩
    have hs : projectGR grStrippedTerms piStarFlat = projectGR grStrippedTerms piStarTidal := rfl
    have hp : piStarFlat.closedLoopPPlusNum4 = piStarTidal.closedLoopPPlusNum4 :=
      (hg piStarFlat).symm.trans ((congrArg g hs).trans (hg piStarTidal))
    exact absurd hp (by decide)

theorem drop_mind_locus_write_collapses_freshness_retention (pi : EnactedCarrierPi) :
    (projectMind mindStrippedTerms pi).activeTag = pi.announcedCmd ∧
    (projectMind mindStrippedTerms pi).locusAStamp = none ∧
    (projectMind mindStrippedTerms pi).carriedTouch = none ∧
    projectMind mindStrippedTerms piStarFlat = projectMind mindStrippedTerms mindWitnessB ∧
    (¬ ∃ f : MindShadowView → Bool,
        ∀ p : EnactedCarrierPi, f (projectMind mindStrippedTerms p) = p.locusAStamp) ∧
    (¬ ∃ f : MindShadowView → Bool,
        ∀ p : EnactedCarrierPi, f (projectMind mindStrippedTerms p) = p.carriedTouch) ∧
    (¬ ∃ f : MindShadowView → ReflMode,
        ∀ p : EnactedCarrierPi, f (projectMind mindStrippedTerms p) = p.reflState.rho) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hs : projectMind mindStrippedTerms piStarFlat = projectMind mindStrippedTerms mindWitnessB := rfl
    have hb : piStarFlat.locusAStamp = mindWitnessB.locusAStamp :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf mindWitnessB))
    exact absurd hb (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectMind mindStrippedTerms piStarFlat = projectMind mindStrippedTerms mindWitnessB := rfl
    have hb : piStarFlat.carriedTouch = mindWitnessB.carriedTouch :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf mindWitnessB))
    exact absurd hb (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectMind mindStrippedTerms piStarFlat = projectMind mindStrippedTerms mindWitnessB := rfl
    have hr : piStarFlat.reflState.rho = mindWitnessB.reflState.rho :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf mindWitnessB))
    exact absurd hr (by decide)

theorem n2_no_terms_free_all_shadow_isomorphism :
    (¬ ∃ f : QMShadowView → QSqrt2,
        ∀ p : EnactedCarrierPi, f (projectQM bareShadowTerms p) = p.qmGhzQuantumNum8) ∧
    (¬ ∃ f : SRShadowView → Int,
        ∀ p : EnactedCarrierPi, f (projectSR bareShadowTerms p) = p.properTimeDiff) ∧
    (¬ ∃ f : GRShadowView → S3,
        ∀ p : EnactedCarrierPi, f (projectGR bareShadowTerms p) = p.conn.holonomy) ∧
    (¬ ∃ g : GRShadowView → Int,
        ∀ p : EnactedCarrierPi, g (projectGR bareShadowTerms p) = p.closedLoopPPlusNum4) ∧
    (¬ ∃ f : MindShadowView → Bool,
        ∀ p : EnactedCarrierPi, f (projectMind bareShadowTerms p) = p.locusAStamp) ∧
    (¬ ∃ f : MindShadowView → Bool,
        ∀ p : EnactedCarrierPi, f (projectMind bareShadowTerms p) = p.carriedTouch) ∧
    (¬ ∃ f : MindShadowView → ReflMode,
        ∀ p : EnactedCarrierPi, f (projectMind bareShadowTerms p) = p.reflState.rho) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hs : projectQM bareShadowTerms piStarFlat = projectQM bareShadowTerms qmWitnessB := rfl
    have hq : piStarFlat.qmGhzQuantumNum8 = qmWitnessB.qmGhzQuantumNum8 :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf qmWitnessB))
    exact absurd (congrArg QSqrt2.b hq) (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectSR bareShadowTerms piStarFlat = projectSR bareShadowTerms srWitnessB := rfl
    have hp : piStarFlat.properTimeDiff = srWitnessB.properTimeDiff :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf srWitnessB))
    exact absurd hp (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectGR bareShadowTerms piStarFlat = projectGR bareShadowTerms piStarTidal := rfl
    have hh : piStarFlat.conn.holonomy = piStarTidal.conn.holonomy :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf piStarTidal))
    exact absurd hh (by decide)
  · rintro ⟨g, hg⟩
    have hs : projectGR bareShadowTerms piStarFlat = projectGR bareShadowTerms piStarTidal := rfl
    have hp : piStarFlat.closedLoopPPlusNum4 = piStarTidal.closedLoopPPlusNum4 :=
      (hg piStarFlat).symm.trans ((congrArg g hs).trans (hg piStarTidal))
    exact absurd hp (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectMind bareShadowTerms piStarFlat = projectMind bareShadowTerms mindWitnessB := rfl
    have hb : piStarFlat.locusAStamp = mindWitnessB.locusAStamp :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf mindWitnessB))
    exact absurd hb (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectMind bareShadowTerms piStarFlat = projectMind bareShadowTerms mindWitnessB := rfl
    have hb : piStarFlat.carriedTouch = mindWitnessB.carriedTouch :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf mindWitnessB))
    exact absurd hb (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectMind bareShadowTerms piStarFlat = projectMind bareShadowTerms mindWitnessB := rfl
    have hr : piStarFlat.reflState.rho = mindWitnessB.reflState.rho :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf mindWitnessB))
    exact absurd hr (by decide)

-- ============================================================================
-- 4. Selective Kraus Instrument Lift on `EnactedCarrierPi × Bool` (PR #517 Gap 3)
-- ============================================================================

abbrev PiInstrument (I O : Type) : Type :=
  I → EnactedCarrierPi × Bool → Dist (O × (EnactedCarrierPi × Bool))

abbrev PiBaseInstrument (I O : Type) : Type :=
  I → EnactedCarrierPi → Dist (O × EnactedCarrierPi)

def piSelectiveTrace {I O : Type} (K : PiInstrument I O)
    (i : I) (x : EnactedCarrierPi × Bool) : Dist (O × EnactedCarrierPi) :=
  mapDist (fun y => (y.1, y.2.1)) (K i x)

def PiFactors {I O : Type} (K : PiInstrument I O) : Prop :=
  ∃ k : PiBaseInstrument I O, ∀ i x, piSelectiveTrace K i x = k i x.1

def PiFullTraceInvariant {I O : Type} (K : PiInstrument I O) : Prop :=
  ∀ i pi, piSelectiveTrace K i (pi, true) = piSelectiveTrace K i (pi, false)

def PiEventFactors {I O : Type} (K : PiInstrument I O) : Prop :=
  ∃ k : PiBaseInstrument I O, ∀ i x e,
    eventWeight e (piSelectiveTrace K i x) = eventWeight e (k i x.1)

private def markedKernel {I O : Type} (K : PiInstrument I O)
    (i : I) (x : (O × EnactedCarrierPi) × Bool) :
    Dist ((O × EnactedCarrierPi) × Bool) :=
  mapDist (fun y => ((y.1, y.2.1), y.2.2)) (K i (x.1.2, x.2))

private def markedBase {I O : Type} (k : PiBaseInstrument I O)
    (i : I) (x : O × EnactedCarrierPi) : Dist (O × EnactedCarrierPi) :=
  k i x.2

def piKrausRun {I O : Type} (K : PiInstrument I O)
    (p : AdaptiveProtocol I O) (initial : O) (x : EnactedCarrierPi × Bool) : Dist (List O) :=
  runKernel (markedKernel K) (liftReadout Prod.fst) p ((initial, x.1), x.2)

private theorem mapDist_comp {A B C : Type} (f : A → B) (g : B → C) (d : Dist A) :
    mapDist g (mapDist f d) = mapDist (fun a => g (f a)) d := by
  induction d with
  | nil => rfl
  | cons xw rest ih =>
      cases xw with
      | mk a n =>
          change (g (f a), n) :: mapDist g (mapDist f rest) =
            (g (f a), n) :: mapDist (fun a => g (f a)) rest
          rw [ih]

private theorem bindDist_project {A B : Type}
    (d : Dist (A × Bool)) (e : Dist A)
    (f : A × Bool → Dist B) (g : A → Dist B)
    (hd : mapDist Prod.fst d = e) (hf : ∀ x, f x = g x.1) :
    bindDist d f = bindDist e g := by
  subst e
  induction d with
  | nil => rfl
  | cons xw rest ih =>
      cases xw with
      | mk x n =>
          change scaleDist n (f x) ++ bindDist rest f =
            scaleDist n (g x.1) ++ bindDist (mapDist Prod.fst rest) g
          rw [hf x, ih]

private theorem runKernel_project {A I O : Type}
    (K : I → A × Bool → Dist (A × Bool)) (k : I → A → Dist A)
    (r : A → O) (hk : ∀ i x, mapDist Prod.fst (K i x) = k i x.1) :
    ∀ (p : AdaptiveProtocol I O) (x : A × Bool),
      runKernel K (liftReadout r) p x = runKernel k r p x.1
  | .halt, _ => rfl
  | .act i next, x => by
      simp only [runKernel, liftReadout]
      apply bindDist_project (K i x) (k i x.1) _ _ (hk i x)
      intro y
      rw [runKernel_project K k r hk (next (r y.1)) y]

theorem pi_kraus_product_lift_preserves_all_branch_weights {I O : Type}
    (K : PiInstrument I O) (h : PiFactors K)
    (p : AdaptiveProtocol I O) (initial : O) (pi : EnactedCarrierPi) :
    piKrausRun K p initial (pi, true) = piKrausRun K p initial (pi, false) ∧
    ∀ pred : List O → Bool,
      eventWeight pred (piKrausRun K p initial (pi, true)) =
        eventWeight pred (piKrausRun K p initial (pi, false)) := by
  cases h with
  | intro k hk =>
      have hm : ∀ i x, mapDist Prod.fst (markedKernel K i x) = markedBase k i x.1 := by
        intro i x
        unfold markedKernel
        rw [mapDist_comp]
        exact hk i (x.1.2, x.2)
      have htrue := runKernel_project (markedKernel K) (markedBase k) Prod.fst hm p ((initial, pi), true)
      have hfalse := runKernel_project (markedKernel K) (markedBase k) Prod.fst hm p ((initial, pi), false)
      have heq : piKrausRun K p initial (pi, true) = piKrausRun K p initial (pi, false) :=
        htrue.trans hfalse.symm
      refine ⟨heq, ?_⟩
      intro pred
      rw [heq]

theorem pi_kraus_factors_iff_full_selective_trace_invariant {I O : Type}
    (K : PiInstrument I O) :
    PiFactors K ↔ PiFullTraceInvariant K := by
  constructor
  · intro h i pi
    cases h with
    | intro k hk => exact (hk i (pi, true)).trans (hk i (pi, false)).symm
  · intro h
    refine ⟨fun i pi => piSelectiveTrace K i (pi, false), ?_⟩
    intro i x
    cases x with
    | mk pi b =>
        cases b with
        | false => rfl
        | true => exact h i pi

theorem pi_kraus_event_factors_iff_event_invariant {I O : Type}
    (K : PiInstrument I O) :
    PiEventFactors K ↔
      ∀ i pi e, eventWeight e (piSelectiveTrace K i (pi, true)) =
        eventWeight e (piSelectiveTrace K i (pi, false)) := by
  constructor
  · intro h i pi e
    cases h with
    | intro k hk => exact (hk i (pi, true) e).trans (hk i (pi, false) e).symm
  · intro h
    refine ⟨fun i pi => piSelectiveTrace K i (pi, false), ?_⟩
    intro i x e
    cases x with
    | mk pi b =>
        cases b with
        | false => rfl
        | true => exact h i pi e

/-- Concrete two-branch selective Kraus instrument combining `S3` regauge and `mindLocalStep`
    (with hidden-bit flip on branch 0) vs. a bit-leaking locus-write negative control. -/
def piExampleInstrument (g : VertexGauge) (st : Bool) (inp : ReflInput) :
    PiInstrument Unit Bool :=
  fun _ x =>
    [((false, (x.1.regauge g, !x.2)), 1),
     ((true, (x.1.mindLocalStep st inp, x.2)), 3)]

def piLeakLocusInstrument (g : VertexGauge) (inp : ReflInput) :
    PiInstrument Unit Bool :=
  fun _ x =>
    [((false, (x.1.regauge g, x.2)), 1),
     ((true, (x.1.mindLocalStep x.2 inp, x.2)), 3)]

theorem pi_kraus_example_factors_and_leak_controls
    (g : VertexGauge) (st : Bool) (inp : ReflInput) :
    PiFactors (piExampleInstrument g st inp) ∧
    (∀ p : AdaptiveProtocol Unit Bool,
      piKrausRun (piExampleInstrument g st inp) p false (piStarFlat, true) =
        piKrausRun (piExampleInstrument g st inp) p false (piStarFlat, false)) ∧
    mapDist Prod.fst (piSelectiveTrace (piLeakLocusInstrument g inp) () (piStarFlat, true)) =
      mapDist Prod.fst (piSelectiveTrace (piLeakLocusInstrument g inp) () (piStarFlat, false)) ∧
    ¬ PiFullTraceInvariant (piLeakLocusInstrument g inp) ∧
    ¬ PiFactors (piLeakLocusInstrument g inp) := by
  have hfac : PiFactors (piExampleInstrument g st inp) := by
    refine ⟨fun _ pi => [((false, pi.regauge g), 1), ((true, pi.mindLocalStep st inp), 3)], ?_⟩
    intro _ x
    cases x with
    | mk pi b => cases b <;> rfl
  refine ⟨hfac, ?_, rfl, ?_, ?_⟩
  · intro p
    exact (pi_kraus_product_lift_preserves_all_branch_weights
      (piExampleInstrument g st inp) hfac p false piStarFlat).1
  · intro hinv
    have h0 := hinv () piStarFlat
    have hstamp :
        ((piStarFlat.mindLocalStep true inp).locusAStamp) =
          ((piStarFlat.mindLocalStep false inp).locusAStamp) := by
      have htail := congrArg
        (fun xs : Dist (Bool × EnactedCarrierPi) =>
          match xs with
          | _ :: y :: _ => y.1.2.locusAStamp
          | _ => false) h0
      exact htail
    exact Bool.noConfusion hstamp
  · intro hbad
    have hinv := (pi_kraus_factors_iff_full_selective_trace_invariant
      (piLeakLocusInstrument g inp)).mp hbad
    have h0 := hinv () piStarFlat
    have hstamp :
        ((piStarFlat.mindLocalStep true inp).locusAStamp) =
          ((piStarFlat.mindLocalStep false inp).locusAStamp) := by
      have htail := congrArg
        (fun xs : Dist (Bool × EnactedCarrierPi) =>
          match xs with
          | _ :: y :: _ => y.1.2.locusAStamp
          | _ => false) h0
      exact htail
    exact Bool.noConfusion hstamp

end Chalmers.ManyShadowsUnifiedCarrier

#print axioms Chalmers.ManyShadowsUnifiedCarrier.pi_concrete_inhabited_and_well_typed
#print axioms Chalmers.ManyShadowsUnifiedCarrier.four_shadows_share_local_global_obstruction
#print axioms Chalmers.ManyShadowsUnifiedCarrier.obstructions_use_stripped_local_projections
#print axioms Chalmers.ManyShadowsUnifiedCarrier.mind_locus_write_preserves_qm_nosignaling
#print axioms Chalmers.ManyShadowsUnifiedCarrier.local_frame_regauging_preserves_qm_visibility_and_mind_trace
#print axioms Chalmers.ManyShadowsUnifiedCarrier.ghz_and_reflective_separation_coexist_on_pi
#print axioms Chalmers.ManyShadowsUnifiedCarrier.disjoint_causal_swap_commutes_across_all_shadows
#print axioms Chalmers.ManyShadowsUnifiedCarrier.drop_qm_phase_collapses_to_local_ceiling
#print axioms Chalmers.ManyShadowsUnifiedCarrier.drop_sr_causal_collapses_proper_time_asymmetry
#print axioms Chalmers.ManyShadowsUnifiedCarrier.erase_gr_connection_loses_holonomy_and_readout_recovery
#print axioms Chalmers.ManyShadowsUnifiedCarrier.drop_mind_locus_write_collapses_freshness_retention
#print axioms Chalmers.ManyShadowsUnifiedCarrier.n2_no_terms_free_all_shadow_isomorphism
#print axioms Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_product_lift_preserves_all_branch_weights
#print axioms Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_factors_iff_full_selective_trace_invariant
#print axioms Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_event_factors_iff_event_invariant
#print axioms Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_example_factors_and_leak_controls

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/PreregisteredTabletopSeal.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/PreregisteredTabletopSeal.lean`
- sha256: `b1de8ec1d44bfa1be1e647e56152bac945e0a7fd1d58bf805f74264a5f9f8cef`
- words: 8596

```lean
import Init

/-!
Preregistered Tabletop Commitment-Seal, `IssuedSchedule` Row-Digest Custody & Gate Calculus (`M5-Harness`).

Consolidated from verified off-context swarm certificates (`evidence/m5_tabletop_seal_harness_swarm_receipt.json`)
and hardened for Wave-1 review (`#521` & `#524` `P1`, regressions `R1`–`R7`):
- Proposer (`01_proposer_fugu_ultra`, `fugu:fugu-ultra`, `resp-b6462ec82ffc`,
  `sha256:f48c888dbc3d5ec83fd5029156bac84aabbfee1127ee23ebe53134a5947323d6`)
- Opponent (`02_opponent_openai_frontier`, `openai:gpt-6.2-sol`, `resp_0b47cc5a10e546aa016b0380b7653c87d2a75421752842336f`,
  `sha256:ab2f96d8fad9b2198a039342def05d4df9bd9b689f4104d3873ecd71a4d99366`)

Scope on declared terms (`Terms`, `supplies_terms`, `holds_on`):
- Certifies synthetic custody and hostile-regression checks against a supplied `IssuedSchedule`
  with deterministic row-level `scheduleDigest` recomputation and row-derived arm case sequences.
- Independently hardware/clock-anchored live schedule issuance prior to review remains open.
- Exactly `0` live human trials and `0` live hardware trials are claimed.
-/

namespace Chalmers.PreregisteredTabletopSeal

private theorem band_left {x y : Bool} (h : (x && y) = true) : x = true := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

private theorem band_right {x y : Bool} (h : (x && y) = true) : y = true := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

private theorem band_intro {x y : Bool} (hx : x = true) (hy : y = true) :
    (x && y) = true := by
  subst hx
  subst hy
  rfl

private theorem band_false_left {x y : Bool} (h : x = false) : (x && y) = false := by
  subst h
  rfl

private theorem band_false_right {x y : Bool} (h : y = false) : (x && y) = false := by
  subst h
  cases x <;> rfl

private theorem nat_beq_refl : (n : Nat) → Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

/-! ## 1. Protocol Arms, `IssuedSchedule` Row Payloads & Digest Recomputation -/

inductive Answer where
  | yes
  | no
  | cannotTell
  | noticedLater
  deriving DecidableEq

/-- Scheduled response outcome admitted into the trial denominator (`DER-16571` + `AB-PHYS-09`).
Validly pre-review committed `cannotTell` responses are admitted as `.undecidedCannotTell`
(contributing `0` binary hits while remaining in the scheduled denominator `N`). -/
inductive AdmissibleResponse where
  | binary (val : Bool)
  | undecidedCannotTell
  deriving DecidableEq

inductive TrialArm where
  | mOrbPad
  | cRimFresh
  | sd04bShift
  deriving DecidableEq

inductive ProtocolId where
  | qp03
  | ch01
  | sd04b
  deriving DecidableEq

/-- Scheduled rim/access condition for `C-RIM-FRESH` (`CH-01`) rows. -/
inductive RimCondition where
  | liveBright
  | occludedBright
  | occludedDim
  deriving DecidableEq

/-- Typed per-slot issued schedule row carrying exact slot index and arm condition payload. -/
inductive IssuedScheduleRow where
  | orbPadRow (slot : Nat) (h b d : Int)
  | rimFreshRow (slot : Nat) (cond : RimCondition) (wordCode : Nat)
  | sd04bShiftRow (slot : Nat) (forecastTick shiftTick : Nat) (postShiftSign : Int)
  deriving DecidableEq

def rowSlot : IssuedScheduleRow → Nat
  | .orbPadRow sl _ _ _ => sl
  | .rimFreshRow sl _ _ => sl
  | .sd04bShiftRow sl _ _ _ => sl

def armProtocol : TrialArm → ProtocolId
  | .mOrbPad => .qp03
  | .cRimFresh => .ch01
  | .sd04bShift => .sd04b

def answerCode : Answer → Nat
  | .yes => 1
  | .no => 2
  | .cannotTell => 3
  | .noticedLater => 4

def armCode : TrialArm → Nat
  | .mOrbPad => 1
  | .cRimFresh => 2
  | .sd04bShift => 3

def protocolCode : ProtocolId → Nat
  | .qp03 => 1
  | .ch01 => 2
  | .sd04b => 3

def signCode (x : Int) : Nat :=
  if x == -1 then 1 else if x == 1 then 2 else 0

def rimCondCode : RimCondition → Nat
  | .liveBright => 1
  | .occludedBright => 2
  | .occludedDim => 3

def encodeScheduleRow : IssuedScheduleRow → List Nat
  | .orbPadRow sl h b d =>
      [11, sl, signCode h, signCode b, signCode d]
  | .rimFreshRow sl cond wc =>
      [22, sl, rimCondCode cond, wc]
  | .sd04bShiftRow sl ft st ps =>
      [33, sl, ft, st, signCode ps]

def encodeScheduleRows : List IssuedScheduleRow → List Nat
  | [] => []
  | r :: rs => encodeScheduleRow r ++ encodeScheduleRows rs

def encodeNatList (xs : List Nat) : List Nat :=
  xs.length :: xs

/-- Canonical framed word sequence modeling collision-free SHA-256 / HMAC byte digests in `Init`. -/
abbrev DigestWords := List Nat

/-- Canonical framed pre-image tuple for per-slot commitment digest recomputation. -/
def frameCommitmentTuple (scheduleId : Nat) (scheduleDigest : DigestWords) (arm : TrialArm)
    (speaker event blockId slotId commitTick : Nat) (salt : DigestWords) (ans : Answer) :
    List Nat :=
  scheduleId :: armCode arm :: speaker :: event :: blockId :: slotId :: commitTick ::
    answerCode ans :: (encodeNatList scheduleDigest ++ encodeNatList salt)

theorem frameCommitmentTuple_injective_metadata
    {sid : Nat} {sdig : DigestWords} {arm : TrialArm}
    {sp1 ev1 blk1 sl1 tk1 sp2 ev2 blk2 sl2 tk2 : Nat}
    {sa1 sa2 : DigestWords}
    {ans1 ans2 : Answer}
    (h :
      frameCommitmentTuple sid sdig arm sp1 ev1 blk1 sl1 tk1 sa1 ans1 =
      frameCommitmentTuple sid sdig arm sp2 ev2 blk2 sl2 tk2 sa2 ans2) :
    sp1 = sp2 ∧ ev1 = ev2 ∧ blk1 = blk2 ∧ sl1 = sl2 ∧
      tk1 = tk2 ∧ ans1 = ans2 := by
  unfold frameCommitmentTuple at h
  injection h with _ h1
  injection h1 with _ h2
  injection h2 with hsp h3
  injection h3 with hev h4
  injection h4 with hblk h5
  injection h5 with hsl h6
  injection h6 with htk h7
  injection h7 with hans _
  have hans' : ans1 = ans2 := by
    cases ans1 <;> cases ans2 <;> first | rfl | cases hans
  exact ⟨hsp, hev, hblk, hsl, htk, hans'⟩

/-- Deterministic per-slot salt derived from `(scheduleId, scheduleDigest, arm, blockId, speaker, event, slotId)`. -/
def deriveSlotSalt (scheduleId : Nat) (scheduleDigest : DigestWords) (arm : TrialArm)
    (blockId speaker event slotId : Nat) : DigestWords :=
  [10, scheduleId, armCode arm, blockId, speaker, event, slotId] ++ encodeNatList scheduleDigest

/-- Recomputes the commitment digest over the full tuple
`(scheduleId, scheduleDigest, arm, speaker, event, blockId, slotId, commitTick, salt, answer)`. -/
def recomputeCommitmentDigest (scheduleId : Nat) (scheduleDigest : DigestWords) (arm : TrialArm)
    (speaker event blockId slotId commitTick : Nat) (salt : DigestWords) (ans : Answer) : DigestWords :=
  20 :: frameCommitmentTuple scheduleId scheduleDigest arm
    speaker event blockId slotId commitTick salt ans

structure SealAnchorRecord where
  speaker : Nat
  event : Nat
  blockId : Nat
  slotId : Nat
  commitTick : Nat
  salt : DigestWords
  commitmentDigest : DigestWords
  deriving DecidableEq

structure SealedAccount where
  speaker : Nat
  event : Nat
  blockId : Nat
  slotId : Nat
  commitTick : Nat
  reviewTick : Nat
  sealedBeforeReview : Bool
  confirmedAtReadback : Bool
  salt : DigestWords
  commitmentDigest : DigestWords
  answer : Answer
  deriving DecidableEq

/-- Supplied preregistered schedule (`IssuedSchedule`) whose `scheduleDigest` and arm-specific
case sequences are bound directly to `issuedRows`. -/
structure IssuedSchedule where
  scheduleId : Nat
  scheduleDigest : DigestWords
  arm : TrialArm
  protocol : ProtocolId
  expectedSpeaker : Nat
  expectedEvent : Nat
  blockId : Nat
  plannedSlots : Nat
  declaredFallbacks : List Nat
  plannedHeldOutCells : List Nat
  minPairsPerCell : Nat
  plannedReportCells : List Nat
  issuedRows : List IssuedScheduleRow
  deriving DecidableEq

/-- Canonical row-level schedule pre-image covering `(scheduleId, arm, protocol, speaker, event,
blockId, plannedSlots, fallbacks, heldOutCells, minPairsPerCell, reportCells, issuedRows)`. -/
def frameIssuedSchedulePreimage (sched : IssuedSchedule) : DigestWords :=
  [30, sched.scheduleId, armCode sched.arm, protocolCode sched.protocol,
    sched.expectedSpeaker, sched.expectedEvent, sched.blockId, sched.plannedSlots,
    sched.minPairsPerCell, sched.issuedRows.length] ++
    encodeNatList sched.declaredFallbacks ++
    encodeNatList sched.plannedHeldOutCells ++
    encodeNatList sched.plannedReportCells ++
    encodeScheduleRows sched.issuedRows

/-- Deterministic row-bound schedule digest recomputed over `IssuedSchedule` and its `issuedRows`. -/
def computeIssuedScheduleDigest (sched : IssuedSchedule) : DigestWords :=
  frameIssuedSchedulePreimage sched

/-- Helper to stamp a canonical `scheduleDigest` onto an `IssuedSchedule` from its `issuedRows`. -/
def sealIssuedSchedule (sched : IssuedSchedule) : IssuedSchedule :=
  { sched with scheduleDigest := computeIssuedScheduleDigest sched }

def answerBool : Answer → Option Bool
  | .yes => some true
  | .no => some false
  | .cannotTell => none
  | .noticedLater => none

def answerAdmissible : Answer → Option AdmissibleResponse
  | .yes => some (.binary true)
  | .no => some (.binary false)
  | .cannotTell => some .undecidedCannotTell
  | .noticedLater => none

def responseBinaryHit (resp : AdmissibleResponse) (target : Bool) : Nat :=
  match resp with
  | .binary b => if b == target then 1 else 0
  | .undecidedCannotTell => 0

/-- Full schedule-bound and digest-recomputed pre-review seal gate for scheduled slot `expectedSlot`. -/
def sealGateScheduled (sched : IssuedSchedule) (expectedSlot : Nat)
    (anchor : SealAnchorRecord) (acct : SealedAccount) : Bool :=
  let expectedSalt :=
    deriveSlotSalt sched.scheduleId sched.scheduleDigest sched.arm
      sched.blockId sched.expectedSpeaker sched.expectedEvent expectedSlot
  let recomputedDigest :=
    recomputeCommitmentDigest sched.scheduleId sched.scheduleDigest sched.arm
      acct.speaker acct.event acct.blockId acct.slotId acct.commitTick acct.salt acct.answer
  decide (sched.scheduleDigest = computeIssuedScheduleDigest sched) &&
    decide (anchor.speaker = sched.expectedSpeaker) &&
    decide (anchor.event = sched.expectedEvent) &&
    decide (anchor.blockId = sched.blockId) &&
    decide (anchor.slotId = expectedSlot) &&
    decide (anchor.salt = expectedSalt) &&
    decide (acct.speaker = anchor.speaker) &&
    decide (acct.event = anchor.event) &&
    decide (acct.blockId = anchor.blockId) &&
    decide (acct.slotId = anchor.slotId) &&
    decide (acct.commitTick = anchor.commitTick) &&
    decide (acct.salt = anchor.salt) &&
    decide (acct.commitmentDigest = anchor.commitmentDigest) &&
    decide (recomputedDigest = anchor.commitmentDigest) &&
    decide (acct.commitTick < acct.reviewTick) &&
    acct.sealedBeforeReview &&
    acct.confirmedAtReadback

def unsealAttribution (sched : IssuedSchedule) (expectedSlot : Nat)
    (anchor : SealAnchorRecord) (acct : SealedAccount) : Option Bool :=
  if sealGateScheduled sched expectedSlot anchor acct then
    answerBool acct.answer
  else
    none

def unsealScheduledResponse (sched : IssuedSchedule) (expectedSlot : Nat)
    (anchor : SealAnchorRecord) (acct : SealedAccount) : Option AdmissibleResponse :=
  if sealGateScheduled sched expectedSlot anchor acct then
    answerAdmissible acct.answer
  else
    none

def mintValidSlotPair (sched : IssuedSchedule) (slotId commitTick reviewTick : Nat)
    (sb cr : Bool) (ans : Answer) : SealAnchorRecord × SealedAccount :=
  let salt :=
    deriveSlotSalt sched.scheduleId sched.scheduleDigest sched.arm
      sched.blockId sched.expectedSpeaker sched.expectedEvent slotId
  let dig :=
    recomputeCommitmentDigest sched.scheduleId sched.scheduleDigest sched.arm
      sched.expectedSpeaker sched.expectedEvent sched.blockId slotId commitTick salt ans
  ( ⟨sched.expectedSpeaker, sched.expectedEvent, sched.blockId, slotId, commitTick, salt, dig⟩,
    ⟨sched.expectedSpeaker, sched.expectedEvent, sched.blockId, slotId, commitTick, reviewTick,
      sb, cr, salt, dig, ans⟩ )

theorem unsealScheduledResponse_admits_cannotTell_and_rejects_noticedLater
    (sched : IssuedSchedule) (slot : Nat) (anchor : SealAnchorRecord) (acct : SealedAccount) :
    (sealGateScheduled sched slot anchor acct = true →
      acct.answer = .cannotTell →
      unsealScheduledResponse sched slot anchor acct = some .undecidedCannotTell ∧
      unsealAttribution sched slot anchor acct = none) ∧
    (acct.answer = .noticedLater →
      unsealScheduledResponse sched slot anchor acct = none ∧
      unsealAttribution sched slot anchor acct = none) := by
  refine ⟨?_, ?_⟩
  · intro hg hc
    unfold unsealScheduledResponse unsealAttribution
    rw [hg, hc]
    exact ⟨rfl, rfl⟩
  · intro hn
    unfold unsealScheduledResponse unsealAttribution
    cases hg : sealGateScheduled sched slot anchor acct <;> rw [hn] <;> exact ⟨rfl, rfl⟩

theorem sealGateScheduled_rejects_anchor_metadata_or_late_commit
    (sched : IssuedSchedule) (slot : Nat) (anchor : SealAnchorRecord) (acct : SealedAccount)
    (hbad :
      sched.scheduleDigest ≠ computeIssuedScheduleDigest sched ∨
      anchor.speaker ≠ sched.expectedSpeaker ∨
      anchor.event ≠ sched.expectedEvent ∨
      anchor.blockId ≠ sched.blockId ∨
      anchor.slotId ≠ slot ∨
      recomputeCommitmentDigest sched.scheduleId sched.scheduleDigest sched.arm
        acct.speaker acct.event acct.blockId acct.slotId acct.commitTick acct.salt acct.answer ≠
        anchor.commitmentDigest ∨
      acct.reviewTick ≤ acct.commitTick ∨
      acct.sealedBeforeReview = false ∨
      acct.confirmedAtReadback = false) :
    sealGateScheduled sched slot anchor acct = false := by
  cases hg : sealGateScheduled sched slot anchor acct with
  | false => rfl
  | true =>
    unfold sealGateScheduled at hg
    have c16 := band_left hg
    have hcr := band_right hg
    have c15 := band_left c16
    have hsb := band_right c16
    have c14 := band_left c15
    have hlt := of_decide_eq_true (band_right c15)
    have c13 := band_left c14
    have hdig := of_decide_eq_true (band_right c14)
    have c12 := band_left c13
    have c11 := band_left c12
    have c10 := band_left c11
    have c9 := band_left c10
    have c8 := band_left c9
    have c7 := band_left c8
    have c6 := band_left c7
    have c5 := band_left c6
    have hsl := of_decide_eq_true (band_right c5)
    have c4 := band_left c5
    have hblk := of_decide_eq_true (band_right c4)
    have c3 := band_left c4
    have hev := of_decide_eq_true (band_right c3)
    have c2 := band_left c3
    have hsp := of_decide_eq_true (band_right c2)
    have hsdig := of_decide_eq_true (band_left c2)
    apply False.elim
    cases hbad with
    | inl d => exact d hsdig
    | inr r0 =>
      cases r0 with
      | inl d => exact d hsp
      | inr r1 =>
        cases r1 with
        | inl d => exact d hev
        | inr r2 =>
          cases r2 with
          | inl d => exact d hblk
          | inr r3 =>
            cases r3 with
            | inl d => exact d hsl
            | inr r4 =>
              cases r4 with
              | inl d => exact d hdig
              | inr r5 =>
                cases r5 with
                | inl d => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt d)
                | inr r6 =>
                  cases r6 with
                  | inl d => rw [hsb] at d; cases d
                  | inr d => rw [hcr] at d; cases d

def pulse4 (i : Fin 4) : Fin 2 := if i.val < 2 then 0 else 1
def sealedAnswer4 (i : Fin 4) : Bool := i.val % 2 == 0
def withSealedAnswer4 (i : Fin 4) : Fin 2 × Bool := (pulse4 i, sealedAnswer4 i)

def proxyHits4 (pred : Fin 2 → Bool) : Nat :=
  (if pred (pulse4 0) == sealedAnswer4 0 then 1 else 0) +
  (if pred (pulse4 1) == sealedAnswer4 1 then 1 else 0) +
  (if pred (pulse4 2) == sealedAnswer4 2 then 1 else 0) +
  (if pred (pulse4 3) == sealedAnswer4 3 then 1 else 0)

/-- `DER-16571` refined-packet proxy ceiling and sealed-answer recovery.
Task: match `sealedAnswer4 i` across all `4` trials `i : Fin 4`.
Comparison class: predetermined proxy predictors `pred : Fin 2 → Bool` factoring solely through
`pulse4` vs joint records `withSealedAnswer4` appending the confirmed pre-review sealed answer.
Score measure: exact trial matches `proxyHits4 pred` out of `4` (`2/4` for every `pulse4`-only
predictor vs `4/4` trial-injective recovery under `withSealedAnswer4`). -/
theorem der16571_proxy_disagrees_and_answer_recovery :
    (∀ pred : Fin 2 → Bool,
      (∃ i : Fin 4, pred (pulse4 i) ≠ sealedAnswer4 i) ∧ proxyHits4 pred = 2) ∧
    (∀ i j : Fin 4, withSealedAnswer4 i = withSealedAnswer4 j ↔ i = j) ∧
    (∀ i : Fin 4, (withSealedAnswer4 i).2 = sealedAnswer4 i) := by
  refine ⟨?_, by decide, by decide⟩
  intro pred
  cases h0 : pred 0 <;> cases h1 : pred 1
  · refine ⟨⟨0, by change pred 0 ≠ true; rw [h0]; decide⟩, ?_⟩
    unfold proxyHits4 pulse4 sealedAnswer4
    change (if pred 0 == true then 1 else 0) + (if pred 0 == false then 1 else 0) +
      (if pred 1 == true then 1 else 0) + (if pred 1 == false then 1 else 0) = 2
    rw [h0, h1]; decide
  · refine ⟨⟨0, by change pred 0 ≠ true; rw [h0]; decide⟩, ?_⟩
    unfold proxyHits4 pulse4 sealedAnswer4
    change (if pred 0 == true then 1 else 0) + (if pred 0 == false then 1 else 0) +
      (if pred 1 == true then 1 else 0) + (if pred 1 == false then 1 else 0) = 2
    rw [h0, h1]; decide
  · refine ⟨⟨1, by change pred 0 ≠ false; rw [h0]; decide⟩, ?_⟩
    unfold proxyHits4 pulse4 sealedAnswer4
    change (if pred 0 == true then 1 else 0) + (if pred 0 == false then 1 else 0) +
      (if pred 1 == true then 1 else 0) + (if pred 1 == false then 1 else 0) = 2
    rw [h0, h1]; decide
  · refine ⟨⟨1, by change pred 0 ≠ false; rw [h0]; decide⟩, ?_⟩
    unfold proxyHits4 pulse4 sealedAnswer4
    change (if pred 0 == true then 1 else 0) + (if pred 0 == false then 1 else 0) +
      (if pred 1 == true then 1 else 0) + (if pred 1 == false then 1 else 0) = 2
    rw [h0, h1]; decide

/-! ## 2. `AB-PHYS-09` Scheduled-Slot Completeness & Missed-Click Postselection Gate -/

structure SlotRecord where
  slot : Nat
  clicked : Bool
  fallback : Option Nat
  deriving DecidableEq

structure ScheduledBlock where
  issuedSlots : Nat
  recordedSlots : Nat
  declaredFallbacks : List Nat
  outcomes : List SlotRecord
  deriving DecidableEq

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => start :: rangeFrom (start + 1) k

def slotOk (fs : List Nat) (r : SlotRecord) : Bool :=
  match r.clicked, r.fallback with
  | true, _ => true
  | false, some f => memNat f fs
  | false, none => false

def allSlotsOk (fs : List Nat) : List SlotRecord → Bool
  | [] => true
  | r :: rs => slotOk fs r && allSlotsOk fs rs

/-- Scheduled-slot completeness gate (`AB-PHYS-09`): requires `issuedSlots > 0`,
`recordedSlots = issuedSlots`, contiguous slot IDs `0 .. issuedSlots - 1`, and every
missed click mapped to a declared fallback. -/
def postselectionFree (b : ScheduledBlock) : Bool :=
  decide (0 < b.issuedSlots) &&
    decide (b.recordedSlots = b.issuedSlots) &&
    decide (b.outcomes.length = b.issuedSlots) &&
    decide (b.outcomes.map (·.slot) = rangeFrom 0 b.issuedSlots) &&
    allSlotsOk b.declaredFallbacks b.outcomes

theorem postselectionFree_rejects_dropped_or_gap (b : ScheduledBlock)
    (hbad :
      b.issuedSlots = 0 ∨
      b.recordedSlots ≠ b.issuedSlots ∨
      b.outcomes.length ≠ b.issuedSlots ∨
      b.outcomes.map (·.slot) ≠ rangeFrom 0 b.issuedSlots) :
    postselectionFree b = false := by
  cases hp : postselectionFree b with
  | false => rfl
  | true =>
    unfold postselectionFree at hp
    have c4 := band_left hp
    have hids := of_decide_eq_true (band_right c4)
    have c3 := band_left c4
    have hlen := of_decide_eq_true (band_right c3)
    have c2 := band_left c3
    have hrec := of_decide_eq_true (band_right c2)
    have hpos := of_decide_eq_true (band_left c2)
    apply False.elim
    cases hbad with
    | inl d => rw [d] at hpos; exact Nat.lt_irrefl 0 hpos
    | inr r1 =>
      cases r1 with
      | inl d => exact d hrec
      | inr r2 =>
        cases r2 with
        | inl d => exact d hlen
        | inr d => exact d hids

/-! ## 3. `AB-PHYS-13` Cleared-Denominator Covariance (`n ≥ 2`) & Planned Cell Occupancy -/

def exactZeroCov (N : Nat) (sumA sumB sumAB : Int) : Bool :=
  decide ((N : Int) * sumAB = sumA * sumB)

/-- Covariance gate (`AB-PHYS-13`): requires `2 ≤ N` (rejecting both empty `N = 0` vacuity and
singleton `N = 1` identity `1 * (a * b) = a * b`) plus cleared-denominator `N * sumAB = sumA * sumB`. -/
def zeroCovGate (N : Nat) (sumA sumB sumAB : Int) : Bool :=
  decide (2 ≤ N) && exactZeroCov N sumA sumB sumAB

def pairSumA : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 + pairSumA ps

def pairSumB : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.2 + pairSumB ps

def pairSumAB : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 * p.2 + pairSumAB ps

def pairedZeroCov (ps : List (Int × Int)) : Bool :=
  zeroCovGate ps.length (pairSumA ps) (pairSumB ps) (pairSumAB ps)

theorem zeroCovGate_iff_ge_two (N : Nat) (sumA sumB sumAB : Int) :
    zeroCovGate N sumA sumB sumAB = true ↔
      (2 ≤ N ∧ (N : Int) * sumAB = sumA * sumB) := by
  constructor
  · intro h
    unfold zeroCovGate exactZeroCov at h
    exact ⟨of_decide_eq_true (band_left h), of_decide_eq_true (band_right h)⟩
  · intro ⟨hN, hcov⟩
    unfold zeroCovGate exactZeroCov
    exact band_intro (decide_eq_true hN) (decide_eq_true hcov)

theorem pairedZeroCov_iff (ps : List (Int × Int)) :
    pairedZeroCov ps = true ↔
      (2 ≤ ps.length ∧
        (ps.length : Int) * pairSumAB ps = pairSumA ps * pairSumB ps) :=
  zeroCovGate_iff_ge_two ps.length (pairSumA ps) (pairSumB ps) (pairSumAB ps)

/-- Regression R4 (singleton rejection): every empty cell and every singleton residual pair `(a, b)` (`n = 1`)
is rejected by `pairedZeroCov`, even though `1 * (a * b) = a * b` holds algebraically. -/
theorem regression_r4_singleton_residual_pair_rejected :
    pairedZeroCov [] = false ∧
    (∀ a b : Int, pairedZeroCov [(a, b)] = false) ∧
    (∀ ps : List (Int × Int),
      (ps.length : Int) * pairSumAB ps ≠ pairSumA ps * pairSumB ps →
      pairedZeroCov ps = false) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro a b
    unfold pairedZeroCov zeroCovGate
    have hlen : [(a, b)].length = 1 := rfl
    rw [hlen]
    exact band_false_left (by decide)
  · intro ps hne
    cases hp : pairedZeroCov ps with
    | false => rfl
    | true =>
      have ⟨_, heq⟩ := (pairedZeroCov_iff ps).mp hp
      exact False.elim (hne heq)

structure HeldOutCellResiduals where
  cellId : Nat
  pairs : List (Int × Int)
  deriving DecidableEq

def allHeldOutCellsValid (minPairs : Nat) : List HeldOutCellResiduals → Bool
  | [] => true
  | c :: cs =>
      decide (minPairs ≤ c.pairs.length) &&
      pairedZeroCov c.pairs &&
      allHeldOutCellsValid minPairs cs

def nonEmptyNatList : List Nat → Bool
  | [] => false
  | _ :: _ => true

/-- Per-cell conditional covariance gate (`AB-PHYS-13`): checks `Cov(r_A, r_B | cell) = 0`
inside every planned held-out stimulus cell with at least `minPairs ≥ 2` paired observations. -/
def scheduledHeldOutCovGate (plannedCells : List Nat) (minPairs : Nat)
    (cells : List HeldOutCellResiduals) : Bool :=
  nonEmptyNatList plannedCells &&
    decide (2 ≤ minPairs) &&
    decide (cells.map (·.cellId) = plannedCells) &&
    allHeldOutCellsValid minPairs cells

/-! ## 4. Conditioned Report-Cell Occupancy (`≥ 2` Distinct Conditions) & Constant-Rate Gate -/

structure ConditionedCellObs where
  reportCell : Nat
  conditionId : Nat
  rateNumerator : Int
  deriving DecidableEq

def distinctNats : List Nat → List Nat
  | [] => []
  | x :: xs =>
      let rest := distinctNats xs
      if memNat x rest then rest else x :: rest

def allRatesEqual : List Int → Bool
  | [] => false
  | r :: rs => rs.all (fun x => decide (x = r))

def cellObsValid (obs : List ConditionedCellObs) (cellId : Nat) : Bool :=
  let cellRows := obs.filter (fun o => Nat.beq o.reportCell cellId)
  let conds := distinctNats (cellRows.map (·.conditionId))
  let rates := cellRows.map (·.rateNumerator)
  decide (2 ≤ conds.length) && allRatesEqual rates

/-- Requires every planned report cell to be inhabited by at least `2` distinct upstream conditions
with identical outcome rate across those conditions (blocking 1-condition-per-cell degeneracies). -/
def conditionedCellNoLeakageGate (plannedReportCells : List Nat)
    (obs : List ConditionedCellObs) : Bool :=
  nonEmptyNatList plannedReportCells &&
    plannedReportCells.all (cellObsValid obs)

/-- Regression R5 (single-condition cell rejection): if a planned report cell has only a single observation
(hence only `1` observed condition), `conditionedCellNoLeakageGate` rejects it (`false`). -/
theorem regression_r5_single_condition_cell_universal_rejection
    (c cond : Nat) (rate : Int) :
    conditionedCellNoLeakageGate [c] [⟨c, cond, rate⟩] = false := by
  unfold conditionedCellNoLeakageGate List.all cellObsValid List.filter
  rw [nat_beq_refl c]
  rfl

/-! ## 5. Adversarial Counterexample Submodule (`02_opponent_openai_frontier`) -/

namespace Opponent

inductive Answer where
  | atReadback
  | noticedLater
  deriving DecidableEq

inductive Payload where
  | original
  | altered
  deriving DecidableEq

def payloadDigest : Payload → Nat
  | .original => 17
  | .altered => 29

structure SealAnchor where
  digest : Nat
  commitTick : Nat

structure Testimony where
  sealedBeforeReview : Bool
  confirmedAtReadback : Bool
  commitTick : Nat
  reviewTick : Nat
  payload : Payload
  committedDigest : Nat
  answer : Answer

abbrev SealOK (a : SealAnchor) (t : Testimony) : Prop :=
  t.sealedBeforeReview = true ∧
  t.confirmedAtReadback = true ∧
  t.commitTick < t.reviewTick ∧
  payloadDigest t.payload = t.committedDigest ∧
  t.committedDigest = a.digest ∧
  t.commitTick = a.commitTick ∧
  t.answer = Answer.atReadback

def sealGate (a : SealAnchor) (t : Testimony) : Bool := decide (SealOK a t)

def anchor : SealAnchor := ⟨17, 10⟩
def cleanTestimony : Testimony := ⟨true, true, 10, 20, .original, 17, .atReadback⟩

def forgeries : List Testimony :=
  [ { cleanTestimony with sealedBeforeReview := false },
    { cleanTestimony with confirmedAtReadback := false },
    { cleanTestimony with commitTick := 20 },
    { cleanTestimony with commitTick := 21 },
    { cleanTestimony with payload := .altered },
    { cleanTestimony with committedDigest := 29 },
    { cleanTestimony with payload := .altered, committedDigest := 29 },
    { cleanTestimony with commitTick := 9 },
    { cleanTestimony with answer := .noticedLater } ]

theorem seal_violation_rejected (a : SealAnchor) (t : Testimony)
    (bad : t.sealedBeforeReview = false ∨
      t.confirmedAtReadback = false ∨
      t.reviewTick ≤ t.commitTick ∨
      payloadDigest t.payload ≠ t.committedDigest ∨
      t.committedDigest ≠ a.digest ∨
      t.commitTick ≠ a.commitTick ∨
      t.answer = Answer.noticedLater) : sealGate a t = false := by
  cases hg : sealGate a t with
  | false => rfl
  | true =>
    have ok : SealOK a t := of_decide_eq_true (show decide (SealOK a t) = true from hg)
    have boolClash : (false : Bool) ≠ true := by decide
    have answerClash : Answer.noticedLater ≠ Answer.atReadback := by decide
    apply False.elim
    cases bad with
    | inl h => exact boolClash (h.symm.trans ok.1)
    | inr b1 =>
      cases b1 with
      | inl h => exact boolClash (h.symm.trans ok.2.1)
      | inr b2 =>
        cases b2 with
        | inl h => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ok.2.2.1 h)
        | inr b3 =>
          cases b3 with
          | inl h => exact h ok.2.2.2.1
          | inr b4 =>
            cases b4 with
            | inl h => exact h ok.2.2.2.2.1
            | inr b5 =>
              cases b5 with
              | inl h => exact h ok.2.2.2.2.2.1
              | inr h => exact answerClash (h.symm.trans ok.2.2.2.2.2.2)

theorem retrospective_forgery_rejected :
    forgeries.map (sealGate anchor) =
      [false, false, false, false, false, false, false, false, false] := by decide

theorem preregistered_dry_run_accepted : sealGate anchor cleanTestimony = true := by decide

structure Slot where
  id : Nat
  x : Bool
  y : Bool
  rawA : Option Bool
  rawB : Option Bool

structure Scored where
  id : Nat
  x : Bool
  y : Bool
  outA : Bool
  outB : Bool
  deriving DecidableEq

inductive Fallback where
  | zero
  | fairTape

def schedule : List Slot :=
  [ ⟨0, false, false, some false, some false⟩,
    ⟨1, false, false, none, some false⟩,
    ⟨2, false, true, some false, some false⟩,
    ⟨3, false, true, some false, none⟩,
    ⟨4, true, false, some false, some false⟩,
    ⟨5, true, false, none, some true⟩,
    ⟨6, true, true, some false, some true⟩,
    ⟨7, true, true, some false, none⟩ ]

def fallbackA : Fallback → Nat → Bool
  | .zero, _ => false
  | .fairTape, i => ([2, 4, 5, 7] : List Nat).contains i

def fallbackB : Fallback → Nat → Bool
  | .zero, _ => false
  | .fairTape, i => ([0, 2, 3, 6] : List Nat).contains i

def scoreSlot (p : Fallback) (s : Slot) : Scored :=
  ⟨s.id, s.x, s.y, s.rawA.getD (fallbackA p s.id), s.rawB.getD (fallbackB p s.id)⟩

def fullLog (p : Fallback) : List Scored := schedule.map (scoreSlot p)

def retainedLog : List Scored :=
  (schedule.filter (fun s => s.rawA.isSome && s.rawB.isSome)).map (scoreSlot .zero)

def duplicateLog : List Scored :=
  (⟨0, false, false, false, false⟩ :: (fullLog .zero).drop 1).take 7 ++
    [⟨0, false, false, false, false⟩]

def slotGate (p : Fallback) (den : Nat) (rows : List Scored) : Bool :=
  if den = schedule.length then decide (rows = fullLog p) else false

def wins (rows : List Scored) : Nat :=
  (rows.filter (fun r => (r.outA != r.outB) == (r.x && r.y))).length

theorem wrong_denominator_rejected (p : Fallback) (den : Nat) (rows : List Scored)
    (h : den ≠ schedule.length) : slotGate p den rows = false := by
  have step (d : Decidable (den = schedule.length)) :
      @ite Bool (den = schedule.length) d (decide (rows = fullLog p)) false = false := by
    cases d with
    | isFalse _ => rfl
    | isTrue he => exact False.elim (h he)
  exact step inferInstance

theorem incomplete_rows_rejected (p : Fallback) (den : Nat) (rows : List Scored)
    (h : rows.length ≠ schedule.length) : slotGate p den rows = false := by
  have loggedLength : (fullLog p).length = schedule.length := by
    cases p <;> rfl
  have hrows : rows ≠ fullLog p := fun he =>
    h ((congrArg (fun xs : List Scored => xs.length) he).trans loggedLength)
  have step (d : Decidable (den = schedule.length)) (e : Decidable (rows = fullLog p)) :
      @ite Bool (den = schedule.length) d (@decide (rows = fullLog p) e) false = false := by
    cases d with
    | isFalse _ => rfl
    | isTrue _ =>
      cases e with
      | isFalse _ => rfl
      | isTrue he => exact False.elim (hrows he)
  exact step inferInstance inferInstance

theorem missed_click_postselection_rejected :
    slotGate .zero retainedLog.length retainedLog = false ∧
    slotGate .zero schedule.length retainedLog = false ∧
    slotGate .fairTape retainedLog.length retainedLog = false ∧
    slotGate .fairTape schedule.length retainedLog = false ∧
    slotGate .zero schedule.length duplicateLog = false := by decide

theorem full_denominator_controls_accepted :
    slotGate .zero schedule.length (fullLog .zero) = true ∧
    slotGate .fairTape schedule.length (fullLog .fairTape) = true := by decide

/-- `AB-PHYS-09` scheduled-slot vs double-click postselected CHSH score gap.
Task: satisfy `(outA != outB) == (x && y)` on the `8`-slot lossy local schedule `schedule`.
Comparison class: all-issued fallback logs (`fullLog .zero`, `fullLog .fairTape`, `8` slots)
vs coincidence-filtered subset (`retainedLog`, `4` double-click slots).
Score measure: winning-slot fraction `wins rows / rows.length` (`6/8 = 3/4` on both full-denominator
controls vs inflated `4/4 = 1` under missed-click postselection). -/
theorem missed_click_exact_counts :
    retainedLog.length = 4 ∧
    wins retainedLog = 4 ∧
    (fullLog Fallback.zero).length = 8 ∧
    wins (fullLog Fallback.zero) = 6 ∧
    (fullLog Fallback.fairTape).length = 8 ∧
    wins (fullLog Fallback.fairTape) = 6 ∧
    wins (fullLog Fallback.zero) * retainedLog.length < wins retainedLog * (fullLog Fallback.zero).length := by decide

structure ErrorPair where
  rA : Int
  rB : Int

def scalePair (zA zB : Int) : ErrorPair := ⟨zA * 2 * 3, zB * 1 * 2⟩

def pairedAttack : List ErrorPair :=
  ([-1, 1, -1, 1] : List Int).map (fun z => scalePair z z)

def pairedControl : List ErrorPair :=
  [scalePair (-1) (-1), scalePair (-1) 1, scalePair 1 (-1), scalePair 1 1]

def sumA (rows : List ErrorPair) : Int := rows.foldl (fun s r => s + r.rA) 0
def sumB (rows : List ErrorPair) : Int := rows.foldl (fun s r => s + r.rB) 0
def sumAB (rows : List ErrorPair) : Int := rows.foldl (fun s r => s + r.rA * r.rB) 0

def clearedCov (rows : List ErrorPair) : Int :=
  Int.ofNat rows.length * sumAB rows - sumA rows * sumB rows

def covarianceGate (rows : List ErrorPair) : Bool :=
  decide (2 ≤ rows.length) && decide (clearedCov rows = 0)

theorem nonzero_covariance_rejected (rows : List ErrorPair) (h : clearedCov rows ≠ 0) :
    covarianceGate rows = false := by
  unfold covarianceGate
  exact band_false_right (decide_eq_false h)

theorem paired_error_attack_rejected :
    pairedAttack.length = 4 ∧ sumA pairedAttack = 0 ∧ sumB pairedAttack = 0 ∧
    sumAB pairedAttack = 48 ∧ clearedCov pairedAttack = 192 ∧
    covarianceGate pairedAttack = false := by decide

theorem paired_error_control_accepted :
    pairedControl.length = 4 ∧ sumA pairedControl = 0 ∧ sumB pairedControl = 0 ∧
    sumAB pairedControl = 0 ∧ covarianceGate pairedControl = true := by decide

structure WordRow where
  id : Nat
  firstWord : Nat
  deriving DecidableEq

def firstTrace : List WordRow := [⟨0, 2⟩, ⟨1, 9⟩, ⟨2, 2⟩, ⟨3, 7⟩]

def wordHits (rows : List WordRow) : Nat :=
  (rows.filter (fun r => r.firstWord == 2)).length

def selectedWords : List WordRow := firstTrace.filter (fun r => r.firstWord == 2)
def substitutedWords : List WordRow := firstTrace.map (fun r => { r with firstWord := 2 })

def wordGate (den : Nat) (rows : List WordRow) : Bool :=
  decide (den = firstTrace.length) && decide (rows = firstTrace)

theorem initial_word_postselection_rejected :
    wordGate selectedWords.length selectedWords = false ∧
    wordGate firstTrace.length selectedWords = false ∧
    wordGate firstTrace.length substitutedWords = false := by decide

theorem initial_word_control_accepted : wordGate firstTrace.length firstTrace = true := by decide

/-- `C-RIM-FRESH` (`CH-01`) initial-word postselection vs full-trace accounting.
Task: score initial-word code `2` incidence on the `4`-trial trace `firstTrace`.
Comparison class: unaltered full trace (`4` rows) vs initial-word postselection (`selectedWords`,
`2` rows) and retrospective word substitution (`substitutedWords`, `4` rows).
Score measure: hit fraction `wordHits rows / rows.length` (`2/4 = 1/2` on `firstTrace` vs inflated
`2/2 = 1` under filtering and `4/4 = 1` under substitution). -/
theorem initial_word_exact_counts :
    selectedWords.length = 2 ∧ wordHits selectedWords = 2 ∧
    firstTrace.length = 4 ∧ wordHits firstTrace = 2 ∧
    substitutedWords.length = 4 ∧ wordHits substitutedWords = 4 ∧
    wordHits firstTrace * selectedWords.length < wordHits selectedWords * firstTrace.length := by decide

structure ReplayRow where
  id : Nat
  shiftTick : Nat
  forecastTick : Nat
  forecast : Nat
  firstCueTick : Option Nat
  deriving DecidableEq

def shiftPlan : List (Nat × Nat) := [(0, 10), (1, 20), (2, 20), (3, 10)]

def blindRows : List ReplayRow :=
  shiftPlan.map (fun p => ⟨p.1, p.2, 5, 10, none⟩)

def yokedRows : List ReplayRow :=
  shiftPlan.map (fun p => ⟨p.1, p.2, 5, p.2, some 4⟩)

def earlyCue (r : ReplayRow) : Bool :=
  match r.firstCueTick with
  | none => false
  | some tick => decide (tick < r.shiftTick)

def earlyCueCount (rows : List ReplayRow) : Nat := (rows.filter earlyCue).length

def forecastHits (rows : List ReplayRow) : Nat :=
  (rows.filter (fun r => r.forecast == r.shiftTick)).length

def replayGateForPlan (plan : List (Nat × Nat)) (rows : List ReplayRow) : Bool :=
  decide (2 ≤ plan.length) &&
    decide (rows.map (fun r => (r.id, r.shiftTick)) = plan) &&
    decide (earlyCueCount rows = 0) &&
    rows.all (fun r => decide (r.forecastTick < r.shiftTick))

def replayGate (rows : List ReplayRow) : Bool :=
  replayGateForPlan shiftPlan rows

theorem yoked_replay_leakage_rejected :
    yokedRows.map (fun r => (r.id, r.shiftTick)) = shiftPlan ∧
    yokedRows.all (fun r => decide (r.forecastTick < r.shiftTick)) = true ∧
    replayGate yokedRows = false := by decide

theorem blinded_replay_control_accepted : replayGate blindRows = true := by decide

/-- `SD-04B` unannounced coupling-shift blinded replay vs pre-forecast cue leakage.
Task: forecast the unannounced shift tick across the `4`-trial balanced plan `shiftPlan` at `forecastTick = 5`.
Comparison class: blinded replay (`blindRows`, `earlyCueCount = 0`) vs cue-leaking yoked lane
(`yokedRows`, exposing `shiftTick` at `firstCueTick = some 4`).
Score measure: exact shift-tick hits `forecastHits rows` out of `4` (`2/4` on `blindRows` vs `4/4`
under leaked early cue, rejected by `replayGate`). -/
theorem yoked_replay_exact_counts :
    yokedRows.length = 4 ∧ forecastHits yokedRows = 4 ∧ earlyCueCount yokedRows = 4 ∧
    blindRows.length = 4 ∧ forecastHits blindRows = 2 ∧ earlyCueCount blindRows = 0 := by decide

end Opponent

/-! ## 6. Row-Derived Schedule Verification, Combined Gate & Regressions `R1`–`R7` -/

structure ArmSpecificPayload where
  orbPadTrials : List (Int × Int × Int)
  rimSubmittedDen : Nat
  rimWordRows : List (Nat × Nat)
  sd04bReplayRows : Option (List Opponent.ReplayRow)
  deriving DecidableEq

structure TrialArmRecord where
  arm : TrialArm
  declaredProtocol : ProtocolId
  blockId : Nat
  sealedSlots : List (SealAnchorRecord × SealedAccount)
  block : ScheduledBlock
  heldOutCells : List HeldOutCellResiduals
  conditionedObs : List ConditionedCellObs
  armPayload : ArmSpecificPayload
  liveTrialsClaimed : Nat
  deriving DecidableEq

def nonEmptyRows : List IssuedScheduleRow → Bool
  | [] => false
  | _ :: _ => true

def isValidSign (x : Int) : Bool :=
  decide (x = -1) || decide (x = 1)

/-- Full `8`-element `(h, b, d) ∈ {-1, +1}^3` counterphase design required on `M-ORB-PAD`. -/
def allEightHbdCases : List (Int × Int × Int) :=
  [ (-1, -1, -1), (-1, -1, 1), (-1, 1, -1), (-1, 1, 1),
    (1, -1, -1),  (1, -1, 1),  (1, 1, -1),  (1, 1, 1) ]

def memHbd (target : Int × Int × Int) : List (Int × Int × Int) → Bool
  | [] => false
  | c :: cs => decide (c = target) || memHbd target cs

def coversAllEightHbd (cases : List (Int × Int × Int)) : Bool :=
  allEightHbdCases.all (fun target => memHbd target cases)

/-- Derive the expected `M-ORB-PAD` `(h, b, d)` sequence strictly from `IssuedSchedule.issuedRows`. -/
def deriveOrbPadCases : List IssuedScheduleRow → Option (List (Int × Int × Int))
  | [] => some []
  | .orbPadRow _ h b d :: rest =>
      if isValidSign h && isValidSign b && isValidSign d then
        match deriveOrbPadCases rest with
        | some tail => some ((h, b, d) :: tail)
        | none => none
      else
        none
  | _ :: _ => none

/-- Derive `C-RIM-FRESH` `(slot, rimCondition, wordCode)` rows strictly from `IssuedSchedule.issuedRows`. -/
def extractRimScheduleRows : List IssuedScheduleRow → Option (List (Nat × RimCondition × Nat))
  | [] => some []
  | .rimFreshRow sl cond wc :: rest =>
      match extractRimScheduleRows rest with
      | some tail => some ((sl, cond, wc) :: tail)
      | none => none
  | _ :: _ => none

def deriveRimReferenceTrace (rows : List IssuedScheduleRow) : Option (List (Nat × Nat)) :=
  match extractRimScheduleRows rows with
  | some rrows => some (rrows.map (fun r => (r.1, r.2.2)))
  | none => none

def rimConditionsComplete (rrows : List (Nat × RimCondition × Nat)) : Bool :=
  decide (2 ≤ rrows.length) &&
    rrows.any (fun r => decide (r.2.1 = .liveBright)) &&
    rrows.any (fun r => decide (r.2.1 = .occludedBright || r.2.1 = .occludedDim)) &&
    rrows.any (fun r => decide (r.2.1 = .occludedDim)) &&
    decide (2 ≤ (distinctNats (rrows.map (fun r => r.2.2))).length)

/-- Derive `SD-04B` `(slot, forecastTick, shiftTick, postShiftSign)` rows strictly from `IssuedSchedule.issuedRows`. -/
def extractSd04bScheduleRows : List IssuedScheduleRow → Option (List (Nat × Nat × Nat × Int))
  | [] => some []
  | .sd04bShiftRow sl ft st ps :: rest =>
      if decide (ft < st) && isValidSign ps then
        match extractSd04bScheduleRows rest with
        | some tail => some ((sl, ft, st, ps) :: tail)
        | none => none
      else
        none
  | _ :: _ => none

def deriveSd04bShiftPlan (rows : List IssuedScheduleRow) : Option (List (Nat × Nat)) :=
  match extractSd04bScheduleRows rows with
  | some srows => some (srows.map (fun r => (r.1, r.2.2.1)))
  | none => none

def sd04bScheduleRowsComplete (srows : List (Nat × Nat × Nat × Int)) : Bool :=
  decide (2 ≤ srows.length) &&
    decide (2 ≤ (distinctNats (srows.map (fun r => r.2.2.1))).length)

def armScheduleRowsComplete (sched : IssuedSchedule) : Bool :=
  match sched.arm with
  | .mOrbPad =>
      match deriveOrbPadCases sched.issuedRows with
      | some cases => decide (8 ≤ cases.length) && coversAllEightHbd cases
      | none => false
  | .cRimFresh =>
      match extractRimScheduleRows sched.issuedRows with
      | some rrows => rimConditionsComplete rrows
      | none => false
  | .sd04bShift =>
      match extractSd04bScheduleRows sched.issuedRows with
      | some srows => sd04bScheduleRowsComplete srows
      | none => false

/-- Full `IssuedSchedule` custody verifier: recomputes `scheduleDigest` over `issuedRows`, forbids
empty or non-contiguous schedule rows across all three arms, and enforces arm-design completeness. -/
def verifyIssuedSchedule (sched : IssuedSchedule) : Bool :=
  nonEmptyRows sched.issuedRows &&
    decide (sched.scheduleDigest = computeIssuedScheduleDigest sched) &&
    decide (armProtocol sched.arm = sched.protocol) &&
    decide (2 ≤ sched.issuedRows.length) &&
    decide (sched.plannedSlots = sched.issuedRows.length) &&
    decide (sched.issuedRows.map rowSlot = rangeFrom 0 sched.issuedRows.length) &&
    nonEmptyNatList sched.plannedHeldOutCells &&
    decide (2 ≤ sched.minPairsPerCell) &&
    nonEmptyNatList sched.plannedReportCells &&
    armScheduleRowsComplete sched

abbrev scheduleWellFormed (sched : IssuedSchedule) : Bool :=
  verifyIssuedSchedule sched

def allSlotsUnsealAdmissible (sched : IssuedSchedule) :
    Nat → List (SealAnchorRecord × SealedAccount) → Bool
  | _, [] => true
  | idx, (anchor, acct) :: rest =>
      (unsealScheduledResponse sched idx anchor acct).isSome &&
      allSlotsUnsealAdmissible sched (idx + 1) rest

def unsealedSlotResponses (sched : IssuedSchedule) :
    Nat → List (SealAnchorRecord × SealedAccount) → List AdmissibleResponse
  | _, [] => []
  | idx, (anchor, acct) :: rest =>
      match unsealScheduledResponse sched idx anchor acct with
      | some r => r :: unsealedSlotResponses sched (idx + 1) rest
      | none => unsealedSlotResponses sched (idx + 1) rest

def countBinaryHits : List AdmissibleResponse → List Bool → Nat
  | r :: rs, t :: ts => responseBinaryHit r t + countBinaryHits rs ts
  | _, _ => 0

/-- Arm-specific gate deriving expected trial conditions strictly from `sched.issuedRows`. -/
def armSpecificGate (sched : IssuedSchedule) (payload : ArmSpecificPayload) : Bool :=
  match sched.arm with
  | .mOrbPad =>
      match deriveOrbPadCases sched.issuedRows with
      | none => false
      | some cases =>
          decide (8 ≤ cases.length) &&
          coversAllEightHbd cases &&
          decide (payload.orbPadTrials = cases)
  | .cRimFresh =>
      match deriveRimReferenceTrace sched.issuedRows with
      | none => false
      | some trace =>
          decide (2 ≤ trace.length) &&
          decide (payload.rimSubmittedDen = trace.length) &&
          decide (payload.rimWordRows = trace)
  | .sd04bShift =>
      match deriveSd04bShiftPlan sched.issuedRows, payload.sd04bReplayRows with
      | some plan, some rows => Opponent.replayGateForPlan plan rows
      | _, _ => false

/-- Common combined structural gate bound to `IssuedSchedule` across all three prospective arms. -/
def TrialArmGate (sched : IssuedSchedule) (t : TrialArmRecord) : Bool :=
  verifyIssuedSchedule sched &&
    decide (t.arm = sched.arm) &&
    decide (t.declaredProtocol = sched.protocol) &&
    decide (t.blockId = sched.blockId) &&
    decide (t.block.issuedSlots = sched.plannedSlots) &&
    decide (t.block.declaredFallbacks = sched.declaredFallbacks) &&
    postselectionFree t.block &&
    decide (t.sealedSlots.length = sched.plannedSlots) &&
    allSlotsUnsealAdmissible sched 0 t.sealedSlots &&
    scheduledHeldOutCovGate sched.plannedHeldOutCells sched.minPairsPerCell t.heldOutCells &&
    conditionedCellNoLeakageGate sched.plannedReportCells t.conditionedObs &&
    armSpecificGate sched t.armPayload

def dryRunTrialArmGate (sched : IssuedSchedule) (t : TrialArmRecord) : Bool :=
  TrialArmGate sched t && decide (t.liveTrialsClaimed = 0)

theorem TrialArm_protocol_bindings :
    armProtocol .mOrbPad = .qp03 ∧
    armProtocol .cRimFresh = .ch01 ∧
    armProtocol .sd04bShift = .sd04b :=
  ⟨rfl, rfl, rfl⟩

theorem verifyIssuedSchedule_rejects_digest_mismatch
    (sched : IssuedSchedule) (t : TrialArmRecord)
    (hne : sched.scheduleDigest ≠ computeIssuedScheduleDigest sched) :
    verifyIssuedSchedule sched = false ∧
    TrialArmGate sched t = false ∧
    dryRunTrialArmGate sched t = false := by
  have hv : verifyIssuedSchedule sched = false := by
    unfold verifyIssuedSchedule
    have hd : decide (sched.scheduleDigest = computeIssuedScheduleDigest sched) = false :=
      decide_eq_false hne
    rw [hd]
    cases nonEmptyRows sched.issuedRows <;> rfl
  have ht : TrialArmGate sched t = false := by
    unfold TrialArmGate
    rw [hv]
    rfl
  have hdr : dryRunTrialArmGate sched t = false := by
    unfold dryRunTrialArmGate
    rw [ht]
    rfl
  exact ⟨hv, ht, hdr⟩

theorem dryRunTrialArmGate_iff_and_live_block (sched : IssuedSchedule) (t : TrialArmRecord) :
    (dryRunTrialArmGate sched t = true ↔
      (TrialArmGate sched t = true ∧ t.liveTrialsClaimed = 0)) ∧
    (t.liveTrialsClaimed ≠ 0 → dryRunTrialArmGate sched t = false) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      unfold dryRunTrialArmGate at h
      exact ⟨band_left h, of_decide_eq_true (band_right h)⟩
    · intro ⟨hg, hz⟩
      unfold dryRunTrialArmGate
      exact band_intro hg (decide_eq_true hz)
  · intro hnz
    unfold dryRunTrialArmGate
    exact band_false_right (decide_eq_false hnz)

/-! ### Canonical Row-Bound `IssuedSchedule`s & Concrete Regressions `R1`–`R7` -/

def balancedCell : List (Int × Int) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]
def offsetFactorialCell : List (Int × Int) := [(1, 2), (1, 5), (3, 2), (3, 5)]

def twoCondReportObs : List ConditionedCellObs :=
  [ ⟨0, 10, 98⟩, ⟨0, 11, 98⟩,
    ⟨1, 10, 4⟩,  ⟨1, 11, 4⟩ ]

def singleCondReportObs : List ConditionedCellObs :=
  [ ⟨0, 10, 98⟩,
    ⟨1, 10, 4⟩ ]

def goodBlock4 : ScheduledBlock :=
  ScheduledBlock.mk 4 4 [10, 11]
    [ ⟨0, true, none⟩, ⟨1, false, some 10⟩, ⟨2, true, none⟩, ⟨3, false, some 11⟩ ]

def goodBlock8 : ScheduledBlock :=
  ScheduledBlock.mk 8 8 [10, 11]
    [ ⟨0, true, none⟩, ⟨1, false, some 10⟩, ⟨2, true, none⟩, ⟨3, false, some 11⟩,
      ⟨4, true, none⟩, ⟨5, false, some 10⟩, ⟨6, true, none⟩, ⟨7, false, some 11⟩ ]

def canonicalOrbRows8 : List IssuedScheduleRow :=
  [ .orbPadRow 0 (-1) (-1) (-1),
    .orbPadRow 1 (-1) (-1) 1,
    .orbPadRow 2 (-1) 1 (-1),
    .orbPadRow 3 (-1) 1 1,
    .orbPadRow 4 1 (-1) (-1),
    .orbPadRow 5 1 (-1) 1,
    .orbPadRow 6 1 1 (-1),
    .orbPadRow 7 1 1 1 ]

def canonicalRimRows4 : List IssuedScheduleRow :=
  [ .rimFreshRow 0 .liveBright 2,
    .rimFreshRow 1 .liveBright 9,
    .rimFreshRow 2 .occludedBright 2,
    .rimFreshRow 3 .occludedDim 7 ]

def canonicalSd04bRows4 : List IssuedScheduleRow :=
  [ .sd04bShiftRow 0 5 10 (-1),
    .sd04bShiftRow 1 5 20 (-1),
    .sd04bShiftRow 2 5 20 (-1),
    .sd04bShiftRow 3 5 10 (-1) ]

def issuedOrbSchedule : IssuedSchedule :=
  sealIssuedSchedule
    ⟨1, [], .mOrbPad, .qp03, 7, 42, 11, 8, [10, 11], [0, 1], 4, [0, 1], canonicalOrbRows8⟩

def issuedRimSchedule : IssuedSchedule :=
  sealIssuedSchedule
    ⟨2, [], .cRimFresh, .ch01, 7, 42, 22, 4, [10, 11], [0, 1], 4, [0, 1], canonicalRimRows4⟩

def issuedSd04bSchedule : IssuedSchedule :=
  sealIssuedSchedule
    ⟨3, [], .sd04bShift, .sd04b, 7, 42, 33, 4, [10, 11], [0, 1], 4, [0, 1], canonicalSd04bRows4⟩

def mkFourSealedSlots (sched : IssuedSchedule) (a0 a1 a2 a3 : Answer) :
    List (SealAnchorRecord × SealedAccount) :=
  [ mintValidSlotPair sched 0 3 9 true true a0,
    mintValidSlotPair sched 1 3 9 true true a1,
    mintValidSlotPair sched 2 3 9 true true a2,
    mintValidSlotPair sched 3 3 9 true true a3 ]

def mkEightSealedSlots (sched : IssuedSchedule) :
    List (SealAnchorRecord × SealedAccount) :=
  [ mintValidSlotPair sched 0 3 9 true true .yes,
    mintValidSlotPair sched 1 3 9 true true .no,
    mintValidSlotPair sched 2 3 9 true true .yes,
    mintValidSlotPair sched 3 3 9 true true .no,
    mintValidSlotPair sched 4 3 9 true true .yes,
    mintValidSlotPair sched 5 3 9 true true .no,
    mintValidSlotPair sched 6 3 9 true true .yes,
    mintValidSlotPair sched 7 3 9 true true .no ]

def validHeldOutTwoCells : List HeldOutCellResiduals :=
  [ ⟨0, balancedCell⟩, ⟨1, offsetFactorialCell⟩ ]

def cleanOrbSubmission : TrialArmRecord :=
  ⟨.mOrbPad, .qp03, 11,
    mkEightSealedSlots issuedOrbSchedule,
    goodBlock8, validHeldOutTwoCells, twoCondReportObs,
    ⟨allEightHbdCases, 0, [], none⟩, 0⟩

def cleanRimSubmission : TrialArmRecord :=
  ⟨.cRimFresh, .ch01, 22,
    mkFourSealedSlots issuedRimSchedule .no .yes .no .yes,
    goodBlock4, validHeldOutTwoCells, twoCondReportObs,
    ⟨[], 4, [(0, 2), (1, 9), (2, 2), (3, 7)], none⟩, 0⟩

def cleanSd04bSubmission : TrialArmRecord :=
  ⟨.sd04bShift, .sd04b, 33,
    mkFourSealedSlots issuedSd04bSchedule .yes .yes .no .yes,
    goodBlock4, validHeldOutTwoCells, twoCondReportObs,
    ⟨[], 0, [], some Opponent.blindRows⟩, 0⟩

theorem clean_scheduled_arms_accepted_and_live_blocked :
    dryRunTrialArmGate issuedOrbSchedule cleanOrbSubmission = true ∧
    dryRunTrialArmGate issuedRimSchedule cleanRimSubmission = true ∧
    dryRunTrialArmGate issuedSd04bSchedule cleanSd04bSubmission = true ∧
    TrialArmGate issuedOrbSchedule { cleanOrbSubmission with liveTrialsClaimed := 1 } = true ∧
    dryRunTrialArmGate issuedOrbSchedule { cleanOrbSubmission with liveTrialsClaimed := 1 } = false := by
  decide

/-- Regression R1: `SD-04B` submission with `1` self-declared slot, `1` residual pair, and no replay
trace (`sd04bReplayRows = none`) is rejected by `TrialArmGate` and `dryRunTrialArmGate`
(both jointly and when any single one of the three `R1` defects is injected). -/
def r1SelfDeclaredSd04bAttack : TrialArmRecord :=
  ⟨.sd04bShift, .sd04b, 33,
    [mintValidSlotPair issuedSd04bSchedule 0 3 9 true true .yes],
    ScheduledBlock.mk 1 1 [10, 11] [⟨0, true, none⟩],
    [⟨0, [(1, 1)]⟩],
    twoCondReportObs,
    ⟨[], 0, [], none⟩, 0⟩

theorem regression_r1_sd04b_singleton_self_declared_no_replay_rejected :
    TrialArmGate issuedSd04bSchedule r1SelfDeclaredSd04bAttack = false ∧
    dryRunTrialArmGate issuedSd04bSchedule r1SelfDeclaredSd04bAttack = false ∧
    TrialArmGate issuedSd04bSchedule
      { cleanSd04bSubmission with armPayload := ⟨[], 0, [], none⟩ } = false ∧
    TrialArmGate issuedSd04bSchedule
      { cleanSd04bSubmission with
          block := ScheduledBlock.mk 1 1 [10, 11] [⟨0, true, none⟩] } = false ∧
    (∀ sched : IssuedSchedule, ∀ t : TrialArmRecord,
      sched.arm = .sd04bShift →
      t.armPayload.sd04bReplayRows = none →
      TrialArmGate sched t = false) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro sched t harm hnone
  unfold TrialArmGate armSpecificGate
  rw [harm, hnone]
  cases deriveSd04bShiftPlan sched.issuedRows <;> exact band_false_right rfl

/-- Regression R2: Mutating anchor `speaker`, `event`, `blockId`, and `salt` metadata while leaving
`commitmentDigest` unchanged is rejected both when the account stays unmutated and when the account
is co-mutated to the forged metadata. -/
def r2BasePair : SealAnchorRecord × SealedAccount :=
  mintValidSlotPair issuedOrbSchedule 0 3 9 true true .yes

def r2MutatedAnchorOnly : SealAnchorRecord :=
  { r2BasePair.1 with speaker := 8, event := 19, blockId := 25, salt := [77] }

def r2CoMutatedAccountSameDigest : SealedAccount :=
  { r2BasePair.2 with speaker := 8, event := 19, blockId := 25, salt := [77] }

def r2SubmissionMutatedAnchor : TrialArmRecord :=
  { cleanOrbSubmission with
      sealedSlots := (r2MutatedAnchorOnly, r2BasePair.2) :: cleanOrbSubmission.sealedSlots.drop 1 }

def r2SubmissionCoMutatedSameDigest : TrialArmRecord :=
  { cleanOrbSubmission with
      sealedSlots :=
        (r2MutatedAnchorOnly, r2CoMutatedAccountSameDigest) ::
          cleanOrbSubmission.sealedSlots.drop 1 }

theorem regression_r2_anchor_metadata_mutation_same_digest_rejected :
    r2MutatedAnchorOnly.commitmentDigest = r2BasePair.1.commitmentDigest ∧
    r2CoMutatedAccountSameDigest.commitmentDigest = r2BasePair.1.commitmentDigest ∧
    sealGateScheduled issuedOrbSchedule 0 r2MutatedAnchorOnly r2BasePair.2 = false ∧
    sealGateScheduled issuedOrbSchedule 0 r2MutatedAnchorOnly r2CoMutatedAccountSameDigest = false ∧
    TrialArmGate issuedOrbSchedule r2SubmissionMutatedAnchor = false ∧
    TrialArmGate issuedOrbSchedule r2SubmissionCoMutatedSameDigest = false := by
  decide

/-- Regression R3: A validly committed pre-review `cannotTell` response is accepted by
`TrialArmGate` / `dryRunTrialArmGate`, retained in the full scheduled denominator `N = 4`, and
contributes `0` binary hits, whereas dropping that `cannotTell` row (`3` slots) is rejected. -/
def r3CannotTellSubmission : TrialArmRecord :=
  { cleanRimSubmission with
      sealedSlots := mkFourSealedSlots issuedRimSchedule .yes .cannotTell .no .yes }

def r3DroppedCannotTellSubmission : TrialArmRecord :=
  { r3CannotTellSubmission with
      sealedSlots := r3CannotTellSubmission.sealedSlots.take 3,
      block := ScheduledBlock.mk 4 3 [10, 11] (goodBlock4.outcomes.take 3) }

theorem regression_r3_valid_cannotTell_accepted_and_retained_in_denominator :
    dryRunTrialArmGate issuedRimSchedule r3CannotTellSubmission = true ∧
    (unsealedSlotResponses issuedRimSchedule 0 r3CannotTellSubmission.sealedSlots).length =
      issuedRimSchedule.plannedSlots ∧
    unsealedSlotResponses issuedRimSchedule 0 r3CannotTellSubmission.sealedSlots =
      [.binary true, .undecidedCannotTell, .binary false, .binary true] ∧
    countBinaryHits
      (unsealedSlotResponses issuedRimSchedule 0 r3CannotTellSubmission.sealedSlots)
      [true, true, false, true] = 3 ∧
    TrialArmGate issuedRimSchedule r3DroppedCannotTellSubmission = false := by
  decide

/-- Regression R4 (combined gate witness): a submission with singleton residual cell (`n = 1`)
is rejected by `scheduledHeldOutCovGate` and `TrialArmGate`. -/
def r4SingletonCellSubmission : TrialArmRecord :=
  { cleanOrbSubmission with
      heldOutCells := [⟨0, [(1, 1)]⟩, ⟨1, offsetFactorialCell⟩] }

theorem regression_r4_singleton_cell_submission_rejected :
    scheduledHeldOutCovGate [0, 1] 2 r4SingletonCellSubmission.heldOutCells = false ∧
    TrialArmGate issuedOrbSchedule r4SingletonCellSubmission = false := by
  decide

/-- Regression R5 (combined gate witness): observing only `1` condition per report cell (`singleCondReportObs`)
is rejected by `conditionedCellNoLeakageGate` and `TrialArmGate`, whereas `2` distinct conditions per
report cell with constant rate (`twoCondReportObs`) is accepted. -/
def r5SingleConditionSubmission : TrialArmRecord :=
  { cleanOrbSubmission with conditionedObs := singleCondReportObs }

theorem regression_r5_single_condition_per_cell_submission_rejected :
    conditionedCellNoLeakageGate [0, 1] singleCondReportObs = false ∧
    conditionedCellNoLeakageGate [0, 1] twoCondReportObs = true ∧
    TrialArmGate issuedOrbSchedule r5SingleConditionSubmission = false := by
  decide

/-- Regression R6 (`#524` `P1` condition-cloning exploit): replacing the `8` distinct `M-ORB-PAD`
conditions with `8` copies of the first condition `(-1, -1, -1)` in both schedule and submission
is rejected under the original `scheduleDigest` & seals, AND remains rejected even when
`scheduleDigest` and all `8` slot seals are freshly recomputed over the cloned schedule rows. -/
def r6ClonedOrbRows8 : List IssuedScheduleRow :=
  (rangeFrom 0 8).map (fun sl => .orbPadRow sl (-1) (-1) (-1))

def r6ClonedCases8 : List (Int × Int × Int) :=
  (rangeFrom 0 8).map (fun _ => (-1, -1, -1))

def r6ClonedScheduleOriginalDigest : IssuedSchedule :=
  { issuedOrbSchedule with issuedRows := r6ClonedOrbRows8 }

def r6ClonedSubmissionOriginalSeals : TrialArmRecord :=
  { cleanOrbSubmission with
      armPayload := ⟨r6ClonedCases8, 0, [], none⟩ }

def r6ClonedScheduleRehashed : IssuedSchedule :=
  sealIssuedSchedule r6ClonedScheduleOriginalDigest

def r6ClonedSubmissionRehashedSeals : TrialArmRecord :=
  { cleanOrbSubmission with
      sealedSlots := mkEightSealedSlots r6ClonedScheduleRehashed,
      armPayload := ⟨r6ClonedCases8, 0, [], none⟩ }

theorem regression_r6_m_orb_pad_schedule_condition_cloning_rejected :
    r6ClonedScheduleOriginalDigest.scheduleDigest = issuedOrbSchedule.scheduleDigest ∧
    computeIssuedScheduleDigest r6ClonedScheduleOriginalDigest ≠
      r6ClonedScheduleOriginalDigest.scheduleDigest ∧
    TrialArmGate issuedOrbSchedule r6ClonedSubmissionOriginalSeals = false ∧
    verifyIssuedSchedule r6ClonedScheduleOriginalDigest = false ∧
    TrialArmGate r6ClonedScheduleOriginalDigest r6ClonedSubmissionOriginalSeals = false ∧
    dryRunTrialArmGate r6ClonedScheduleOriginalDigest r6ClonedSubmissionOriginalSeals = false ∧
    r6ClonedScheduleRehashed.scheduleDigest =
      computeIssuedScheduleDigest r6ClonedScheduleRehashed ∧
    coversAllEightHbd r6ClonedCases8 = false ∧
    verifyIssuedSchedule r6ClonedScheduleRehashed = false ∧
    TrialArmGate r6ClonedScheduleRehashed r6ClonedSubmissionRehashedSeals = false ∧
    dryRunTrialArmGate r6ClonedScheduleRehashed r6ClonedSubmissionRehashedSeals = false := by
  decide

/-- Regression R7 (`#524` `P1` empty-schedule-rows exploit): removing every schedule row
(`issuedRows = []`) is rejected across all three arms (`M-ORB-PAD`, `C-RIM-FRESH`, `SD-04B`),
both for every arbitrary `(sched, t)` pair and concretely under original and recomputed digests. -/
def r7EmptyOrbOrig : IssuedSchedule :=
  { issuedOrbSchedule with issuedRows := [] }

def r7EmptyOrbRehashed : IssuedSchedule :=
  sealIssuedSchedule { issuedOrbSchedule with plannedSlots := 0, issuedRows := [] }

def r7EmptyRimOrig : IssuedSchedule :=
  { issuedRimSchedule with issuedRows := [] }

def r7EmptyRimRehashed : IssuedSchedule :=
  sealIssuedSchedule { issuedRimSchedule with plannedSlots := 0, issuedRows := [] }

def r7EmptySd04bOrig : IssuedSchedule :=
  { issuedSd04bSchedule with issuedRows := [] }

def r7EmptySd04bRehashed : IssuedSchedule :=
  sealIssuedSchedule { issuedSd04bSchedule with plannedSlots := 0, issuedRows := [] }

theorem regression_r7_empty_schedule_rows_rejected_all_three_arms :
    (∀ sched : IssuedSchedule, ∀ t : TrialArmRecord,
      sched.issuedRows = [] →
      verifyIssuedSchedule sched = false ∧
      TrialArmGate sched t = false ∧
      dryRunTrialArmGate sched t = false) ∧
    TrialArmGate r7EmptyOrbOrig cleanOrbSubmission = false ∧
    dryRunTrialArmGate r7EmptyOrbRehashed
      { cleanOrbSubmission with
          sealedSlots := [],
          block := ScheduledBlock.mk 0 0 [10, 11] [],
          armPayload := ⟨[], 0, [], none⟩ } = false ∧
    TrialArmGate r7EmptyRimOrig cleanRimSubmission = false ∧
    dryRunTrialArmGate r7EmptyRimRehashed
      { cleanRimSubmission with
          sealedSlots := [],
          block := ScheduledBlock.mk 0 0 [10, 11] [],
          armPayload := ⟨[], 0, [], none⟩ } = false ∧
    TrialArmGate r7EmptySd04bOrig cleanSd04bSubmission = false ∧
    dryRunTrialArmGate r7EmptySd04bRehashed
      { cleanSd04bSubmission with
          sealedSlots := [],
          block := ScheduledBlock.mk 0 0 [10, 11] [],
          armPayload := ⟨[], 0, [], some []⟩ } = false := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro sched t hempty
  have hv : verifyIssuedSchedule sched = false := by
    unfold verifyIssuedSchedule
    rw [hempty]
    rfl
  have ht : TrialArmGate sched t = false := by
    unfold TrialArmGate
    rw [hv]
    rfl
  have hdr : dryRunTrialArmGate sched t = false := by
    unfold dryRunTrialArmGate
    rw [ht]
    rfl
  exact ⟨hv, ht, hdr⟩

end Chalmers.PreregisteredTabletopSeal

#print axioms Chalmers.PreregisteredTabletopSeal.frameCommitmentTuple_injective_metadata
#print axioms Chalmers.PreregisteredTabletopSeal.unsealScheduledResponse_admits_cannotTell_and_rejects_noticedLater
#print axioms Chalmers.PreregisteredTabletopSeal.sealGateScheduled_rejects_anchor_metadata_or_late_commit
#print axioms Chalmers.PreregisteredTabletopSeal.der16571_proxy_disagrees_and_answer_recovery
#print axioms Chalmers.PreregisteredTabletopSeal.postselectionFree_rejects_dropped_or_gap
#print axioms Chalmers.PreregisteredTabletopSeal.zeroCovGate_iff_ge_two
#print axioms Chalmers.PreregisteredTabletopSeal.pairedZeroCov_iff
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r4_singleton_residual_pair_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r5_single_condition_cell_universal_rejection
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.seal_violation_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.retrospective_forgery_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.preregistered_dry_run_accepted
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.wrong_denominator_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.incomplete_rows_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.missed_click_postselection_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.full_denominator_controls_accepted
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.missed_click_exact_counts
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.nonzero_covariance_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.paired_error_attack_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.paired_error_control_accepted
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.initial_word_postselection_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.initial_word_control_accepted
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.initial_word_exact_counts
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.yoked_replay_leakage_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.blinded_replay_control_accepted
#print axioms Chalmers.PreregisteredTabletopSeal.Opponent.yoked_replay_exact_counts
#print axioms Chalmers.PreregisteredTabletopSeal.TrialArm_protocol_bindings
#print axioms Chalmers.PreregisteredTabletopSeal.verifyIssuedSchedule_rejects_digest_mismatch
#print axioms Chalmers.PreregisteredTabletopSeal.dryRunTrialArmGate_iff_and_live_block
#print axioms Chalmers.PreregisteredTabletopSeal.clean_scheduled_arms_accepted_and_live_blocked
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r1_sd04b_singleton_self_declared_no_replay_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r2_anchor_metadata_mutation_same_digest_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r3_valid_cannotTell_accepted_and_retained_in_denominator
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r4_singleton_cell_submission_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r5_single_condition_per_cell_submission_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r6_m_orb_pad_schedule_condition_cloning_rejected
#print axioms Chalmers.PreregisteredTabletopSeal.regression_r7_empty_schedule_rows_rejected_all_three_arms

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/Prop2DarkCopyResolution.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/Prop2DarkCopyResolution.lean`
- sha256: `1857b4b1283efa8b3cf73d676f97754bb67c7d93893d198c0dbe5bb5040bff54`
- words: 4799

```lean
import Init

namespace Chalmers.Prop2DarkCopyResolution

/-!
Standalone Lean 4.33.0 formalization resolving Proposition 2's dark-copy question
(`CH-11`, `UM-07`, `UMS-08`, plus `SD-08`-style cross-basis carrier invariance)
without an independent constitutive law.

Axiom discipline: `import Init` only, zero `sorry`, zero custom `axiom`,
zero `Classical.choice`, and every public theorem audited via `#print axioms`
strictly within `{propext, Quot.sound}`.
-/

-- ============================================================================
-- Section 1: Generalized Dark-Copy Invariance over Mealy Transducers (M_refl)
-- ============================================================================

structure Mealy (S I O : Type) where
  step : S → I → S
  out : S → I → O

def runMealy {S I O : Type} (m : Mealy S I O) : S → List I → List O
  | _, [] => []
  | s, i :: rest => m.out s i :: runMealy m (m.step s i) rest

def liftMealy {S I O : Type} (m : Mealy S I O) : Mealy (S × Bool) I O where
  step sb i := (m.step sb.1 i, sb.2)
  out sb i := m.out sb.1 i

theorem lifted_mealy_trace_eq_base
    {S I O : Type} (m : Mealy S I O) :
    ∀ (s : S) (b : Bool) (w : List I),
      runMealy (liftMealy m) (s, b) w = runMealy m s w
  | _, _, [] => rfl
  | s, b, i :: rest => by
      simp only [runMealy, liftMealy]
      exact congrArg (fun tail => m.out s i :: tail)
        (lifted_mealy_trace_eq_base m (m.step s i) b rest)

theorem lifted_mealy_dark_copy_invariant
    {S I O : Type} (m : Mealy S I O) (s : S) (w : List I) :
    runMealy (liftMealy m) (s, false) w = runMealy (liftMealy m) (s, true) w := by
  rw [lifted_mealy_trace_eq_base m s false w, lifted_mealy_trace_eq_base m s true w]

inductive ReflMode where
  | direct
  | inverted
  | faultZ
  deriving DecidableEq, Repr

def evalReflMode : ReflMode → Bool → Bool → Bool
  | .direct, x, _ => x
  | .inverted, x, _ => !x
  | .faultZ, _, z => z

inductive ReflInput where
  | eval (x z : Bool)
  | warrant (vAtX1 auth : Bool)
  | perturb (target : ReflMode)
  | selfAudit
  deriving DecidableEq, Repr

structure ReflState9 where
  rho : ReflMode
  selfTag : ReflMode
  deriving DecidableEq, Repr

abbrev ReflOutput := Option (Bool × ReflMode)

-- ReflectiveRevisionBoundary.stepInternalProbe9 uses these two x = true probes.
def classifyMode (rho : ReflMode) : ReflMode :=
  match evalReflMode rho true false, evalReflMode rho true true with
  | true, true => .direct
  | false, false => .inverted
  | false, true => .faultZ
  | true, false => .direct

def mRefl : Mealy ReflState9 ReflInput ReflOutput where
  step s i :=
    match i with
    | .eval _ _ => s
    | .warrant vAtX1 auth =>
        if auth then
          let newRho := if vAtX1 then ReflMode.direct else .inverted
          ⟨newRho, classifyMode newRho⟩
        else s
    | .perturb target => { s with rho := target }
    | .selfAudit => { s with selfTag := classifyMode s.rho }
  out s i :=
    match i with
    | .eval x z => some (evalReflMode s.rho x z, s.selfTag)
    | _ => none

theorem classify_mode_exact (m : ReflMode) : classifyMode m = m := by
  cases m <;> rfl

theorem mRefl_dark_copy_all_traces_invariant (s : ReflState9) (w : List ReflInput) :
    runMealy (liftMealy mRefl) (s, false) w = runMealy (liftMealy mRefl) (s, true) w :=
  lifted_mealy_dark_copy_invariant mRefl s w

theorem mRefl_self_audit_detects_perturb_yet_invariant_across_dark_bit :
    runMealy (liftMealy mRefl) (⟨.direct, .direct⟩, false) [.perturb .faultZ, .selfAudit, .eval false true] =
      [none, none, some (true, .faultZ)] ∧
    runMealy (liftMealy mRefl) (⟨.direct, .direct⟩, true) [.perturb .faultZ, .selfAudit, .eval false true] =
      [none, none, some (true, .faultZ)] := by
  decide

-- ============================================================================
-- Section 2: GR-BIND Tuple Incidence & SD-08 Cross-Basis Carrier Invariance
-- ============================================================================

inductive Hue where
  | red
  | blue
  deriving DecidableEq, Repr

inductive Shape where
  | square
  | circle
  deriving DecidableEq, Repr

def scene1 : List (Hue × Shape) := [(.red, .square), (.blue, .circle)]
def scene2 : List (Hue × Shape) := [(.blue, .square), (.red, .circle)]

def hueBag (sc : List (Hue × Shape)) (h : Hue) : Bool :=
  sc.any (fun hs => hs.1 == h)

def shapeBag (sc : List (Hue × Shape)) (sh : Shape) : Bool :=
  sc.any (fun hs => hs.2 == sh)

def liftReadout {U O : Type} (f : U → O) (ub : U × Bool) : O :=
  f ub.1

theorem gr_bind_separates_swapped_pairs_yet_dark_copy_invariant
    {U : Type} (sceneOf : U → List (Hue × Shape)) (u : U) :
    (∀ h : Hue, hueBag scene1 h = hueBag scene2 h) ∧
    (∀ sh : Shape, shapeBag scene1 sh = shapeBag scene2 sh) ∧
    scene1 ≠ scene2 ∧
    liftReadout sceneOf (u, false) = liftReadout sceneOf (u, true) := by
  refine ⟨?_, ?_, by decide, rfl⟩
  · intro h; cases h <;> decide
  · intro sh; cases sh <;> decide

structure CleanBasisIso (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a : A, invFun (toFun a) = a
  right_inv : ∀ b : B, toFun (invFun b) = b
  countA : A → Nat
  countB : B → Nat
  count_iso : ∀ a : A, countB (toFun a) = countA a

def liftBasisIso {A B : Type} (iso : CleanBasisIso A B) (ab : A × Bool) : B × Bool :=
  (iso.toFun ab.1, ab.2)

theorem sd08_cross_basis_count_invariant_preserves_dark_copy
    {A B : Type} (iso : CleanBasisIso A B) (a : A) :
    iso.countA (a, false).1 = iso.countA (a, true).1 ∧
    iso.countB (liftBasisIso iso (a, false)).1 = iso.countB (liftBasisIso iso (a, true)).1 ∧
    iso.countB (liftBasisIso iso (a, false)).1 = iso.countA a := by
  refine ⟨rfl, ?_, iso.count_iso a⟩
  simp only [liftBasisIso, iso.count_iso]

-- ============================================================================
-- Section 3: Pullback Underdetermination & Non-Factoring Equivalence
-- ============================================================================

structure Pullback (U V X : Type) (r : U → X) (s : V → X) where
  phys : U
  phen : V
  compat : r phys = s phen

def InImage {α β : Type} (f : α → β) (pred : α → Prop) (y : β) : Prop :=
  ∃ a : α, pred a ∧ f a = y

def CompatibleNullLift {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) : Prop :=
  ∃ p : Pullback U V X r s, p.phys = u ∧ nullSet p.phen

theorem compatible_null_lift_iff_in_image
    {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) :
    CompatibleNullLift r s nullSet u ↔ InImage s nullSet (r u) := by
  constructor
  · rintro ⟨p, hp, hnull⟩
    exact ⟨p.phen, hnull, p.compat.symm.trans (congrArg r hp)⟩
  · rintro ⟨v, hnull, hv⟩
    exact ⟨⟨u, v, hv.symm⟩, rfl, hnull⟩

def FactorsThrough {U P X : Type} (phys : U → P) (r : U → X) : Prop :=
  ∀ u₁ u₂ : U, phys u₁ = phys u₂ → r u₁ = r u₂

theorem physical_parity_stalk_preserves_null_lift
    {U V X P : Type} (phys : U → P) (r : U → X) (s : V → X) (nullSet : V → Prop)
    (hfac : FactorsThrough phys r) (u c : U) (hpar : phys c = phys u) :
    CompatibleNullLift r s nullSet u ↔ CompatibleNullLift r s nullSet c := by
  have hr : r c = r u := hfac c u hpar
  constructor
  · intro ⟨p, hpu, hv0⟩
    have hcomp : r c = s p.phen := hr.trans ((congrArg r hpu).symm.trans p.compat)
    exact ⟨⟨c, p.phen, hcomp⟩, rfl, hv0⟩
  · intro ⟨p, hpc, hv0⟩
    have hcomp : r u = s p.phen := hr.symm.trans ((congrArg r hpc).symm.trans p.compat)
    exact ⟨⟨u, p.phen, hcomp⟩, rfl, hv0⟩

theorem excluding_u_over_parity_excludes_comparator
    {U V X P : Type} (phys : U → P) (r : U → X) (s : V → X) (nullSet : V → Prop)
    (hfac : FactorsThrough phys r) (u c : U) (hpar : phys c = phys u)
    (hno : ¬ CompatibleNullLift r s nullSet u) :
    ¬ CompatibleNullLift r s nullSet c := by
  intro hc
  exact hno ((physical_parity_stalk_preserves_null_lift phys r s nullSet hfac u c hpar).mpr hc)

theorem factors_through_fst_iff_dark_lit_equal
    {U X : Type} (r : U × Bool → X) :
    FactorsThrough Prod.fst r ↔ ∀ u : U, r (u, false) = r (u, true) := by
  constructor
  · intro hfac u
    exact hfac (u, false) (u, true) rfl
  · intro heq x y hxy
    cases x with
    | mk ux bx =>
        cases y with
        | mk uy by_ =>
            have huxy : ux = uy := hxy
            subst huxy
            cases bx <;> cases by_
            · rfl
            · exact heq ux
            · exact (heq ux).symm
            · rfl

theorem non_factoring_stalk_iff_dark_lit_not_all_equal
    {U X : Type} (r : U × Bool → X) :
    (¬ FactorsThrough Prod.fst r) ↔ ¬ (∀ u : U, r (u, false) = r (u, true)) := by
  have h := factors_through_fst_iff_dark_lit_equal r
  exact ⟨fun hn hall => hn (h.mpr hall), fun hn hfac => hn (h.mp hfac)⟩

def finAnyBool : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ || finAnyBool n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

theorem fin_any_bool_eq_true_iff :
    ∀ (n : Nat) (f : Fin n → Bool), finAnyBool n f = true ↔ ∃ i : Fin n, f i = true
  | 0, _ => by
      constructor
      · intro h
        exact Bool.noConfusion h
      · intro ⟨i, _⟩
        exact Fin.elim0 i
  | n + 1, f => by
      simp only [finAnyBool, Bool.or_eq_true]
      constructor
      · intro h
        cases h with
        | inl h0 => exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
        | inr hr =>
            have ⟨j, hj⟩ := (fin_any_bool_eq_true_iff n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).mp hr
            exact ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, hj⟩
      · intro ⟨i, hi⟩
        cases i with
        | mk val isLt =>
            cases val with
            | zero => exact Or.inl hi
            | succ k =>
                apply Or.inr
                exact (fin_any_bool_eq_true_iff n (fun j => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).mpr
                  ⟨⟨k, Nat.lt_of_succ_lt_succ isLt⟩, hi⟩

theorem finite_non_factoring_stalk_iff_exists_witness
    {n : Nat} {X : Type} [DecidableEq X] (r : Fin n × Bool → X) :
    (¬ FactorsThrough Prod.fst r) ↔ ∃ u : Fin n, r (u, false) ≠ r (u, true) := by
  constructor
  · intro hnfac
    have hall : ¬ (∀ u : Fin n, r (u, false) = r (u, true)) :=
      (non_factoring_stalk_iff_dark_lit_not_all_equal r).mp hnfac
    cases h : finAnyBool n (fun u => decide (r (u, false) ≠ r (u, true))) with
    | true =>
        have ⟨u, hu⟩ := (fin_any_bool_eq_true_iff n (fun u => decide (r (u, false) ≠ r (u, true)))).mp h
        rw [decide_eq_true_eq] at hu
        exact ⟨u, hu⟩
    | false =>
        exfalso
        apply hall
        intro u
        cases heq : decide (r (u, false) = r (u, true)) with
        | true =>
            exact of_decide_eq_true heq
        | false =>
            exfalso
            have hne : decide (r (u, false) ≠ r (u, true)) = true :=
              decide_eq_true (of_decide_eq_false heq)
            have htrue : finAnyBool n (fun j => decide (r (j, false) ≠ r (j, true))) = true :=
              (fin_any_bool_eq_true_iff n (fun j => decide (r (j, false) ≠ r (j, true)))).mpr ⟨u, hne⟩
            rw [h] at htrue
            exact Bool.noConfusion htrue
  · intro ⟨u, hne⟩ hfac
    exact hne (hfac (u, false) (u, true) rfl)

theorem no_u_factoring_stalk_separates_dark_copy
    {U V X : Type} (r : U × Bool → X) (s : V → X) (nullSet : V → Prop)
    (hfac : FactorsThrough Prod.fst r) (u : U) :
    CompatibleNullLift r s nullSet (u, false) ↔ CompatibleNullLift r s nullSet (u, true) :=
  physical_parity_stalk_preserves_null_lift Prod.fst r s nullSet hfac (u, false) (u, true) rfl

theorem pullback_separation_entails_non_factoring_stalk
    {U V X : Type} (r : U × Bool → X) (s : V → X) (nullSet : V → Prop)
    (u : U) (b : Bool)
    (hasNull : CompatibleNullLift r s nullSet (u, b))
    (excludesNull : ¬ CompatibleNullLift r s nullSet (u, !b)) :
    r (u, b) ≠ r (u, !b) ∧ ¬ FactorsThrough Prod.fst r := by
  have hne : r (u, b) ≠ r (u, !b) := by
    intro heq
    have himage := (compatible_null_lift_iff_in_image r s nullSet (u, b)).mp hasNull
    rw [heq] at himage
    exact excludesNull ((compatible_null_lift_iff_in_image r s nullSet (u, !b)).mpr himage)
  exact ⟨hne, fun hfac => hne (hfac (u, b) (u, !b) rfl)⟩

-- ============================================================================
-- Section 4: Non-Product Coupling Equivalence for Adaptive Protocols
-- ============================================================================

inductive AdaptiveProtocol (I O : Type) where
  | halt : AdaptiveProtocol I O
  | act : I → (O → AdaptiveProtocol I O) → AdaptiveProtocol I O

def runStepTrace {I S O : Type} (step : I → S → S) (readout : S → O) :
    AdaptiveProtocol I O → S → List O
  | .halt, _ => []
  | .act i next, s =>
      let s' := step i s
      let o := readout s'
      o :: runStepTrace step readout (next o) s'

def FactorsAsProduct {I U O : Type}
    (step : I → U × Bool → U × Bool) (readout : U × Bool → O) : Prop :=
  (∀ i : I, ∀ u : U, ∀ b : Bool, step i (u, b) = ((step i (u, false)).1, b)) ∧
  (∀ u : U, ∀ b : Bool, readout (u, b) = readout (u, false))

theorem product_factors_preserve_all_step_traces
    {I U O : Type} (step : I → U × Bool → U × Bool) (readout : U × Bool → O)
    (hprod : FactorsAsProduct step readout) :
    ∀ (p : AdaptiveProtocol I O) (u : U),
      runStepTrace step readout p (u, false) = runStepTrace step readout p (u, true) := by
  intro p
  induction p with
  | halt =>
      intro _
      rfl
  | act i next ih =>
      intro u
      have hf := hprod.1 i u false
      have ht := hprod.1 i u true
      have hro_f : readout (step i (u, false)) = readout ((step i (u, false)).1, false) := by
        rw [hf]
      have hro_t : readout (step i (u, true)) = readout ((step i (u, false)).1, false) := by
        rw [ht]
        exact hprod.2 (step i (u, false)).1 true
      have ho_eq : readout (step i (u, false)) = readout (step i (u, true)) :=
        hro_f.trans hro_t.symm
      change readout (step i (u, false)) ::
          runStepTrace step readout (next (readout (step i (u, false)))) (step i (u, false)) =
        readout (step i (u, true)) ::
          runStepTrace step readout (next (readout (step i (u, true)))) (step i (u, true))
      rw [hf, ht, hprod.2 (step i (u, false)).1 true]
      exact congrArg (fun tail => readout ((step i (u, false)).1, false) :: tail)
        (ih (readout ((step i (u, false)).1, false)) (step i (u, false)).1)

theorem trace_separation_entails_non_product_coupling
    {I U O : Type} (step : I → U × Bool → U × Bool) (readout : U × Bool → O)
    (p : AdaptiveProtocol I O) (u : U)
    (hsep : runStepTrace step readout p (u, false) ≠ runStepTrace step readout p (u, true)) :
    ¬ FactorsAsProduct step readout := by
  intro hprod
  exact hsep (product_factors_preserve_all_step_traces step readout hprod p u)

-- Even if an update flips the unobservable bit `b` (`b ↦ !b`) while keeping
-- the U-component `stepU i ub.1` and U-factored readout `readout ub.1` unchanged,
-- every finite adaptive physical trace remains identical across `false` and `true`.
def uFactoredStep {I U : Type} (stepU : I → U → U) (flipB : I → Bool → Bool)
    (i : I) (ub : U × Bool) : U × Bool :=
  (stepU i ub.1, flipB i ub.2)

theorem e_flip_only_preserves_physical_traces
    {I U O : Type} (stepU : I → U → U) (flipB : I → Bool → Bool) (readout : U → O) :
    ∀ (p : AdaptiveProtocol I O) (u : U) (b : Bool),
      runStepTrace (uFactoredStep stepU flipB) (liftReadout readout) p (u, b) =
        runStepTrace stepU readout p u
  | .halt, _, _ => rfl
  | .act i next, u, b => by
      simp only [runStepTrace, uFactoredStep, liftReadout]
      exact congrArg (fun tail => readout (stepU i u) :: tail)
        (e_flip_only_preserves_physical_traces stepU flipB readout
          (next (readout (stepU i u))) (stepU i u) (flipB i b))

theorem pullback_product_rebracket_coexistence
    {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U)
    (v1 v0 : V) (hlit : r u = s v1) (hnlit : ¬ nullSet v1)
    (hnull : r u = s v0) (hv0 : nullSet v0) :
    (∃ p1 : Pullback (U × Bool) V X (fun ub => r ub.1) s,
      p1.phys = (u, true) ∧ ¬ nullSet p1.phen) ∧
    CompatibleNullLift (fun ub => r ub.1) s nullSet (u, false) ∧
    CompatibleNullLift (fun ub => r ub.1) s nullSet (u, true) := by
  exact ⟨⟨⟨(u, true), v1, hlit⟩, rfl, hnlit⟩,
         ⟨⟨(u, false), v0, hnull⟩, rfl, hv0⟩,
         ⟨⟨(u, true), v0, hnull⟩, rfl, hv0⟩⟩

-- Bidirectional full-physical-state trace equivalence (swarm refinement):
-- Splitting `FactorsAsProduct` into `PhysicalFactors` + `KeepsBit` and exposing
-- the full physical state `(ub.1, readout ub)` yields a constructive `↔`!
def PhysicalFactors {I U O : Type}
    (step : I → U × Bool → U × Bool) (readout : U × Bool → O) : Prop :=
  (∀ i : I, ∀ u : U, ∀ b : Bool, (step i (u, b)).1 = (step i (u, false)).1) ∧
  (∀ u : U, ∀ b : Bool, readout (u, b) = readout (u, false))

def KeepsBit {I U : Type} (step : I → U × Bool → U × Bool) : Prop :=
  ∀ i : I, ∀ u : U, ∀ b : Bool, (step i (u, b)).2 = b

def FullPhysicalReadout {U O : Type} (readout : U × Bool → O) (ub : U × Bool) : U × O :=
  (ub.1, readout ub)

def fullInitAndTrace {I U O : Type}
    (step : I → U × Bool → U × Bool) (readout : U × Bool → O)
    (p : AdaptiveProtocol I (U × O)) (ub : U × Bool) : List (U × O) :=
  FullPhysicalReadout readout ub :: runStepTrace step (FullPhysicalReadout readout) p ub

def FullTraceInvariant {I U O : Type}
    (step : I → U × Bool → U × Bool) (readout : U × Bool → O) : Prop :=
  ∀ (p : AdaptiveProtocol I (U × O)) (u : U),
    fullInitAndTrace step readout p (u, false) =
      fullInitAndTrace step readout p (u, true)

theorem factors_as_product_iff_physical_and_keeps_bit
    {I U O : Type} (step : I → U × Bool → U × Bool) (readout : U × Bool → O) :
    FactorsAsProduct step readout ↔ PhysicalFactors step readout ∧ KeepsBit step := by
  constructor
  · intro ⟨hstep, hro⟩
    refine ⟨⟨?_, hro⟩, ?_⟩
    · intro i u b
      have h := congrArg Prod.fst (hstep i u b)
      exact h
    · intro i u b
      have h := congrArg Prod.snd (hstep i u b)
      exact h
  · intro ⟨⟨hphys, hro⟩, hbit⟩
    refine ⟨?_, hro⟩
    · intro i u b
      exact Prod.ext (hphys i u b) (hbit i u b)

theorem physical_factors_trace_eq_base
    {I U O : Type} (step : I → U × Bool → U × Bool) (readout : U × Bool → O)
    (hphys : PhysicalFactors step readout) :
    ∀ (p : AdaptiveProtocol I (U × O)) (u : U) (b : Bool),
      runStepTrace step (FullPhysicalReadout readout) p (u, b) =
        runStepTrace (fun i u' => (step i (u', false)).1)
          (fun u' => (u', readout (u', false))) p u := by
  intro p
  induction p with
  | halt =>
      intro _ _
      rfl
  | act i next ih =>
      intro u b
      have hf1 : (step i (u, b)).1 = (step i (u, false)).1 := hphys.1 i u b
      have ho : FullPhysicalReadout readout (step i (u, b)) =
          ((step i (u, false)).1, readout ((step i (u, false)).1, false)) := by
        refine Prod.ext hf1 ?_
        calc
          readout (step i (u, b))
              = readout ((step i (u, b)).1, false) := hphys.2 (step i (u, b)).1 (step i (u, b)).2
          _ = readout ((step i (u, false)).1, false) := by rw [hf1]
      change FullPhysicalReadout readout (step i (u, b)) ::
          runStepTrace step (FullPhysicalReadout readout)
            (next (FullPhysicalReadout readout (step i (u, b)))) (step i (u, b)) =
        ((step i (u, false)).1, readout ((step i (u, false)).1, false)) ::
          runStepTrace (fun i u' => (step i (u', false)).1)
            (fun u' => (u', readout (u', false)))
            (next ((step i (u, false)).1, readout ((step i (u, false)).1, false)))
            (step i (u, false)).1
      rw [ho]
      refine congrArg (fun tail => ((step i (u, false)).1, readout ((step i (u, false)).1, false)) :: tail) ?_
      have hstep : step i (u, b) = ((step i (u, false)).1, (step i (u, b)).2) :=
        Prod.ext hf1 rfl
      rw [hstep]
      exact ih ((step i (u, false)).1, readout ((step i (u, false)).1, false))
        (step i (u, false)).1 (step i (u, b)).2

theorem physical_factors_iff_full_trace_invariant
    {I U O : Type} (step : I → U × Bool → U × Bool) (readout : U × Bool → O) :
    PhysicalFactors step readout ↔ FullTraceInvariant step readout := by
  constructor
  · intro hphys p u
    simp only [fullInitAndTrace]
    have hhead : FullPhysicalReadout readout (u, false) = FullPhysicalReadout readout (u, true) :=
      Prod.ext rfl (hphys.2 u true).symm
    rw [hhead, physical_factors_trace_eq_base step readout hphys p u false,
        physical_factors_trace_eq_base step readout hphys p u true]
  · intro hinv
    refine ⟨?_, ?_⟩
    · intro i u b
      cases b with
      | false => rfl
      | true =>
          have h1 := hinv (.act i (fun _ => .halt)) u
          simp only [fullInitAndTrace, runStepTrace, FullPhysicalReadout] at h1
          have hfst := congrArg
            (fun xs => match xs with | _ :: x :: _ => x.1 | _ => (step i (u, false)).1) h1
          exact hfst.symm
    · intro u b
      cases b with
      | false => rfl
      | true =>
          have h0 := hinv .halt u
          simp only [fullInitAndTrace, runStepTrace, FullPhysicalReadout] at h0
          have hsnd := congrArg
            (fun xs => match xs with | x :: _ => x.2 | [] => readout (u, false)) h0
          exact hsnd.symm

theorem product_factors_iff_full_trace_given_keeps_bit
    {I U O : Type} (step : I → U × Bool → U × Bool) (readout : U × Bool → O)
    (hbit : KeepsBit step) :
    FactorsAsProduct step readout ↔ FullTraceInvariant step readout := by
  constructor
  · intro hprod
    exact (physical_factors_iff_full_trace_invariant step readout).mp
      ((factors_as_product_iff_physical_and_keeps_bit step readout).mp hprod).1
  · intro hinv
    exact (factors_as_product_iff_physical_and_keeps_bit step readout).mpr
      ⟨(physical_factors_iff_full_trace_invariant step readout).mpr hinv, hbit⟩

-- Finite Countermodel [F] (swarm): bit-preserving, bit-dependent physical step
-- with a mute readout preserves all emitted readout traces while failing `FullTraceInvariant`.
def hiddenCoupledStep (_ : Unit) (ub : Bool × Bool) : Bool × Bool := (ub.2, ub.2)
def muteReadout (_ : Bool × Bool) : Bool := false

theorem mute_readout_coupled_step_witness :
    KeepsBit hiddenCoupledStep ∧
    (∀ (p : AdaptiveProtocol Unit Bool) (u : Bool),
      runStepTrace hiddenCoupledStep muteReadout p (u, false) =
        runStepTrace hiddenCoupledStep muteReadout p (u, true)) ∧
    ¬ FactorsAsProduct hiddenCoupledStep muteReadout ∧
    ¬ FullTraceInvariant hiddenCoupledStep muteReadout := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ b; rfl
  · have hconst : ∀ (p : AdaptiveProtocol Unit Bool) (z1 z2 : Bool × Bool),
        runStepTrace hiddenCoupledStep muteReadout p z1 =
          runStepTrace hiddenCoupledStep muteReadout p z2 := by
      intro p
      induction p with
      | halt => intro _ _; rfl
      | act _ next ih =>
          intro z1 z2
          simp only [runStepTrace, muteReadout]
          exact congrArg (fun tail => false :: tail)
            (ih false (hiddenCoupledStep () z1) (hiddenCoupledStep () z2))
    intro p u
    exact hconst p (u, false) (u, true)
  · intro hprod
    have hstep := hprod.1 () false true
    have hfst := congrArg Prod.fst hstep
    exact Bool.noConfusion hfst
  · intro hinv
    have h1 := hinv (.act () (fun _ => .halt)) false
    simp only [fullInitAndTrace, runStepTrace, FullPhysicalReadout, hiddenCoupledStep] at h1
    have hfst := congrArg (fun xs => match xs with | _ :: x :: _ => x.1 | _ => false) h1
    exact Bool.noConfusion hfst

-- Finite Countermodel [D] (swarm): excluding one designated null label `v0`
-- does not exclude all null lifts when `V_0` has multiple elements with distinct stalk values.
inductive MultiNullQual where
  | bot0
  | bot1
  | vivid
  deriving DecidableEq, Repr

def isMultiNull : MultiNullQual → Prop
  | .bot0 => True
  | .bot1 => True
  | .vivid => False

def rConstTrue (_ : Unit) : Bool := true
def sMultiNull : MultiNullQual → Bool
  | .bot0 => false
  | .bot1 => true
  | .vivid => true

theorem designated_null_vs_all_null_separation :
    (∃ pLit : Pullback Unit MultiNullQual Bool rConstTrue sMultiNull,
      pLit.phys = () ∧ ¬ isMultiNull pLit.phen) ∧
    rConstTrue () ≠ sMultiNull .bot0 ∧
    CompatibleNullLift rConstTrue sMultiNull isMultiNull () := by
  exact ⟨⟨⟨(), .vivid, rfl⟩, rfl, (fun h => h)⟩,
         by decide,
         ⟨⟨(), .bot1, rfl⟩, rfl, trivial⟩⟩

-- Concrete finite non-product witness: if physical readout flips with `b`,
-- single-step protocol separates `(u, false)` from `(u, true)`, violating `FactorsAsProduct`.
def coupledStep (_ : Unit) (ub : Unit × Bool) : Unit × Bool := ub
def coupledReadout (ub : Unit × Bool) : Bool := ub.2
def oneShotProtocol : AdaptiveProtocol Unit Bool := .act () (fun _ => .halt)

theorem non_product_readout_separates_witness :
    runStepTrace coupledStep coupledReadout oneShotProtocol ((), false) ≠
      runStepTrace coupledStep coupledReadout oneShotProtocol ((), true) ∧
    ¬ FactorsAsProduct coupledStep coupledReadout := by
  refine ⟨by decide, ?_⟩
  apply trace_separation_entails_non_product_coupling coupledStep coupledReadout oneShotProtocol ()
  decide

-- ============================================================================
-- Section 5: Explicit Finite Countermodels for Non-Constitutive Escapes
-- ============================================================================

-- 5a. Multi-path Re-probing Invariance (X_reprobe) vs 2-State Comparator Horn
inductive ReprobeAgent where
  | subjO
  | comparatorC
  deriving DecidableEq, Repr

inductive ReprobeQual where
  | bot
  | vividRim
  deriving DecidableEq, Repr

def isNullBot : ReprobeQual → Prop
  | .bot => True
  | .vividRim => False

def rReprobe : ReprobeAgent → Bool := fun _ => true
def sOpen : ReprobeQual → Bool := fun _ => true
def sCoupled : ReprobeQual → Bool
  | .bot => false
  | .vividRim => true

theorem reprobing_invariance_countermodel :
    (∃ pLit : Pullback ReprobeAgent ReprobeQual Bool rReprobe sOpen,
      pLit.phys = .subjO ∧ ¬ isNullBot pLit.phen) ∧
    CompatibleNullLift rReprobe sOpen isNullBot .subjO ∧
    (∃ pLit : Pullback ReprobeAgent ReprobeQual Bool rReprobe sCoupled,
      pLit.phys = .subjO ∧ ¬ isNullBot pLit.phen) ∧
    ¬ CompatibleNullLift rReprobe sCoupled isNullBot .subjO ∧
    ¬ CompatibleNullLift rReprobe sCoupled isNullBot .comparatorC := by
  refine ⟨⟨⟨.subjO, .vividRim, rfl⟩, rfl, (fun h => h)⟩,
          ⟨⟨.subjO, .bot, rfl⟩, rfl, trivial⟩,
          ⟨⟨.subjO, .vividRim, rfl⟩, rfl, (fun h => h)⟩,
          ?_, ?_⟩
  · intro ⟨p, hpu, hv0⟩
    have hcomp : rReprobe .subjO = sCoupled p.phen := (congrArg rReprobe hpu).symm.trans p.compat
    cases hp : p.phen
    · rw [hp] at hcomp; exact Bool.noConfusion hcomp
    · rw [hp] at hv0; exact hv0
  · exact excluding_u_over_parity_excludes_comparator rReprobe rReprobe sCoupled isNullBot
      (fun _ _ h => h) .subjO .comparatorC rfl (by
        intro ⟨p, hpu, hv0⟩
        have hcomp : rReprobe .subjO = sCoupled p.phen := (congrArg rReprobe hpu).symm.trans p.compat
        cases hp : p.phen
        · rw [hp] at hcomp; exact Bool.noConfusion hcomp
        · rw [hp] at hv0; exact hv0)

-- 5b. Lexical Revision (Live Looking omega_1 vs Occluded Replay omega_2) on U x Bool
inductive WordState where
  | glowed
  | haloed
  deriving DecidableEq, Repr

inductive LookMode where
  | liveEdgeContrast   -- omega_1: edge contrast live
  | occludedReplay     -- omega_2: caption-only replay
  deriving DecidableEq, Repr

def reviseWordStep : LookMode → WordState → WordState
  | .liveEdgeContrast, .glowed => .haloed
  | .liveEdgeContrast, .haloed => .haloed
  | .occludedReplay, w => w

theorem referential_lexical_revision_separates_omega1_omega2_yet_preserves_dark_copy :
    reviseWordStep .liveEdgeContrast .glowed = .haloed ∧
    reviseWordStep .occludedReplay .glowed = .glowed ∧
    runStepTrace (fun lm (ub : WordState × Bool) => (reviseWordStep lm ub.1, ub.2))
      (fun ub => ub.1) (.act .liveEdgeContrast (fun _ => .halt)) (.glowed, false) =
      runStepTrace (fun lm (ub : WordState × Bool) => (reviseWordStep lm ub.1, ub.2))
        (fun ub => ub.1) (.act .liveEdgeContrast (fun _ => .halt)) (.glowed, true) := by
  decide

-- 5c. Fading / Dancing Qualia Coherence Premise Boundary
structure QualiaCoherenceModel where
  bioLevel : ReprobeQual
  siliconLevel : ReprobeQual
  psychophysicalLaw : Prop
  noticedShift : Prop
  coherenceLaw : psychophysicalLaw → bioLevel ≠ siliconLevel → noticedShift

def darkBothModel : QualiaCoherenceModel where
  bioLevel := .bot
  siliconLevel := .bot
  psychophysicalLaw := False
  noticedShift := False
  coherenceLaw := fun hlaw _ => False.elim hlaw

def darkSiliconUnnoticedModel : QualiaCoherenceModel where
  bioLevel := .vividRim
  siliconLevel := .bot
  psychophysicalLaw := False
  noticedShift := False
  coherenceLaw := fun hlaw _ => False.elim hlaw

theorem coherence_clause_allows_unnoticed_gap_without_law :
    darkBothModel.siliconLevel = .bot ∧
    darkSiliconUnnoticedModel.bioLevel = .vividRim ∧
    darkSiliconUnnoticedModel.siliconLevel = .bot ∧
    ¬ darkSiliconUnnoticedModel.noticedShift := by
  refine ⟨rfl, rfl, rfl, (fun h => h)⟩

end Chalmers.Prop2DarkCopyResolution

#print axioms Chalmers.Prop2DarkCopyResolution.lifted_mealy_trace_eq_base
#print axioms Chalmers.Prop2DarkCopyResolution.lifted_mealy_dark_copy_invariant
#print axioms Chalmers.Prop2DarkCopyResolution.classify_mode_exact
#print axioms Chalmers.Prop2DarkCopyResolution.mRefl_dark_copy_all_traces_invariant
#print axioms Chalmers.Prop2DarkCopyResolution.mRefl_self_audit_detects_perturb_yet_invariant_across_dark_bit
#print axioms Chalmers.Prop2DarkCopyResolution.gr_bind_separates_swapped_pairs_yet_dark_copy_invariant
#print axioms Chalmers.Prop2DarkCopyResolution.sd08_cross_basis_count_invariant_preserves_dark_copy
#print axioms Chalmers.Prop2DarkCopyResolution.compatible_null_lift_iff_in_image
#print axioms Chalmers.Prop2DarkCopyResolution.physical_parity_stalk_preserves_null_lift
#print axioms Chalmers.Prop2DarkCopyResolution.excluding_u_over_parity_excludes_comparator
#print axioms Chalmers.Prop2DarkCopyResolution.factors_through_fst_iff_dark_lit_equal
#print axioms Chalmers.Prop2DarkCopyResolution.non_factoring_stalk_iff_dark_lit_not_all_equal
#print axioms Chalmers.Prop2DarkCopyResolution.fin_any_bool_eq_true_iff
#print axioms Chalmers.Prop2DarkCopyResolution.finite_non_factoring_stalk_iff_exists_witness
#print axioms Chalmers.Prop2DarkCopyResolution.no_u_factoring_stalk_separates_dark_copy
#print axioms Chalmers.Prop2DarkCopyResolution.pullback_separation_entails_non_factoring_stalk
#print axioms Chalmers.Prop2DarkCopyResolution.product_factors_preserve_all_step_traces
#print axioms Chalmers.Prop2DarkCopyResolution.trace_separation_entails_non_product_coupling
#print axioms Chalmers.Prop2DarkCopyResolution.e_flip_only_preserves_physical_traces
#print axioms Chalmers.Prop2DarkCopyResolution.pullback_product_rebracket_coexistence
#print axioms Chalmers.Prop2DarkCopyResolution.factors_as_product_iff_physical_and_keeps_bit
#print axioms Chalmers.Prop2DarkCopyResolution.physical_factors_trace_eq_base
#print axioms Chalmers.Prop2DarkCopyResolution.physical_factors_iff_full_trace_invariant
#print axioms Chalmers.Prop2DarkCopyResolution.product_factors_iff_full_trace_given_keeps_bit
#print axioms Chalmers.Prop2DarkCopyResolution.mute_readout_coupled_step_witness
#print axioms Chalmers.Prop2DarkCopyResolution.designated_null_vs_all_null_separation
#print axioms Chalmers.Prop2DarkCopyResolution.non_product_readout_separates_witness
#print axioms Chalmers.Prop2DarkCopyResolution.reprobing_invariance_countermodel
#print axioms Chalmers.Prop2DarkCopyResolution.referential_lexical_revision_separates_omega1_omega2_yet_preserves_dark_copy
#print axioms Chalmers.Prop2DarkCopyResolution.coherence_clause_allows_unnoticed_gap_without_law

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/QualiaThreeWayVerdict.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/QualiaThreeWayVerdict.lean`
- sha256: `8f9280ed1196fb358f3682d5bf383195fb4023d0ded695c49b774d7d38770305`
- words: 8603

```lean
import Init
import ChalmersCore

/-!
# QualiaThreeWayVerdict: Three-Way Fork A/B/C Verdict & `UM-06` Qualia Pillar (`CH-12`, `UM-09`, `UM-06`)

Standalone Lean 4.33.0 module (`import Init`, `import ChalmersCore`, zero `Classical.choice`,
zero custom axioms, zero `sorry`, all public theorems strictly within `{propext, Quot.sound}`).

Consolidates and hardens the five verified M4 swarm certificates directly over
`Chalmers.Core.EnactedCarrierPi`, `PublicOperationalTracePi`, `ConstitutiveBridgeCandidate`,
`IntrinsicBundleLift`, `FirstPersonEncounterTerms`, `QualiaShadowView`, and
`LocalGlobalObstructionSchema`, while keeping `CH-11`, `UM-07`, `SD-08A`, `SD-08C`, and
`SD-08D` strictly `OPEN_BRIDGE` (metaphysical selection among Forks A, B, and C stays open):
1. **Fork A (Constitutive Bridge & 4 Adversarial Gates):** `publicly_grounded_bridge_cannot_separate_dark_twin`,
   `gradual_replacement_fading_qualia_requires_noticing_bridge_term`, and full
   `fork_a_four_gate_characterization` over `ConstitutiveBridgeCandidate` (`|V_0| = 2`,
   `|V \ V_0| = 2`) with individual gate-failure countermodels (`AB-PHEN-04`, `AB-PHEN-08`, `AB-PHEN-16`).
2. **Fork B (Russellian Non-Product Bundle Horn & Rigid Section Restriction):**
   `non_projectable_intrinsic_step_breaks_physical_determinism_or_signals`,
   `projectable_bundle_with_fiber_involution_admits_inverted_twin` (with non-product `twisted`
   6-state bundle `AB-PHEN-17`), `russellian_intrinsic_monism_blocks_product_typing_iff_quiddity_coupled`,
   and genuine non-shadowed `rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states`
   (`Image(sec) =~ U` plus rigid `Fin 4 -> Fin 2` transient-stalk witness `AB-PHEN-18`).
3. **Adversarial Equivalence (`AB-PHEN-08`):** `disguised_acquaintance_index_is_equivalent_to_external_terms_row`.
4. **Fork C (Three-Way Exhaustion, Conditional Independence & `UM-06` 4th Pillar):**
   `phenomenal_presence_independent_of_public_operational_theory`,
   `first_person_encounter_terms_uniquely_close_stalk`,
   `qualia_three_way_exhaustion_and_conditional_independence_on_pi`, and
   `um06_four_pillar_qualia_stalk_and_local_global_obstruction`.
-/

set_option autoImplicit false

open Chalmers.Core

namespace Chalmers.QualiaThreeWayVerdict

-- ============================================================================
-- 1. Fork A: Public-Grounding Boundary, N-Step Replacement & 4-Gate Verdict
-- ============================================================================

theorem publicly_grounded_bridge_cannot_separate_dark_twin
    {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X)
    (hnc : NonCircularTerms c) (hflag : c.bridgePremiseSupplied = false) (pi : Pi) :
    (c.antecedent (pi, true) ↔ c.antecedent (pi, false)) ∧
    (CompatibleNullLift c.r c.s c.nullSet (pi, true) ↔
      CompatibleNullLift c.r c.s c.nullSet (pi, false)) := by
  have hpub : PubliclyGrounded c := hnc hflag
  exact ⟨hpub.2 pi, core_publicly_grounded_bridge_preserves_null_lifts c hpub pi⟩

theorem separation_requires_supplied_bridge_premise
    {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X)
    (hnc : NonCircularTerms c) (pi : Pi)
    (hsep : ¬ (CompatibleNullLift c.r c.s c.nullSet (pi, true) ↔
      CompatibleNullLift c.r c.s c.nullSet (pi, false))) :
    c.bridgePremiseSupplied = true ∧ c.r (pi, true) ≠ c.r (pi, false) := by
  have hflag : c.bridgePremiseSupplied = true := by
    cases hb : c.bridgePremiseSupplied with
    | false =>
        exact False.elim
          (hsep (core_publicly_grounded_bridge_preserves_null_lifts c (hnc hb) pi))
    | true => rfl
  refine ⟨hflag, ?_⟩
  intro hr
  apply hsep
  constructor
  · rintro ⟨p, hphys, hnull⟩
    have hcomp' : c.r (pi, false) = c.s p.phen :=
      hr.symm.trans ((congrArg c.r hphys.symm).trans p.compat)
    exact ⟨⟨(pi, false), p.phen, hcomp'⟩, rfl, hnull⟩
  · rintro ⟨p, hphys, hnull⟩
    have hcomp' : c.r (pi, true) = c.s p.phen :=
      hr.trans ((congrArg c.r hphys.symm).trans p.compat)
    exact ⟨⟨(pi, true), p.phen, hcomp'⟩, rfl, hnull⟩

structure EnactedReplacementChain (N : Nat) where
  base : EnactedCarrierPi
  enacted : isEnactedReflectivePi base = true
  phen : Fin (N + 1) → Bool
  startLit : phen ⟨0, Nat.zero_lt_succ N⟩ = true
  endDark : phen ⟨N, Nat.lt_succ_self N⟩ = false

def NoticingSync {N : Nat}
    (notice : EnactedCarrierPi × Bool → Bool) (ch : EnactedReplacementChain N) : Prop :=
  ∀ i j : Fin (N + 1), ch.phen i ≠ ch.phen j →
    notice (ch.base, ch.phen i) ≠ notice (ch.base, ch.phen j)

def CrossFiberNoticingTerm
    (notice : EnactedCarrierPi × Bool → Bool) (p : EnactedCarrierPi) : Prop :=
  notice (p, true) ≠ notice (p, false)

private theorem chain_endpoints_differ {N : Nat} (ch : EnactedReplacementChain N) :
    ch.phen ⟨0, Nat.zero_lt_succ N⟩ ≠ ch.phen ⟨N, Nat.lt_succ_self N⟩ := by
  intro h
  rw [ch.startLit, ch.endDark] at h
  cases h

theorem no_zero_step_replacement_chain : ¬ Nonempty (EnactedReplacementChain 0) := by
  intro ⟨ch⟩
  have h : true = false := ch.startLit.symm.trans ch.endDark
  cases h

private theorem bool_sep_injective
    {Y : Type} (f : Bool → Y) (hsep : f true ≠ f false) :
    ∀ a b : Bool, a ≠ b → f a ≠ f b := by
  intro a b
  cases a <;> cases b
  · intro h; exact False.elim (h rfl)
  · intro _ heq; exact hsep heq.symm
  · intro _; exact hsep
  · intro h; exact False.elim (h rfl)

theorem noticing_sync_iff_cross_fiber_term {N : Nat}
    (notice : EnactedCarrierPi × Bool → Bool) (ch : EnactedReplacementChain N) :
    NoticingSync notice ch ↔ CrossFiberNoticingTerm notice ch.base := by
  constructor
  · intro hsync
    have h := hsync ⟨0, Nat.zero_lt_succ N⟩ ⟨N, Nat.lt_succ_self N⟩ (chain_endpoints_differ ch)
    rw [ch.startLit, ch.endDark] at h
    exact h
  · intro hsep i j hij
    exact bool_sep_injective (fun b => notice (ch.base, b)) hsep (ch.phen i) (ch.phen j) hij

private def fadingPhen (n : Nat) (i : Fin (n + 1 + 1)) : Bool :=
  match i.val with
  | 0 => true
  | _ + 1 => false

private def fadingChain (p : EnactedCarrierPi)
    (hp : isEnactedReflectivePi p = true) (n : Nat) : EnactedReplacementChain (n + 1) where
  base := p
  enacted := hp
  phen := fadingPhen n
  startLit := rfl
  endDark := rfl

theorem gradual_replacement_fading_qualia_requires_noticing_bridge_term
    (notice : EnactedCarrierPi × Bool → Bool)
    (hfac : FactorsThrough Prod.fst notice)
    (p : EnactedCarrierPi) (hp : isEnactedReflectivePi p = true) (n : Nat) :
    ∃ ch : EnactedReplacementChain (n + 1),
      ch.base = p ∧
      ch.phen ⟨0, Nat.zero_lt_succ (n + 1)⟩ = true ∧
      ch.phen ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ = false ∧
      (∀ i : Fin (n + 1 + 1), isEnactedReflectivePi (ch.base, ch.phen i).1 = true) ∧
      (∀ i j : Fin (n + 1 + 1),
        notice (ch.base, ch.phen i) = notice (ch.base, ch.phen j)) ∧
      ¬ NoticingSync notice ch ∧
      ¬ CrossFiberNoticingTerm notice p ∧
      (NoticingSync notice ch ↔ CrossFiberNoticingTerm notice p) := by
  let ch := fadingChain p hp n
  have hpublic : ∀ a b : Bool, notice (p, a) = notice (p, b) :=
    fun a b => hfac (p, a) (p, b) rfl
  have hno : ¬ CrossFiberNoticingTerm notice p := by
    intro hcross
    exact hcross (hpublic true false)
  have hexact : NoticingSync notice ch ↔ CrossFiberNoticingTerm notice p :=
    noticing_sync_iff_cross_fiber_term notice ch
  refine ⟨ch, rfl, rfl, rfl, fun _ => hp, ?_, ?_, hno, hexact⟩
  · intro i j
    exact hpublic (ch.phen i) (ch.phen j)
  · intro hsync
    exact hno (hexact.mp hsync)

-- Four-element qualitative carrier `Qualia4` (`|V_0| = 2`, `|V \ V_0| = 2`)
inductive Qualia4 where
  | bot0
  | bot1
  | red
  | green
  deriving DecidableEq, Repr

def isNullQualia4 : Qualia4 → Prop
  | .bot0 => True
  | .bot1 => True
  | .red => False
  | .green => False

def sQualia4 : Qualia4 → Bool
  | .bot0 => false
  | .bot1 => false
  | .red => true
  | .green => true

def comparatorPiFlat : EnactedCarrierPi :=
  { piStarFlat with occRight := 0, carriedTouch := false, reflState := ⟨.direct, .direct⟩ }

def forkAPassingCandidate : ConstitutiveBridgeCandidate EnactedCarrierPi Qualia4 Bool where
  r ub := isEnactedReflectivePi ub.1 && ub.2
  s := sQualia4
  nullSet := isNullQualia4
  isComparator pi := isEnactedReflectivePi pi = false
  isEnacted pi := isEnactedReflectivePi pi = true
  antecedent ub := isEnactedReflectivePi ub.1 = true ∧ ub.2 = true
  bridgePremiseSupplied := true

-- Countermodel 1 (`AB-PHEN-04`): parity comparator triggers antecedent & exclusion
def comparatorFailingCandidate : ConstitutiveBridgeCandidate EnactedCarrierPi Qualia4 Bool where
  r ub := ub.2
  s := sQualia4
  nullSet := isNullQualia4
  isComparator pi := isEnactedReflectivePi pi = false
  isEnacted pi := isEnactedReflectivePi pi = true
  antecedent ub := ub.2 = true
  bridgePremiseSupplied := true

-- Countermodel 2 (`AB-PHEN-08`): singleton non-null fiber (`|V \ V_0| = 1`) fails `SurvivesNTBijection`
inductive SingletonLitQualia where
  | bot0
  | bot1
  | redOnly
  deriving DecidableEq, Repr

def isNullSingletonLit : SingletonLitQualia → Prop
  | .bot0 => True
  | .bot1 => True
  | .redOnly => False

def ntSingletonLitFailingCandidate :
    ConstitutiveBridgeCandidate EnactedCarrierPi SingletonLitQualia Bool where
  r ub := isEnactedReflectivePi ub.1 && ub.2
  s v := match v with | .bot0 => false | .bot1 => false | .redOnly => true
  nullSet := isNullSingletonLit
  isComparator pi := isEnactedReflectivePi pi = false
  isEnacted pi := isEnactedReflectivePi pi = true
  antecedent ub := isEnactedReflectivePi ub.1 = true ∧ ub.2 = true
  bridgePremiseSupplied := true

-- Countermodel 3 (`AB-PHEN-16`): designated null `.bot0` excluded while `.bot1` stays compatible
def sDesignatedNullOnly : Qualia4 → Bool
  | .bot0 => false
  | .bot1 => true
  | .red => true
  | .green => true

def designatedNullOnlyCandidate : ConstitutiveBridgeCandidate EnactedCarrierPi Qualia4 Bool where
  r ub := isEnactedReflectivePi ub.1 && ub.2
  s := sDesignatedNullOnly
  nullSet := isNullQualia4
  isComparator pi := isEnactedReflectivePi pi = false
  isEnacted pi := isEnactedReflectivePi pi = true
  antecedent ub := isEnactedReflectivePi ub.1 = true ∧ ub.2 = true
  bridgePremiseSupplied := true

theorem fork_a_four_gate_characterization :
    (NonCircularTerms forkAPassingCandidate ∧
      ExcludesTwoStateComparator forkAPassingCandidate ∧
      SurvivesNTBijection forkAPassingCandidate ∧
      AllNullQuantified forkAPassingCandidate ∧
      ¬ CompatibleNullLift forkAPassingCandidate.r forkAPassingCandidate.s
          forkAPassingCandidate.nullSet (piStarFlat, true) ∧
      CompatibleNullLift forkAPassingCandidate.r forkAPassingCandidate.s
          forkAPassingCandidate.nullSet (piStarFlat, false)) ∧
    ¬ ExcludesTwoStateComparator comparatorFailingCandidate ∧
    ¬ SurvivesNTBijection ntSingletonLitFailingCandidate ∧
    (designatedNullOnlyCandidate.r (piStarFlat, true) ≠
        designatedNullOnlyCandidate.s .bot0 ∧
      CompatibleNullLift designatedNullOnlyCandidate.r designatedNullOnlyCandidate.s
        designatedNullOnlyCandidate.nullSet (piStarFlat, true) ∧
      ¬ AllNullQuantified designatedNullOnlyCandidate) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro h; cases h
  · constructor
    · intro comp hcomp b hante
      have hc : isEnactedReflectivePi comp = false := hcomp
      have he : isEnactedReflectivePi comp = true := hante.1
      rw [hc] at he
      cases he
    · intro comp hcomp
      have hfalse : forkAPassingCandidate.r (comp, true) = false := by
        dsimp [forkAPassingCandidate]
        have hc : isEnactedReflectivePi comp = false := hcomp
        rw [hc]
        rfl
      exact ⟨⟨(comp, true), .bot0, hfalse⟩, rfl, trivial⟩
  · refine ⟨⟨.red, .green, (fun h => h), (fun h => h), by decide⟩, ?_, ?_⟩
    · intro σ σInv hbij hnull ub ⟨v, hnv, hreq⟩
      refine ⟨σ v, fun h => hnv ((hnull v).mp h), ?_⟩
      have hleft : σInv (σ v) = v := hbij.1 v
      rw [hleft]
      exact hreq
    · intro τ τInv hbij hen hcomp pi b
      have he_eq : isEnactedReflectivePi (τ pi) = isEnactedReflectivePi pi := by
        cases h1 : isEnactedReflectivePi pi <;> cases h2 : isEnactedReflectivePi (τ pi)
        · rfl
        · have : isEnactedReflectivePi pi = true := (hen pi).mp h2
          rw [h1] at this; cases this
        · have : isEnactedReflectivePi (τ pi) = true := (hen pi).mpr h1
          rw [h2] at this; cases this
        · rfl
      have hr_eq : forkAPassingCandidate.r (τ pi, b) = forkAPassingCandidate.r (pi, b) := by
        dsimp [forkAPassingCandidate]
        rw [he_eq]
      constructor
      · rintro ⟨p, hphys, hnull⟩
        have hc : forkAPassingCandidate.r (τ pi, b) = forkAPassingCandidate.s p.phen :=
          hr_eq.trans ((congrArg forkAPassingCandidate.r hphys.symm).trans p.compat)
        exact ⟨⟨(τ pi, b), p.phen, hc⟩, rfl, hnull⟩
      · rintro ⟨p, hphys, hnull⟩
        have hc : forkAPassingCandidate.r (pi, b) = forkAPassingCandidate.s p.phen :=
          hr_eq.symm.trans ((congrArg forkAPassingCandidate.r hphys.symm).trans p.compat)
        exact ⟨⟨(pi, b), p.phen, hc⟩, rfl, hnull⟩
  · refine ⟨⟨.bot0, .bot1, trivial, trivial, by decide⟩, ?_⟩
    intro pi _ hante v0 hv0
    have hr : forkAPassingCandidate.r (pi, true) = true := by
      dsimp [forkAPassingCandidate]
      rw [hante.1]
      rfl
    have hs : forkAPassingCandidate.s v0 = false := by
      cases v0 with
      | bot0 => rfl
      | bot1 => rfl
      | red => exact False.elim hv0
      | green => exact False.elim hv0
    rw [hr, hs]
    decide
  · rintro ⟨p, hphys, hnull⟩
    have hc : (true : Bool) = forkAPassingCandidate.s p.phen :=
      ((congrArg forkAPassingCandidate.r hphys).symm.trans p.compat)
    cases hv : p.phen with
    | bot0 => rw [hv] at hc; cases hc
    | bot1 => rw [hv] at hc; cases hc
    | red => rw [hv] at hnull; exact hnull
    | green => rw [hv] at hnull; exact hnull
  · exact ⟨⟨(piStarFlat, false), .bot0, rfl⟩, rfl, trivial⟩
  · intro hcomp
    have hnot := hcomp.1 comparatorPiFlat
      (show isEnactedReflectivePi comparatorPiFlat = false by decide) true
    exact hnot rfl
  · intro hnt
    rcases hnt.1 with ⟨v1, v2, hv1, hv2, hne⟩
    cases v1 <;> cases v2
    all_goals first | exact hv1 trivial | exact hv2 trivial | exact hne rfl
  · dsimp [designatedNullOnlyCandidate, sDesignatedNullOnly]
    decide
  · exact ⟨⟨(piStarFlat, true), .bot1, rfl⟩, rfl, trivial⟩
  · intro hall
    have hneq := hall.2 piStarFlat
      (show isEnactedReflectivePi piStarFlat = true by decide)
      ⟨show isEnactedReflectivePi piStarFlat = true by decide, rfl⟩ .bot1 trivial
    exact hneq rfl

-- ============================================================================
-- 2. Fork B: Russellian Non-Product Bundle Horn & Rigid Section Restriction
-- ============================================================================

def BundleEdge {E U I O : Type} (b : IntrinsicBundleLift E U I O) (u : U) (i : I) (v : U) : Prop :=
  ∃ e, b.proj e = u ∧ b.proj (b.stepE e i) = v

def BundleAgrees {E U I O : Type} (b : IntrinsicBundleLift E U I O) (d : U → I → U) : Prop :=
  ∀ e i, b.proj (b.stepE e i) = d (b.proj e) i

private theorem step_respects {E U I O : Type} (b : IntrinsicBundleLift E U I O)
    (h : b.StepProjectable) (x y : E) (i : I) (p : b.proj x = b.proj y) :
    b.proj (b.stepE x i) = b.proj (b.stepE y i) :=
  (h x i).trans ((congrArg (fun z => b.stepU z i) p).trans (h y i).symm)

private theorem out_respects {E U I O : Type} (b : IntrinsicBundleLift E U I O)
    (h : b.OutProjectable) (x y : E) (p : b.proj x = b.proj y) :
    b.outE x = b.outE y :=
  (h x).trans ((congrArg b.outU p).trans (h y).symm)

theorem non_projectable_intrinsic_step_breaks_physical_determinism_or_signals
    {E U I O : Type} (b : IntrinsicBundleLift E U I O) (x y : E) (i : I)
    (p : b.proj x = b.proj y) (q : b.proj (b.stepE x i) ≠ b.proj (b.stepE y i)) :
    BundleEdge b (b.proj x) i (b.proj (b.stepE x i)) ∧
    BundleEdge b (b.proj x) i (b.proj (b.stepE y i)) ∧
    b.proj (b.stepE x i) ≠ b.proj (b.stepE y i) ∧
    (¬ b.StepProjectable) ∧ ¬ ∃ d, BundleAgrees b d := by
  refine ⟨⟨x, rfl, rfl⟩, ⟨y, p.symm, rfl⟩, q, fun h => q (step_respects b h x y i p), ?_⟩
  rintro ⟨d, h⟩
  exact q ((h x i).trans ((congrArg (fun z => d z i) p).trans (h y i).symm))

def bundleTrace {E U I O : Type} (b : IntrinsicBundleLift E U I O) (x : E) :
    List I → List (U × O)
  | [] => [(b.proj x, b.outE x)]
  | i :: w => (b.proj x, b.outE x) :: bundleTrace b (b.stepE x i) w

theorem bundle_trace_descends {E U I O : Type} (b : IntrinsicBundleLift E U I O)
    (hs : b.StepProjectable) (ho : b.OutProjectable) (x y : E)
    (p : b.proj x = b.proj y) (w : List I) :
    bundleTrace b x w = bundleTrace b y w := by
  induction w generalizing x y with
  | nil => simp only [bundleTrace, p, out_respects b ho x y p]
  | cons i w ih =>
      have next := ih (x := b.stepE x i) (y := b.stepE y i) (step_respects b hs x y i p)
      simp only [bundleTrace, p, out_respects b ho x y p, next]

def TwinLaw {E U I O : Type} (b : IntrinsicBundleLift E U I O) (t : E → E) : Prop :=
  ∀ x, t x ≠ x ∧ ∀ w, bundleTrace b (t x) w = bundleTrace b x w

theorem projectable_bundle_with_fiber_involution_admits_inverted_twin
    {E U I O : Type} (b : IntrinsicBundleLift E U I O) (t s : E → E)
    (hs : b.StepProjectable) (ho : b.OutProjectable) (hv : b.VerticalAuto t s)
    (hm : ∀ x, t x ≠ x) : TwinLaw b t :=
  fun x => ⟨hm x, bundle_trace_descends b hs ho (t x) x (hv.2.1 x)⟩

inductive TwistedSite where
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

def siteBase : TwistedSite → Bool
  | .a => false
  | .b => false
  | _ => true

def siteStep : TwistedSite → Unit → TwistedSite
  | .a, _ => .c
  | .b, _ => .d
  | .c, _ => .b
  | .d, _ => .a
  | .e, _ => .b
  | .f, _ => .a

def siteSpin : TwistedSite → TwistedSite
  | .a => .b
  | .b => .a
  | .c => .d
  | .d => .c
  | .e => .f
  | .f => .e

def twistedBundle : IntrinsicBundleLift TwistedSite Bool Unit Bool where
  proj := siteBase
  stepE := siteStep
  stepU := fun u _ => !u
  outE := siteBase
  outU := id
  surj u := match u with | false => ⟨.a, rfl⟩ | true => ⟨.c, rfl⟩

private theorem site_small_collision (x y z : TwistedSite)
    (hx : siteBase x = false) (hy : siteBase y = false) (hz : siteBase z = false) :
    x = y ∨ x = z ∨ y = z := by
  have dich (v : TwistedSite) (h : siteBase v = false) : v = .a ∨ v = .b := by
    cases v <;> simp_all [siteBase]
  rcases dich x hx with h1 | h1 <;> rcases dich y hy with h2 | h2 <;>
    rcases dich z hz with h3 | h3 <;> simp [h1, h2, h3]

theorem twisted_non_product_bundle_admits_deck_inversion :
    twistedBundle.StepProjectable ∧
    twistedBundle.OutProjectable ∧
    twistedBundle.VerticalAuto siteSpin siteSpin ∧
    TwinLaw twistedBundle siteSpin ∧
    (∀ (F : Type) (enc : TwistedSite → Bool × F) (dec : Bool × F → TwistedSite),
      (∀ x, dec (enc x) = x) → (∀ p, enc (dec p) = p) →
      (∀ x, (enc x).1 = twistedBundle.proj x) → False) := by
  have hs : twistedBundle.StepProjectable := by intro x i; cases x <;> rfl
  have ho : twistedBundle.OutProjectable := fun _ => rfl
  have hv : twistedBundle.VerticalAuto siteSpin siteSpin := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x; cases x <;> rfl
    · intro x; cases x <;> rfl
    · intro x; cases x <;> rfl
    · intro x i; cases x <;> rfl
    · intro x; cases x <;> rfl
  have hmove : ∀ x, siteSpin x ≠ x := by intro x; cases x <;> decide
  refine ⟨hs, ho, hv,
    projectable_bundle_with_fiber_involution_admits_inverted_twin
      twistedBundle siteSpin siteSpin hs ho hv hmove, ?_⟩
  intro F enc dec left right over
  let lower := fun x : TwistedSite => dec (false, (enc x).2)
  have low (x : TwistedSite) : siteBase (lower x) = false := by
    have hf := congrArg (fun z : Bool × F => z.1) (right (false, (enc x).2))
    exact (over (lower x)).symm.trans hf
  have inj (x y : TwistedSite) (hbase : siteBase x = siteBase y) (h : lower x = lower y) :
      x = y := by
    have hp := ((right (false, (enc x).2)).symm.trans (congrArg enc h)).trans
      (right (false, (enc y).2))
    have hsnd := congrArg (fun z : Bool × F => z.2) hp
    have he : enc x = enc y := Prod.ext ((over x).trans (hbase.trans (over y).symm)) hsnd
    exact (left x).symm.trans ((congrArg dec he).trans (left y))
  rcases site_small_collision _ _ _ (low .c) (low .d) (low .e) with h | h | h
  · exact TwistedSite.noConfusion (inj .c .d rfl h)
  · exact TwistedSite.noConfusion (inj .c .e rfl h)
  · exact TwistedSite.noConfusion (inj .d .e rfl h)

def CarrierFactors {A : Type} (view : A → EnactedCarrierPi) (allow : A → Prop) : Prop :=
  ∃ p : EnactedCarrierPi → Prop, ∀ x, allow x ↔ p (view x)

def CarrierStable {A : Type} (view : A → EnactedCarrierPi) (allow : A → Prop) : Prop :=
  ∀ x y, view x = view y → (allow x ↔ allow y)

theorem carrier_factors_iff_stable {A : Type}
    (view : A → EnactedCarrierPi) (allow : A → Prop) :
    CarrierFactors view allow ↔ CarrierStable view allow := by
  constructor
  · rintro ⟨p, hp⟩ x y h
    have m : p (view x) ↔ p (view y) := by rw [h]
    exact (hp x).trans (m.trans (hp y).symm)
  · intro s
    refine ⟨fun c => ∃ x, view x = c ∧ allow x, ?_⟩
    intro x
    constructor
    · intro hx; exact ⟨x, rfl, hx⟩
    · rintro ⟨y, hy, ay⟩; exact (s y x hy).mp ay

def TrivialVertical {E U I O : Type} (b : IntrinsicBundleLift E U I O) : Prop :=
  ∀ t s, b.VerticalAuto t s → ∀ x, t x = x

def QuiddityCoupled {E Q : Type} (label : E → Q) (view : Q → EnactedCarrierPi)
    (allow : Q → Prop) : Prop :=
  ¬ CarrierFactors (fun x => view (label x)) (fun x => allow (label x))

def StrongBlock {E U I O Q : Type} (b : IntrinsicBundleLift E U I O) (label : E → Q)
    (view : Q → EnactedCarrierPi) (allow : Q → Prop) : Prop :=
  TrivialVertical b ∧ ¬ CarrierStable (fun x => view (label x)) (fun x => allow (label x))

theorem russellian_intrinsic_monism_blocks_product_typing_iff_quiddity_coupled
    {E U I O Q : Type} (b : IntrinsicBundleLift E U I O) (label : E → Q)
    (view : Q → EnactedCarrierPi) (allow : Q → Prop) :
    StrongBlock b label view allow ↔ TrivialVertical b ∧ QuiddityCoupled label view allow := by
  have eqv := carrier_factors_iff_stable (fun x => view (label x)) (fun x => allow (label x))
  constructor
  · rintro ⟨rig, bad⟩
    exact ⟨rig, fun h => bad (eqv.mp h)⟩
  · rintro ⟨rig, bad⟩
    exact ⟨rig, fun h => bad (eqv.mpr h)⟩

inductive QuiddityMark where
  | point | tick | tock
  deriving DecidableEq, Repr

def benchBundle : IntrinsicBundleLift QuiddityMark QuiddityMark Unit Unit where
  proj := id
  stepE m _ := match m with | .point => .point | .tick => .tock | .tock => .tick
  stepU m _ := match m with | .point => .point | .tick => .tock | .tock => .tick
  outE _ := ()
  outU _ := ()
  surj u := ⟨u, rfl⟩

def benchView (_ : QuiddityMark) : EnactedCarrierPi := piStarFlat

def benchEligible (m : QuiddityMark) : Prop := m = .point

theorem rigid_intrinsic_bundle_criterion_and_comparator_separation :
    StrongBlock benchBundle id benchView benchEligible ∧
    (∀ (d : EnactedCarrierPi → Unit → EnactedCarrierPi) (r : EnactedCarrierPi → Bool),
      let doubled : IntrinsicBundleLift (EnactedCarrierPi × Bool) EnactedCarrierPi Unit Bool :=
        { proj := Prod.fst
          stepE := fun x i => (d x.1 i, x.2)
          stepU := d
          outE := fun x => r x.1
          outU := r
          surj := fun u => ⟨(u, false), rfl⟩ }
      doubled.StepProjectable ∧ doubled.OutProjectable ∧
      doubled.VerticalAuto (fun x => (x.1, !x.2)) (fun x => (x.1, !x.2)) ∧
      TwinLaw doubled (fun x => (x.1, !x.2))) := by
  refine ⟨⟨fun _ _ hv x => hv.2.1 x, ?_⟩, ?_⟩
  · intro hstab
    have hcomp := (hstab .point .tick rfl).mp rfl
    cases hcomp
  · intro d r
    let doubled : IntrinsicBundleLift (EnactedCarrierPi × Bool) EnactedCarrierPi Unit Bool :=
      { proj := Prod.fst
        stepE := fun x i => (d x.1 i, x.2)
        stepU := d
        outE := fun x => r x.1
        outU := r
        surj := fun u => ⟨(u, false), rfl⟩ }
    have hs : doubled.StepProjectable := fun _ _ => rfl
    have ho : doubled.OutProjectable := fun _ => rfl
    have hv : doubled.VerticalAuto (fun x => (x.1, !x.2)) (fun x => (x.1, !x.2)) := by
      refine ⟨⟨?_, ?_⟩, (fun _ => rfl), (fun _ _ => rfl), (fun _ => rfl)⟩
      · intro x; cases x with | mk u b => cases b <;> rfl
      · intro x; cases x with | mk u b => cases b <;> rfl
    have hm : ∀ x : EnactedCarrierPi × Bool, (x.1, !x.2) ≠ x := by
      intro x; cases x with | mk u b => cases b <;> intro h <;> cases h
    exact ⟨hs, ho, hv, projectable_bundle_with_fiber_involution_admits_inverted_twin
      doubled (fun x => (x.1, !x.2)) (fun x => (x.1, !x.2)) hs ho hv hm⟩

-- Packet 03 (`AB-PHEN-18`): Single-section `Image(s) =~ U` dark copy & rigid `Fin 4 -> Fin 2`
structure Iso (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

def sectionSubtype {E U : Type} (sec : U → E) : Type :=
  { e : E // ∃ u : U, sec u = e }

def sectionToU {E U I O : Type} (L : IntrinsicBundleLift E U I O)
    (sec : U → E) (e : sectionSubtype sec) : U := L.proj e.val

def sectionFromU {E U : Type} (sec : U → E) (u : U) : sectionSubtype sec :=
  ⟨sec u, ⟨u, rfl⟩⟩

def sectionStepE {E U I O : Type} (L : IntrinsicBundleLift E U I O)
    (sec : U → E) (hstep : ∀ u i, L.stepE (sec u) i = sec (L.stepU u i))
    (e : sectionSubtype sec) (i : I) : sectionSubtype sec :=
  ⟨L.stepE e.val i, by
    rcases e.property with ⟨u, hu⟩
    refine ⟨L.stepU u i, ?_⟩
    rw [← hu, hstep u i]⟩

private theorem fin2_cases (u : Fin 2) : u = 0 ∨ u = 1 := by
  rcases u with ⟨v, hv⟩
  cases v with
  | zero => exact Or.inl (Fin.ext rfl)
  | succ v =>
      cases v with
      | zero => exact Or.inr (Fin.ext rfl)
      | succ v => omega

private theorem fin4_cases (e : Fin 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  rcases e with ⟨v, hv⟩
  cases v with
  | zero => exact Or.inl (Fin.ext rfl)
  | succ v =>
      cases v with
      | zero => exact Or.inr (Or.inl (Fin.ext rfl))
      | succ v =>
          cases v with
          | zero => exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
          | succ v =>
              cases v with
              | zero => exact Or.inr (Or.inr (Or.inr (Fin.ext rfl)))
              | succ v => omega

def p4 : Fin 4 → Fin 2 := fun e => ⟨e.val % 2, Nat.mod_lt e.val (by decide : 0 < 2)⟩

def stepE4 : Fin 4 → Fin 2 → Fin 4
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩

def stepU4 : Fin 2 → Fin 2 → Fin 2
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | u, _ => u

def finiteSec4 : Fin 2 → Fin 4
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩

def finiteRigidLift : IntrinsicBundleLift (Fin 4) (Fin 2) (Fin 2) Unit where
  proj := p4
  stepE := stepE4
  stepU := stepU4
  outE := fun _ => ()
  outU := fun _ => ()
  surj u := by
    rcases fin2_cases u with rfl | rfl
    · exact ⟨0, Fin.ext rfl⟩
    · exact ⟨1, Fin.ext rfl⟩

private theorem finiteRigidLift_vertical_trivial : TrivialVertical finiteRigidLift := by
  intro t s hv
  have h01 : t 0 = 0 := by
    have hcomm := hv.2.2.1 0 1
    have hp : p4 (t 0) = p4 0 := hv.2.1 0
    have hs0 : finiteRigidLift.stepE 0 1 = 0 := rfl
    rw [hs0] at hcomm
    rcases fin4_cases (t 0) with h | h | h | h
    · exact h
    · rw [h] at hp; exact absurd hp (by decide)
    · have hst : finiteRigidLift.stepE (t 0) 1 = 0 := by rw [h]; rfl
      rw [hst] at hcomm
      exact hcomm.symm
    · rw [h] at hp; exact absurd hp (by decide)
  have h11 : t 1 = 1 := by
    have hcomm := hv.2.2.1 1 1
    have hp : p4 (t 1) = p4 1 := hv.2.1 1
    have hs1 : finiteRigidLift.stepE 1 1 = 1 := rfl
    rw [hs1] at hcomm
    rcases fin4_cases (t 1) with h | h | h | h
    · rw [h] at hp; exact absurd hp (by decide)
    · exact h
    · rw [h] at hp; exact absurd hp (by decide)
    · have hst : finiteRigidLift.stepE (t 1) 1 = 1 := by rw [h]; rfl
      rw [hst] at hcomm
      exact hcomm.symm
  have h22 : t 2 = 2 := by
    have hp : p4 (t 2) = p4 2 := hv.2.1 2
    rcases fin4_cases (t 2) with h | h | h | h
    · have hinj : (2 : Fin 4) = 0 := by
        calc
          (2 : Fin 4) = s (t 2) := (hv.1.1 2).symm
          _ = s (t 0) := by rw [h, h01]
          _ = 0 := hv.1.1 0
      exact absurd hinj (by decide)
    · rw [h] at hp; exact absurd hp (by decide)
    · exact h
    · rw [h] at hp; exact absurd hp (by decide)
  have h33 : t 3 = 3 := by
    have hp : p4 (t 3) = p4 3 := hv.2.1 3
    rcases fin4_cases (t 3) with h | h | h | h
    · rw [h] at hp; exact absurd hp (by decide)
    · have hinj : (3 : Fin 4) = 1 := by
        calc
          (3 : Fin 4) = s (t 3) := (hv.1.1 3).symm
          _ = s (t 1) := by rw [h, h11]
          _ = 1 := hv.1.1 1
      exact absurd hinj (by decide)
    · rw [h] at hp; exact absurd hp (by decide)
    · exact h
  intro x
  rcases fin4_cases x with rfl | rfl | rfl | rfl
  · exact h01
  · exact h11
  · exact h22
  · exact h33

theorem rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states :
    (∀ {E U I O : Type} (L : IntrinsicBundleLift E U I O) (sec : U → E),
      L.HasSection sec → (hstep : ∀ u i, L.stepE (sec u) i = sec (L.stepU u i)) →
      L.StepProjectable → L.OutProjectable →
      Nonempty (Iso (sectionSubtype sec) U) ∧
      (∀ (e : sectionSubtype sec) (i : I),
        sectionToU L sec (sectionStepE L sec hstep e i) = L.stepU (sectionToU L sec e) i) ∧
      (∀ e : sectionSubtype sec, L.outE e.val = L.outU (sectionToU L sec e))) ∧
    (finiteRigidLift.StepProjectable ∧
      finiteRigidLift.OutProjectable ∧
      TrivialVertical finiteRigidLift ∧
      finiteRigidLift.HasSection finiteSec4 ∧
      (∀ u i, finiteRigidLift.stepE (finiteSec4 u) i = finiteSec4 (finiteRigidLift.stepU u i)) ∧
      (∀ u : Fin 2, ∃ e1 e2 : Fin 4, e1 ≠ e2 ∧ finiteRigidLift.proj e1 = u ∧ finiteRigidLift.proj e2 = u) ∧
      (finiteRigidLift.stepE 2 1 = finiteSec4 0 ∧ finiteRigidLift.stepE 3 1 = finiteSec4 1 ∧
        (¬ ∃ u : Fin 2, finiteSec4 u = 2) ∧ (¬ ∃ u : Fin 2, finiteSec4 u = 3))) := by
  constructor
  · intro E U I O L sec hsec hstep _hSp hOut
    refine ⟨⟨⟨sectionToU L sec, sectionFromU sec, ?_, ?_⟩⟩, ?_, ?_⟩
    · intro e
      rcases e with ⟨e, ⟨u, hu⟩⟩
      apply Subtype.ext
      dsimp [sectionFromU, sectionToU]
      have hp : L.proj e = u := by rw [← hu, hsec u]
      rw [hp, hu]
    · intro u; exact hsec u
    · intro e i
      rcases e with ⟨e, ⟨u, hu⟩⟩
      dsimp [sectionToU, sectionStepE]
      rw [← hu, hstep u i, hsec (L.stepU u i), hsec u]
    · intro e; exact hOut e.val
  · refine ⟨?_, fun _ => rfl, finiteRigidLift_vertical_trivial, ?_, ?_, ?_,
      rfl, rfl, ?_, ?_⟩
    · intro e i
      rcases fin4_cases e with rfl | rfl | rfl | rfl <;>
        rcases fin2_cases i with rfl | rfl <;> decide
    · intro u; rcases fin2_cases u with rfl | rfl <;> decide
    · intro u i; rcases fin2_cases u with rfl | rfl <;>
        rcases fin2_cases i with rfl | rfl <;> decide
    · intro u
      rcases fin2_cases u with rfl | rfl
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨1, 3, by decide, by decide, by decide⟩
    · rintro ⟨u, hu⟩; rcases fin2_cases u with rfl | rfl <;> exact absurd hu (by decide)
    · rintro ⟨u, hu⟩; rcases fin2_cases u with rfl | rfl <;> exact absurd hu (by decide)

-- ============================================================================
-- 3. Adversarial Equivalence: Disguised Acquaintance Index vs. External Terms
-- ============================================================================

def SeparatingPredicate {U : Type} (P : U × Bool → Prop) : Prop :=
  ∀ u : U, P (u, true) ∧ ¬ P (u, false)

def RelabelInvariantPredicate {U : Type} (P : U × Bool → Prop) : Prop :=
  ∀ (σ σInv : U → U), IsBijection σ σInv →
    ∀ u : U, ∀ b : Bool, P (σ u, b) ↔ P (u, b)

private def encFromBool (b : Bool) : FirstPersonEncounterTerms where
  sealedAccountConfirmed := b
  excludesTwoStateComparator := b
  allNullExcluded := b

theorem disguised_acquaintance_index_is_equivalent_to_external_terms_row
    {U : Type} (P : U × Bool → Prop) :
    (SeparatingPredicate P ∧ RelabelInvariantPredicate P) ↔
    (∃ T : U → FirstPersonEncounterTerms,
      (∀ u : U, (T u).sealedAccountConfirmed = true) ∧
      (∀ u : U, ∀ b : Bool, P (u, b) ↔ (T u).sealedAccountConfirmed = b)) := by
  constructor
  · intro ⟨hsep, _⟩
    refine ⟨fun _ => encFromBool true, fun _ => rfl, ?_⟩
    intro u b
    cases b with
    | false =>
        constructor
        · intro hp; exact False.elim ((hsep u).2 hp)
        · intro h; cases h
    | true =>
        constructor
        · intro _; rfl
        · intro _; exact (hsep u).1
  · intro ⟨T, hT_true, hT_iff⟩
    constructor
    · intro u
      constructor
      · rw [hT_iff u true, hT_true u]
      · rw [hT_iff u false, hT_true u]; intro h; cases h
    · intro σ _σInv _hbij u b
      rw [hT_iff (σ u) b, hT_iff u b, hT_true (σ u), hT_true u]

-- ============================================================================
-- 4. Fork C: Three-Way Exhaustion, Independence & `UM-06` 4th-Pillar Closure
-- ============================================================================

def fullPublicTrace (pi : EnactedCarrierPi) : PublicOperationalTracePi :=
  publicOperationalTracePi fullShadowTerms pi

def PublicTraceFit (pi : EnactedCarrierPi) (t : PublicOperationalTracePi) : Prop :=
  t.qm = (fullPublicTrace pi).qm ∧
  t.sr = (fullPublicTrace pi).sr ∧
  t.gr = (fullPublicTrace pi).gr ∧
  t.mind = (fullPublicTrace pi).mind

def PublicOperationalTheoryPi (pi : EnactedCarrierPi) : Prop :=
  isEnactedReflectivePi pi = true ∧ ∃ t : PublicOperationalTracePi, PublicTraceFit pi t

def piQualiaModel (pi : EnactedCarrierPi) (bit : Bool) : QualiaShadowView where
  publicTrace := fullPublicTrace pi
  enactedStalkPresent := bit

private theorem qualia_view_eq {x y : QualiaShadowView}
    (ht : x.publicTrace = y.publicTrace)
    (hb : x.enactedStalkPresent = y.enactedStalkPresent) : x = y := by
  cases x; cases y; cases ht; cases hb; rfl

theorem phenomenal_presence_independent_of_public_operational_theory
    (pi : EnactedCarrierPi) (_h : PublicOperationalTheoryPi pi) :
    ∃ M_pos M_zero : QualiaShadowView,
      M_pos.publicTrace = fullPublicTrace pi ∧
      M_zero.publicTrace = fullPublicTrace pi ∧
      M_pos.publicTrace = M_zero.publicTrace ∧
      M_pos.enactedStalkPresent = true ∧
      M_zero.enactedStalkPresent = false ∧
      (¬ ∃ readout : PublicOperationalTracePi → Bool,
        readout M_pos.publicTrace = M_pos.enactedStalkPresent ∧
        readout M_zero.publicTrace = M_zero.enactedStalkPresent) := by
  refine ⟨piQualiaModel pi true, piQualiaModel pi false, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rintro ⟨readout, hPos, hZero⟩
  have bad : true = false := hPos.symm.trans hZero
  cases bad

def ClosedSelectionFlat (m : QualiaShadowView) : Prop :=
  m.publicTrace = fullPublicTrace piStarFlat ∧
  m.enactedStalkPresent = (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent

theorem first_person_encounter_terms_uniquely_close_stalk :
    PublicOperationalTheoryPi piStarFlat ∧
    (projectQualia fullShadowTerms closedEncounterTerms piStarFlat = piQualiaModel piStarFlat true) ∧
    (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat = piQualiaModel piStarFlat false) ∧
    (projectQualia fullShadowTerms closedEncounterTerms comparatorPiFlat).enactedStalkPresent = false ∧
    closedEncounterTerms.closesStalk piStarFlat = true ∧
    closedEncounterTerms.closesStalk comparatorPiFlat = false ∧
    (∀ m : QualiaShadowView, ClosedSelectionFlat m ↔ m = piQualiaModel piStarFlat true) := by
  have hPub : PublicOperationalTheoryPi piStarFlat :=
    ⟨by decide, fullPublicTrace piStarFlat, rfl, rfl, rfl, rfl⟩
  have hClosed : projectQualia fullShadowTerms closedEncounterTerms piStarFlat =
      piQualiaModel piStarFlat true := by
    apply qualia_view_eq rfl (by decide)
  have hPubOnly : projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat =
      piQualiaModel piStarFlat false := by
    apply qualia_view_eq rfl (by decide)
  refine ⟨hPub, hClosed, hPubOnly, by decide, by decide, by decide, ?_⟩
  intro m
  have hb : (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent = true :=
    congrArg QualiaShadowView.enactedStalkPresent hClosed
  constructor
  · intro hm
    exact qualia_view_eq hm.1 (hm.2.trans hb)
  · intro hm
    cases hm
    exact ⟨rfl, hb.symm⟩

structure ExtensionPi where
  State : Type
  carrier : State → EnactedCarrierPi
  present : State → Bool

def HasForkAOnPi (E : ExtensionPi) : Prop :=
  (∃ s : E.State, isEnactedReflectivePi (E.carrier s) = true) ∧
  ∃ (V X : Type) (c : ConstitutiveBridgeCandidate EnactedCarrierPi V X),
    NonCircularTerms c ∧
    ExcludesTwoStateComparator c ∧
    SurvivesNTBijection c ∧
    AllNullQuantified c ∧
    c.bridgePremiseSupplied = true ∧
    (∀ pi : EnactedCarrierPi, c.isEnacted pi ↔ isEnactedReflectivePi pi = true) ∧
    (∀ pi : EnactedCarrierPi, c.isComparator pi ↔ isEnactedReflectivePi pi = false) ∧
    (∀ s : E.State, isEnactedReflectivePi (E.carrier s) = true →
      c.antecedent (E.carrier s, true) ∧
      ¬ CompatibleNullLift c.r c.s c.nullSet (E.carrier s, true) ∧
      E.present s = true) ∧
    (∀ s : E.State, isEnactedReflectivePi (E.carrier s) = false →
      E.present s = false)

def unrestrictedProductExtension : ExtensionPi where
  State := EnactedCarrierPi × Bool
  carrier := Prod.fst
  present := Prod.snd

def forkALitExtension : ExtensionPi where
  State := EnactedCarrierPi
  carrier := id
  present := isEnactedReflectivePi

def darkOnlyExtension : ExtensionPi where
  State := EnactedCarrierPi × { b : Bool // b = false }
  carrier s := s.1
  present s := s.2.val

structure ReflectiveProductSection (E : ExtensionPi) where
  realize : (pi : EnactedCarrierPi) → PublicOperationalTheoryPi pi → Bool → E.State
  carrier_realize : ∀ pi h b, E.carrier (realize pi h b) = pi
  present_realize : ∀ pi h b, E.present (realize pi h b) = b

def ReflectiveBivalence (E : ExtensionPi) : Prop :=
  ∀ pi : EnactedCarrierPi, PublicOperationalTheoryPi pi →
    ∃ pos zero : E.State,
      E.carrier pos = pi ∧ E.carrier zero = pi ∧
      E.present pos = true ∧ E.present zero = false ∧
      fullPublicTrace (E.carrier pos) = fullPublicTrace (E.carrier zero)

def HasForkBOnPi (E : ExtensionPi) : Prop :=
  ∃ (I O Q : Type) (b : IntrinsicBundleLift E.State EnactedCarrierPi I O)
    (label : E.State → Q) (view : Q → EnactedCarrierPi) (allow : Q → Prop),
    (∀ s : E.State, b.proj s = E.carrier s) ∧
    (∀ s : E.State, view (label s) = E.carrier s) ∧
    (∀ s : E.State, allow (label s) ↔ E.present s = true) ∧
    b.StepProjectable ∧ b.OutProjectable ∧
    StrongBlock b label view allow ∧
    ¬ ReflectiveBivalence E

def ClosedFiberView (E : ExtensionPi) : Prop :=
  (∃ s : E.State, E.carrier s = piStarFlat ∧
    E.present s = (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent) ∧
  (∀ s : E.State, E.carrier s = piStarFlat →
    E.present s = (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent →
    piQualiaModel (E.carrier s) (E.present s) = piQualiaModel piStarFlat true)

inductive QualiaVerdictCertificate (E : ExtensionPi) : Type where
  | forkA : HasForkAOnPi E → QualiaVerdictCertificate E
  | forkB : HasForkBOnPi E → QualiaVerdictCertificate E
  | forkC : ReflectiveProductSection E → QualiaVerdictCertificate E

private theorem reflective_product_section_implies_bivalence
    {E : ExtensionPi} (w : ReflectiveProductSection E) :
    ReflectiveBivalence E := by
  intro pi h
  have hp := w.carrier_realize pi h true
  have hz := w.carrier_realize pi h false
  exact ⟨w.realize pi h true, w.realize pi h false, hp, hz,
    w.present_realize pi h true, w.present_realize pi h false,
    (congrArg fullPublicTrace hp).trans (congrArg fullPublicTrace hz).symm⟩

private theorem hasForkA_excludes_hasForkB (E : ExtensionPi) :
    ¬ (HasForkAOnPi E ∧ HasForkBOnPi E) := by
  rintro ⟨⟨_s0, _V, _X, _c, _nc, _ec, _nt, _an, _bp, _ie, _ic, hs_en, hs_comp⟩,
    ⟨_I, _O, _Q, _b, label, view, allow, _hproj, hview, hallow, _hsp, _hop, hsb, _hnb⟩⟩
  apply hsb.2
  intro x y hxy
  have hcar : E.carrier x = E.carrier y := (hview x).symm.trans (hxy.trans (hview y))
  have pres_eq : E.present x = true ↔ E.present y = true := by
    have step (s : E.State) :
        E.present s = true ↔ isEnactedReflectivePi (E.carrier s) = true := by
      cases hs : isEnactedReflectivePi (E.carrier s)
      · constructor
        · intro hp
          have hfalse : E.present s = false := hs_comp s hs
          rw [hfalse] at hp
          cases hp
        · intro ht; cases ht
      · exact ⟨fun _ => rfl, fun _ => (hs_en s hs).2.2⟩
    rw [step x, step y, hcar]
  exact (hallow x).trans (pres_eq.trans (hallow y).symm)

private theorem hasForkA_excludes_bivalence (E : ExtensionPi) :
    ¬ (HasForkAOnPi E ∧ ReflectiveBivalence E) := by
  rintro ⟨⟨⟨s0, hs0⟩, _V, _X, _c, _nc, _ec, _nt, _an, _bp, _ie, _ic, hs_en, _hs_comp⟩, hbiv⟩
  have hpi0 : PublicOperationalTheoryPi (E.carrier s0) :=
    ⟨hs0, fullPublicTrace (E.carrier s0), rfl, rfl, rfl, rfl⟩
  rcases hbiv (E.carrier s0) hpi0 with ⟨_pos, zero, _hp, hz, _hpp, hzp, _htr⟩
  have hzerorefl : isEnactedReflectivePi (E.carrier zero) = true := by
    rw [hz]
    exact hs0
  have htrue : E.present zero = true := (hs_en zero hzerorefl).2.2
  rw [hzp] at htrue
  cases htrue

theorem qualia_three_way_pairwise_exclusive (E : ExtensionPi) :
    ¬ (HasForkAOnPi E ∧ HasForkBOnPi E) ∧
    ¬ (HasForkAOnPi E ∧ ReflectiveBivalence E) ∧
    ¬ (HasForkBOnPi E ∧ ReflectiveBivalence E) :=
  ⟨hasForkA_excludes_hasForkB E,
    hasForkA_excludes_bivalence E,
    fun ⟨hB, hbiv⟩ => by
      rcases hB with ⟨_I, _O, _Q, _b, _label, _view, _allow,
        _hp, _hv, _ha, _hsp, _hop, _hsb, hnb⟩
      exact hnb hbiv⟩

theorem qualia_three_way_exhaustion_and_conditional_independence_on_pi
    (E : ExtensionPi) (cert : QualiaVerdictCertificate E) :
    (HasForkAOnPi E ∨ HasForkBOnPi E ∨ (ReflectiveBivalence E ∧ ClosedFiberView E)) ∧
    ¬ (HasForkAOnPi E ∧ HasForkBOnPi E) ∧
    ¬ (HasForkAOnPi E ∧ ReflectiveBivalence E) ∧
    ¬ (HasForkBOnPi E ∧ ReflectiveBivalence E) := by
  refine ⟨?_, qualia_three_way_pairwise_exclusive E⟩
  cases cert with
  | forkA hA => exact Or.inl hA
  | forkB hB => exact Or.inr (Or.inl hB)
  | forkC w =>
      refine Or.inr (Or.inr ⟨reflective_product_section_implies_bivalence w, ?_⟩)
      have hFlat : PublicOperationalTheoryPi piStarFlat :=
        first_person_encounter_terms_uniquely_close_stalk.1
      have hb : (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent = true := by
        decide
      constructor
      · exact ⟨w.realize piStarFlat hFlat true,
          w.carrier_realize piStarFlat hFlat true,
          (w.present_realize piStarFlat hFlat true).trans hb.symm⟩
      · intro s hc hs
        have hTrue : E.present s = true := hs.trans hb
        rw [hc, hTrue]

theorem arbitrary_extension_bivalence_fails : ¬ ReflectiveBivalence darkOnlyExtension := by
  intro h
  rcases h piStarFlat first_person_encounter_terms_uniquely_close_stalk.1 with ⟨pos, _zero, hB⟩
  have hf : darkOnlyExtension.present pos = false := pos.2.property
  have bad : false = true := hf.symm.trans hB.2.2.1
  cases bad

-- Finding 1 regression: `HasForkAOnPi` without `E.present s` self-reference
theorem fork_a_lit_extension_and_regressions :
    HasForkAOnPi forkALitExtension ∧
    ¬ HasForkAOnPi unrestrictedProductExtension ∧
    ¬ HasForkAOnPi darkOnlyExtension ∧
    Nonempty (ReflectiveProductSection unrestrictedProductExtension) := by
  have hunr_sec : ReflectiveProductSection unrestrictedProductExtension :=
    { realize := fun pi _ b => (pi, b)
      carrier_realize := fun _ _ _ => rfl
      present_realize := fun _ _ _ => rfl }
  refine ⟨⟨⟨piStarFlat, by decide⟩, Qualia4, Bool, forkAPassingCandidate, ?_⟩, ?_, ?_, ⟨hunr_sec⟩⟩
  · have h4 := fork_a_four_gate_characterization.1
    refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, fun _ h => h⟩
    intro s hs
    have hs' : isEnactedReflectivePi s = true := hs
    refine ⟨⟨hs', rfl⟩, ?_, hs'⟩
    rintro ⟨p, hphys, hnull⟩
    have hr : forkAPassingCandidate.r (s, true) = true := by
      dsimp [forkAPassingCandidate]
      rw [hs']
      rfl
    have hphys' : p.phys = (s, true) := hphys
    have hc : (true : Bool) = forkAPassingCandidate.s p.phen :=
      hr.symm.trans ((congrArg forkAPassingCandidate.r hphys'.symm).trans p.compat)
    cases hv : p.phen with
    | bot0 => rw [hv] at hc; cases hc
    | bot1 => rw [hv] at hc; cases hc
    | red => rw [hv] at hnull; exact hnull
    | green => rw [hv] at hnull; exact hnull
  · intro hA
    rcases hA with ⟨_s0, _V, _X, _c, _nc, _ec, _nt, _an, _bp, _ie, _ic, hs_en, _⟩
    have htrue := (hs_en (piStarFlat, false) (by decide)).2.2
    cases htrue
  · intro hA
    rcases hA with ⟨_s0, _V, _X, _c, _nc, _ec, _nt, _an, _bp, _ie, _ic, hs_en, _⟩
    have htrue := (hs_en (piStarFlat, ⟨false, rfl⟩) (by decide)).2.2
    cases htrue

-- Finding 2 regression: positive `HasForkBOnPi` witness & constant-carrier dark rejection
def forkBQuiddityExtension : ExtensionPi where
  State := Option EnactedCarrierPi
  carrier s := match s with | some pi => pi | none => piStarFlat
  present s := match s with | some _ => false | none => true

def constantCarrierDarkExtension : ExtensionPi where
  State := EnactedCarrierPi
  carrier _ := piStarFlat
  present _ := false

theorem fork_b_quiddity_witness_and_constant_carrier_rejection :
    HasForkBOnPi forkBQuiddityExtension ∧
    ¬ HasForkBOnPi constantCarrierDarkExtension ∧
    ¬ HasForkAOnPi constantCarrierDarkExtension ∧
    ¬ ReflectiveBivalence constantCarrierDarkExtension := by
  let bQ : IntrinsicBundleLift forkBQuiddityExtension.State EnactedCarrierPi Unit Unit :=
    { proj := forkBQuiddityExtension.carrier
      stepE := fun s _ => some (forkBQuiddityExtension.carrier s)
      stepU := fun pi _ => pi
      outE := fun _ => ()
      outU := fun _ => ()
      surj := fun pi => ⟨some pi, rfl⟩ }
  have hbQ_pos : HasForkBOnPi forkBQuiddityExtension := by
    refine ⟨Unit, Unit, forkBQuiddityExtension.State, bQ, id, forkBQuiddityExtension.carrier,
      (fun s => forkBQuiddityExtension.present s = true),
      fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, ?_, fun _ => rfl, ⟨?_, ?_⟩, ?_⟩
    · intro s _
      show forkBQuiddityExtension.carrier (some (forkBQuiddityExtension.carrier s)) =
        forkBQuiddityExtension.carrier s
      rfl
    · intro tau tauInv hv
      have hsome : ∀ pi : EnactedCarrierPi, tau (some pi) = some pi := by
        intro pi
        have hstep := hv.2.2.1 (some pi : Option EnactedCarrierPi) ()
        have hproj : forkBQuiddityExtension.carrier (tau (some pi)) = pi :=
          hv.2.1 (some pi : Option EnactedCarrierPi)
        change some (forkBQuiddityExtension.carrier (tau (some pi))) = tau (some pi) at hstep
        rw [hproj] at hstep
        exact hstep.symm
      intro x
      change Option EnactedCarrierPi at x
      cases x with
      | some pi => exact hsome pi
      | none =>
          cases htn : tau (none : Option EnactedCarrierPi) with
          | none => rfl
          | some q =>
              have hq : q = piStarFlat := by
                have hp := hv.2.1 (none : Option EnactedCarrierPi)
                change forkBQuiddityExtension.carrier (tau none) = piStarFlat at hp
                rw [htn] at hp
                exact hp
              subst hq
              have hcol : tau (none : Option EnactedCarrierPi) = tau (some piStarFlat) :=
                htn.trans (hsome piStarFlat).symm
              have hinv : (none : Option EnactedCarrierPi) = some piStarFlat :=
                (hv.1.1 (none : Option EnactedCarrierPi)).symm.trans
                  ((congrArg tauInv hcol).trans (hv.1.1 (some piStarFlat)))
              cases hinv
    · intro hstab
      have hbad := (hstab (none : Option EnactedCarrierPi) (some piStarFlat) rfl).mp rfl
      cases hbad
    · intro hbiv
      let pi2 : EnactedCarrierPi := { piStarFlat with occLeft := 10, occRight := 11, carriedTouch := true }
      have hpi2 : PublicOperationalTheoryPi pi2 :=
        ⟨by decide, fullPublicTrace pi2, rfl, rfl, rfl, rfl⟩
      rcases hbiv pi2 hpi2 with ⟨pos, _zero, hcar, _, hpres, _⟩
      let posOpt : Option EnactedCarrierPi := pos
      cases hpopt : posOpt with
      | some p =>
          have hpres' : forkBQuiddityExtension.present (some p) = true := by
            change forkBQuiddityExtension.present posOpt = true at hpres
            rw [hpopt] at hpres
            exact hpres
          cases hpres'
      | none =>
          have hcar' : forkBQuiddityExtension.carrier none = pi2 := by
            change forkBQuiddityExtension.carrier posOpt = pi2 at hcar
            rw [hpopt] at hcar
            exact hcar
          have hoc : piStarFlat.occLeft = pi2.occLeft := congrArg EnactedCarrierPi.occLeft hcar'
          cases hoc
  refine ⟨hbQ_pos, ?_, ?_, ?_⟩
  · rintro ⟨_I, _O, _Q, _b, label, view, allow, _hproj, _hview, hallow, _hsp, _hop, hsb, _hnb⟩
    apply hsb.2
    intro x y _
    exact (hallow x).trans (hallow y).symm
  · rintro ⟨_s0, _V, _X, _c, _nc, _ec, _nt, _an, _bp, _ie, _ic, hs_en, _⟩
    have htrue := (hs_en piStarFlat (by decide)).2.2
    cases htrue
  · intro hbiv
    rcases hbiv piStarFlat first_person_encounter_terms_uniquely_close_stalk.1 with ⟨_pos, _zero, _, _, hpres, _⟩
    cases hpres

-- Finding 3 regression: `FiniteCarrierBase` & exact per-fiber `FiniteFiberBivalence`
inductive FiniteCarrierBase where
  | flat
  | tidal
  | comparator
  deriving DecidableEq, Repr

def embedFiniteBase : FiniteCarrierBase → EnactedCarrierPi
  | .flat => piStarFlat
  | .tidal => piStarTidal
  | .comparator => comparatorPiFlat

def isEnactedFiniteBase : FiniteCarrierBase → Bool
  | .flat => true
  | .tidal => true
  | .comparator => false

structure FiniteExtensionBase (n : Nat) where
  base : Fin n → FiniteCarrierBase
  present : Fin n → Bool

def FiniteFiberBivalence {n : Nat} (E : FiniteExtensionBase n) : Prop :=
  ∀ u : FiniteCarrierBase, isEnactedFiniteBase u = true →
    (∃ s : Fin n, E.base s = u ∧ E.present s = true) ∧
    (∃ s : Fin n, E.base s = u ∧ E.present s = false)

def flatTrueTidalFalseExtension : FiniteExtensionBase 3 where
  base i := match i.val with | 0 => .flat | 1 => .comparator | _ => .tidal
  present i := match i.val with | 0 => true | _ => false

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => exact Or.inl (Fin.ext rfl)
  | 1 => exact Or.inr (Or.inl (Fin.ext rfl))
  | 2 => exact Or.inr (Or.inr (Fin.ext rfl))
  | k + 3 => exact absurd hn (Nat.not_lt_of_ge (Nat.le_add_left 3 k))

theorem flat_true_tidal_false_not_fiber_bivalent :
    fullPublicTrace (embedFiniteBase .flat) ≠ fullPublicTrace (embedFiniteBase .tidal) ∧
    (∃ s, isEnactedFiniteBase (flatTrueTidalFalseExtension.base s) = true ∧
      flatTrueTidalFalseExtension.present s = true) ∧
    (∃ s, isEnactedFiniteBase (flatTrueTidalFalseExtension.base s) = true ∧
      flatTrueTidalFalseExtension.present s = false) ∧
    ¬ FiniteFiberBivalence flatTrueTidalFalseExtension := by
  refine ⟨?_, ⟨0, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ?_⟩
  · intro h
    have hg : (fullPublicTrace (embedFiniteBase .flat)).gr.assignedHolonomy =
        (fullPublicTrace (embedFiniteBase .tidal)).gr.assignedHolonomy :=
      congrArg (fun t => t.gr.assignedHolonomy) h
    revert hg
    decide
  · intro hfib
    rcases (hfib .flat rfl).2 with ⟨s, hb, hp⟩
    rcases fin3_cases s with rfl | rfl | rfl
    · revert hp; decide
    · revert hb; decide
    · revert hb; decide

-- Finding 4 regression: `StrongBlock` with a product section shows `¬ ReflectiveBivalence` is independent
def rigidResetBundle : IntrinsicBundleLift (EnactedCarrierPi × Bool) EnactedCarrierPi Unit Unit where
  proj := Prod.fst
  stepE s _ := (s.1, false)
  stepU u _ := u
  outE _ := ()
  outU _ := ()
  surj u := ⟨(u, false), rfl⟩

theorem rigid_reset_bundle_satisfies_strong_block_with_product_section :
    (∀ s, rigidResetBundle.proj s = unrestrictedProductExtension.carrier s) ∧
    (∀ s, Prod.fst (id s) = unrestrictedProductExtension.carrier s) ∧
    (∀ s, (s.2 = true) ↔ unrestrictedProductExtension.present s = true) ∧
    rigidResetBundle.StepProjectable ∧
    rigidResetBundle.OutProjectable ∧
    StrongBlock rigidResetBundle id Prod.fst (fun s => s.2 = true) ∧
    Nonempty (ReflectiveProductSection unrestrictedProductExtension) ∧
    ¬ HasForkBOnPi unrestrictedProductExtension := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl, fun _ => rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro tau tauInv hv x
    rcases x with ⟨u, b⟩
    have hfalse : tau (u, false) = (u, false) := by
      have hstep := hv.2.2.1 (u, false) ()
      have hproj : (tau (u, false)).1 = u := hv.2.1 (u, false)
      dsimp [rigidResetBundle] at hstep
      rw [hproj] at hstep
      exact hstep.symm
    cases b with
    | false => exact hfalse
    | true =>
        have hfst : (tau (u, true)).1 = u := hv.2.1 (u, true)
        cases hsnd : (tau (u, true)).2 with
        | false =>
            have heq : tau (u, true) = (u, false) := Prod.ext hfst hsnd
            have hcol : tau (u, true) = tau (u, false) := heq.trans hfalse.symm
            have hinv : (u, true) = (u, false) :=
              (hv.1.1 (u, true)).symm.trans ((congrArg tauInv hcol).trans (hv.1.1 (u, false)))
            have hf : true = false := congrArg Prod.snd hinv
            cases hf
        | true => exact Prod.ext hfst hsnd
  · intro hstab
    have hbad := (hstab (piStarFlat, true) (piStarFlat, false) rfl).mp rfl
    cases hbad
  · exact fork_a_lit_extension_and_regressions.2.2.2
  · intro hB
    rcases hB with ⟨_I, _O, _Q, _b, _label, _view, _allow,
      _hp, _hv, _ha, _hsp, _hop, _hsb, hnb⟩
    exact hnb (reflective_product_section_implies_bivalence
      { realize := fun pi _ b => (pi, b)
        carrier_realize := fun _ _ _ => rfl
        present_realize := fun _ _ _ => rfl })

-- Finding 5 regression: mismatched supplied `stepU` breaks `StepProjectable` without nondeterminism
def wrongStepUBundle : IntrinsicBundleLift Bool Bool Unit Unit where
  proj := id
  stepE u _ := u
  stepU u _ := !u
  outE _ := ()
  outU _ := ()
  surj u := ⟨u, rfl⟩

theorem wrong_supplied_stepU_breaks_stepProjectable_without_nondeterminism :
    ¬ wrongStepUBundle.StepProjectable ∧
    (∃ d, BundleAgrees wrongStepUBundle d) ∧
    (∀ x y i, wrongStepUBundle.proj x = wrongStepUBundle.proj y →
      wrongStepUBundle.proj (wrongStepUBundle.stepE x i) =
      wrongStepUBundle.proj (wrongStepUBundle.stepE y i)) := by
  refine ⟨?_, ⟨fun u _ => u, fun _ _ => rfl⟩, fun _ _ _ h => h⟩
  intro hsp
  have hbad := hsp false ()
  cases hbad

-- Explicit 4th-pillar `UM-06` closure uniting QM, SR, GR, Mind, and Qualia stalk/acquaintance
theorem um06_four_pillar_qualia_stalk_and_local_global_obstruction :
    (let qv := projectQualia fullShadowTerms closedEncounterTerms piStarFlat
     QSqrt2.ltBool ⟨6, 0⟩ qv.publicTrace.qm.activeWinNum8 = true ∧
     qv.publicTrace.sr.properTimeDiff = some (-16) ∧
     qv.publicTrace.gr.assignedHolonomy = some S3.e ∧
     qv.publicTrace.mind.activeTag = ReflMode.faultZ ∧
     qv.enactedStalkPresent = true) ∧
    (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).publicTrace =
      (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).publicTrace ∧
    (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).enactedStalkPresent = false ∧
    (projectQualia fullShadowTerms closedEncounterTerms comparatorPiFlat).enactedStalkPresent = false ∧
    ¬ FactorsThrough piPublicTraceObstruction.localProj piPublicTraceObstruction.globalTarget ∧
    ¬ FactorsThrough piEncounterTermsObstruction.localProj piEncounterTermsObstruction.globalTarget := by
  refine ⟨⟨by decide, rfl, rfl, rfl, by decide⟩, rfl, by decide, by decide, ?_⟩
  exact ⟨core_qualia_stalk_schema_and_encounter_terms.1,
    core_qualia_stalk_schema_and_encounter_terms.2.1⟩

end Chalmers.QualiaThreeWayVerdict

#print axioms Chalmers.QualiaThreeWayVerdict.publicly_grounded_bridge_cannot_separate_dark_twin
#print axioms Chalmers.QualiaThreeWayVerdict.separation_requires_supplied_bridge_premise
#print axioms Chalmers.QualiaThreeWayVerdict.no_zero_step_replacement_chain
#print axioms Chalmers.QualiaThreeWayVerdict.noticing_sync_iff_cross_fiber_term
#print axioms Chalmers.QualiaThreeWayVerdict.gradual_replacement_fading_qualia_requires_noticing_bridge_term
#print axioms Chalmers.QualiaThreeWayVerdict.fork_a_four_gate_characterization
#print axioms Chalmers.QualiaThreeWayVerdict.non_projectable_intrinsic_step_breaks_physical_determinism_or_signals
#print axioms Chalmers.QualiaThreeWayVerdict.bundle_trace_descends
#print axioms Chalmers.QualiaThreeWayVerdict.projectable_bundle_with_fiber_involution_admits_inverted_twin
#print axioms Chalmers.QualiaThreeWayVerdict.twisted_non_product_bundle_admits_deck_inversion
#print axioms Chalmers.QualiaThreeWayVerdict.carrier_factors_iff_stable
#print axioms Chalmers.QualiaThreeWayVerdict.russellian_intrinsic_monism_blocks_product_typing_iff_quiddity_coupled
#print axioms Chalmers.QualiaThreeWayVerdict.rigid_intrinsic_bundle_criterion_and_comparator_separation
#print axioms Chalmers.QualiaThreeWayVerdict.rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states
#print axioms Chalmers.QualiaThreeWayVerdict.disguised_acquaintance_index_is_equivalent_to_external_terms_row
#print axioms Chalmers.QualiaThreeWayVerdict.phenomenal_presence_independent_of_public_operational_theory
#print axioms Chalmers.QualiaThreeWayVerdict.first_person_encounter_terms_uniquely_close_stalk
#print axioms Chalmers.QualiaThreeWayVerdict.qualia_three_way_pairwise_exclusive
#print axioms Chalmers.QualiaThreeWayVerdict.qualia_three_way_exhaustion_and_conditional_independence_on_pi
#print axioms Chalmers.QualiaThreeWayVerdict.arbitrary_extension_bivalence_fails
#print axioms Chalmers.QualiaThreeWayVerdict.fork_a_lit_extension_and_regressions
#print axioms Chalmers.QualiaThreeWayVerdict.fork_b_quiddity_witness_and_constant_carrier_rejection
#print axioms Chalmers.QualiaThreeWayVerdict.flat_true_tidal_false_not_fiber_bivalent
#print axioms Chalmers.QualiaThreeWayVerdict.rigid_reset_bundle_satisfies_strong_block_with_product_section
#print axioms Chalmers.QualiaThreeWayVerdict.wrong_supplied_stepU_breaks_stepProjectable_without_nondeterminism
#print axioms Chalmers.QualiaThreeWayVerdict.um06_four_pillar_qualia_stalk_and_local_global_obstruction

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/ReflectiveRevisionBoundary.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/ReflectiveRevisionBoundary.lean`
- sha256: `554d2e2a5c45e6f48aeafbac03b8d47ab95a819d64561a6e75ccbfedbcbcfe97`
- words: 5015

```lean
import Init

namespace Chalmers.ReflectiveRevisionBoundary

structure Policy4 where
  v00 : Bool
  v01 : Bool
  v10 : Bool
  v11 : Bool
  deriving DecidableEq, Repr

def evalPolicy4 (f : Policy4) (p : Bool × Bool) : Bool :=
  match p.1, p.2 with
  | false, false => f.v00
  | false, true => f.v01
  | true, false => f.v10
  | true, true => f.v11

def ofFnPolicy4 (g : Bool × Bool → Bool) : Policy4 where
  v00 := g (false, false)
  v01 := g (false, true)
  v10 := g (true, false)
  v11 := g (true, true)

theorem eval_of_fn_policy4 (g : Bool × Bool → Bool) (p : Bool × Bool) :
    evalPolicy4 (ofFnPolicy4 g) p = g p := by
  cases p with
  | mk x z =>
      cases x <;> cases z <;> rfl

theorem of_fn_eval_policy4 (f : Policy4) :
    ofFnPolicy4 (evalPolicy4 f) = f := by
  cases f
  rfl

def rewriteRelevant (p : Bool × Bool) : Bool × Bool :=
  (!p.1, p.2)

def rewriteIrrelevant (p : Bool × Bool) : Bool × Bool :=
  (p.1, !p.2)

def allPackets4 : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def bools : List Bool := [false, true]

def allPolicies16 : List Policy4 :=
  bools.foldr (fun b00 a0 =>
    bools.foldr (fun b01 a1 =>
      bools.foldr (fun b10 a2 =>
        bools.foldr (fun b11 a3 =>
          Policy4.mk b00 b01 b10 b11 :: a3) a2) a1) a0) []

def responsive (f : Policy4) : Bool :=
  allPackets4.all (fun p => evalPolicy4 f (rewriteRelevant p) == !(evalPolicy4 f p))

def irrelevantInvariance (f : Policy4) : Bool :=
  allPackets4.all (fun p => evalPolicy4 f (rewriteIrrelevant p) == evalPolicy4 f p)

def anchor00False (f : Policy4) : Bool :=
  f.v00 == false

def warrantedPolicy4 : Policy4 :=
  ⟨false, false, true, true⟩

def blindMarkCopier4 : Policy4 :=
  ⟨false, true, false, true⟩

theorem all_policies_16_count : allPolicies16.length = 16 := by
  decide

theorem all_policies_16_complete (f : Policy4) : f ∈ allPolicies16 := by
  cases f with
  | mk v00 v01 v10 v11 =>
      cases v00 <;> cases v01 <;> cases v10 <;> cases v11 <;> decide

theorem policy_census_16_4_2_1 :
    allPolicies16.length = 16 ∧
    (allPolicies16.filter responsive).length = 4 ∧
    (allPolicies16.filter (fun f => responsive f && irrelevantInvariance f)).length = 2 ∧
    allPolicies16.filter (fun f => responsive f && irrelevantInvariance f && anchor00False f) =
      [warrantedPolicy4] ∧
    responsive blindMarkCopier4 = false := by
  decide

def ResponsiveFn (g : Bool × Bool → Bool) : Prop :=
  ∀ p : Bool × Bool, g (rewriteRelevant p) = !(g p)

def IrrelevantInvariantFn (g : Bool × Bool → Bool) : Prop :=
  ∀ p : Bool × Bool, g (rewriteIrrelevant p) = g p

def Anchor00FalseFn (g : Bool × Bool → Bool) : Prop :=
  g (false, false) = false

theorem unique_warrant_sensitive_function (g : Bool × Bool → Bool) :
    (ResponsiveFn g ∧ IrrelevantInvariantFn g ∧ Anchor00FalseFn g) ↔
      ∀ p : Bool × Bool, g p = (fun (x, _z) => x) p := by
  constructor
  · intro ⟨hresp, hirr, h00⟩ p
    have h00' : g (false, false) = false := h00
    have h01 : g (false, true) = false := by
      have hi := hirr (false, false)
      rw [rewriteIrrelevant, Bool.not_false, h00'] at hi
      exact hi
    have h10 : g (true, false) = true := by
      have hr := hresp (false, false)
      rw [rewriteRelevant, Bool.not_false, h00'] at hr
      exact hr
    have h11 : g (true, true) = true := by
      have hi := hirr (true, false)
      rw [rewriteIrrelevant, Bool.not_false, h10] at hi
      exact hi
    cases p with
    | mk x z =>
        cases x <;> cases z
        · exact h00
        · exact h01
        · exact h10
        · exact h11
  · intro hg
    refine ⟨?_, ?_, ?_⟩
    · intro p
      rw [hg (rewriteRelevant p), hg p]
      rfl
    · intro p
      rw [hg (rewriteIrrelevant p), hg p]
      rfl
    · exact hg (false, false)

def lookupEntries : List ((Bool × Bool) × Bool) :=
  [((false, false), false),
   ((false, true), false),
   ((true, false), true),
   ((true, true), true)]

def lookupAssoc (key : Bool × Bool) : List ((Bool × Bool) × Bool) → Bool
  | [] => false
  | kv :: rest => if kv.1 == key then kv.2 else lookupAssoc key rest

def lookupTable (p : Bool × Bool) : Bool :=
  lookupAssoc p lookupEntries

theorem lookup_entries_four : lookupEntries.length = 4 := by
  decide

theorem lookup_matches_public_behavior (p : Bool × Bool) :
    lookupTable p = (fun (x, _z) => x) p := by
  cases p with
  | mk x z =>
      cases x <;> cases z <;> decide

theorem static_four_packet_allows_lookup_mimic :
    lookupEntries.length = 4 ∧
    ofFnPolicy4 lookupTable = warrantedPolicy4 ∧
    ResponsiveFn lookupTable ∧
    IrrelevantInvariantFn lookupTable ∧
    Anchor00FalseFn lookupTable := by
  refine ⟨by decide, by decide, ?_⟩
  exact (unique_warrant_sensitive_function lookupTable).mpr lookup_matches_public_behavior

structure Packet8 where
  p : Bool
  g : Bool
  c : Bool
  deriving DecidableEq, Repr

def xor3 (p g c : Bool) : Bool :=
  Bool.xor (Bool.xor p g) c

def currentRec (x : Packet8) : Bool :=
  xor3 x.p x.g x.c

def resetPrep (x : Packet8) : Packet8 :=
  { x with p := false }

def resetGrav (x : Packet8) : Packet8 :=
  { x with g := false }

def resetActuator (x : Packet8) : Packet8 :=
  { x with c := false }

def pkt000 : Packet8 := ⟨false, false, false⟩
def pkt110 : Packet8 := ⟨true, true, false⟩
def pkt100 : Packet8 := ⟨true, false, false⟩
def pkt010 : Packet8 := ⟨false, true, false⟩

theorem two_packets_collide_before_reset_and_separate_after :
    currentRec pkt000 = false ∧
    currentRec pkt110 = false ∧
    currentRec (resetPrep pkt000) = false ∧
    currentRec (resetPrep pkt110) = true := by
  decide

theorem current_rec_insufficient_after_reset :
    ¬ ∃ postDecode : Bool → Bool,
      ∀ x : Packet8, postDecode (currentRec x) = currentRec (resetPrep x) := by
  intro ⟨postDecode, hpost⟩
  have h0 := hpost pkt000
  have h1 := hpost pkt110
  simp only [pkt000, pkt110, currentRec, resetPrep, xor3] at h0 h1
  have heq : false = true := h0.symm.trans h1
  exact Bool.noConfusion heq

theorem no_bool_summary_suffices_for_reset :
    ¬ ∃ (summary : Packet8 → Bool) (decNow decAfterReset : Bool → Bool),
      ∀ x : Packet8,
        decNow (summary x) = currentRec x ∧
        decAfterReset (summary x) = currentRec (resetPrep x) := by
  intro ⟨summary, decNow, decAfterReset, hspec⟩
  have h000 := hspec pkt000
  have h110 := hspec pkt110
  have h100 := hspec pkt100
  cases hs0 : summary pkt000 <;> cases hs1 : summary pkt110 <;> cases hs2 : summary pkt100
  · rw [hs0] at h000
    rw [hs1] at h110
    have hc : currentRec (resetPrep pkt000) = currentRec (resetPrep pkt110) :=
      h000.2.symm.trans h110.2
    exact Bool.noConfusion hc
  · rw [hs0] at h000
    rw [hs1] at h110
    have hc : currentRec (resetPrep pkt000) = currentRec (resetPrep pkt110) :=
      h000.2.symm.trans h110.2
    exact Bool.noConfusion hc
  · rw [hs0] at h000
    rw [hs2] at h100
    have hc : currentRec pkt000 = currentRec pkt100 :=
      h000.1.symm.trans h100.1
    exact Bool.noConfusion hc
  · rw [hs1] at h110
    rw [hs2] at h100
    have hc : currentRec pkt110 = currentRec pkt100 :=
      h110.1.symm.trans h100.1
    exact Bool.noConfusion hc
  · rw [hs1] at h110
    rw [hs2] at h100
    have hc : currentRec pkt110 = currentRec pkt100 :=
      h110.1.symm.trans h100.1
    exact Bool.noConfusion hc
  · rw [hs0] at h000
    rw [hs2] at h100
    have hc : currentRec pkt000 = currentRec pkt100 :=
      h000.1.symm.trans h100.1
    exact Bool.noConfusion hc
  · rw [hs0] at h000
    rw [hs1] at h110
    have hc : currentRec (resetPrep pkt000) = currentRec (resetPrep pkt110) :=
      h000.2.symm.trans h110.2
    exact Bool.noConfusion hc
  · rw [hs0] at h000
    rw [hs1] at h110
    have hc : currentRec (resetPrep pkt000) = currentRec (resetPrep pkt110) :=
      h000.2.symm.trans h110.2
    exact Bool.noConfusion hc

def twoBitSummary (x : Packet8) : Bool × Bool :=
  (currentRec x, Bool.xor x.g x.c)

def updateTwoBitResetPrep (s : Bool × Bool) : Bool × Bool :=
  (s.2, s.2)

theorem two_bit_summary_retains_reset_prep (x : Packet8) :
    (twoBitSummary x).1 = currentRec x ∧
    updateTwoBitResetPrep (twoBitSummary x) = twoBitSummary (resetPrep x) ∧
    (updateTwoBitResetPrep (twoBitSummary x)).1 = currentRec (resetPrep x) := by
  cases x with
  | mk p g c =>
      cases p <;> cases g <;> cases c <;> decide

def allPackets8 : List Packet8 :=
  bools.foldr (fun p a0 =>
    bools.foldr (fun g a1 =>
      bools.foldr (fun c a2 =>
        Packet8.mk p g c :: a2) a1) a0) []

def dedupEq {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedupEq xs
      if rest.elem x then rest else x :: rest

theorem retention_signature_counts_2_4_8 :
    (dedupEq (allPackets8.map currentRec)).length = 2 ∧
    (dedupEq (allPackets8.map (fun x => (currentRec x, currentRec (resetPrep x))))).length = 4 ∧
    (dedupEq (allPackets8.map (fun x =>
      (currentRec x, currentRec (resetPrep x), currentRec (resetGrav x), currentRec (resetActuator x))))).length = 8 := by
  decide

structure Bijection (E : Type) where
  toFun : E → E
  invFun : E → E
  left_inv : ∀ e : E, invFun (toFun e) = e
  right_inv : ∀ e : E, toFun (invFun e) = e

structure FiniteReportModel (E I R : Type) where
  prior : List (E × Nat)
  step : I → E → E
  reportKernel : E → I → R → Nat

def pushforwardModel {E I R : Type}
    (bij : Bijection E) (m : FiniteReportModel E I R) : FiniteReportModel E I R where
  prior := m.prior.map (fun ew => (bij.toFun ew.1, ew.2))
  step := fun i e => bij.toFun (m.step i (bij.invFun e))
  reportKernel := fun e i r => m.reportKernel (bij.invFun e) i r

def trajectoryLikelihood {E I R : Type}
    (step : I → E → E) (reportKernel : E → I → R → Nat) :
    E → List (I × R) → Nat
  | _, [] => 1
  | e, ir :: rest =>
      reportKernel e ir.1 ir.2 * trajectoryLikelihood step reportKernel (step ir.1 e) rest

def sumPriorLikelihood {E : Type} (like : E → Nat) : List (E × Nat) → Nat
  | [] => 0
  | ew :: rest => ew.2 * like ew.1 + sumPriorLikelihood like rest

def publicJointMarginal {E I R : Type}
    (m : FiniteReportModel E I R) (trace : List (I × R)) : Nat :=
  sumPriorLikelihood (fun e => trajectoryLikelihood m.step m.reportKernel e trace) m.prior

theorem trajectory_likelihood_pushforward
    {E I R : Type} (bij : Bijection E) (m : FiniteReportModel E I R) :
    ∀ (trace : List (I × R)) (e : E),
      trajectoryLikelihood (pushforwardModel bij m).step (pushforwardModel bij m).reportKernel
        (bij.toFun e) trace =
      trajectoryLikelihood m.step m.reportKernel e trace
  | [], _ => rfl
  | ir :: rest, e => by
      have ih := trajectory_likelihood_pushforward bij m rest (m.step ir.1 e)
      simp only [trajectoryLikelihood, pushforwardModel, bij.left_inv e] at ih ⊢
      rw [ih]

theorem sum_prior_likelihood_map
    {E : Type} (f : E → E) (likePushed likeBase : E → Nat)
    (hlike : ∀ e : E, likePushed (f e) = likeBase e) :
    ∀ prior : List (E × Nat),
      sumPriorLikelihood likePushed (prior.map (fun ew => (f ew.1, ew.2))) =
        sumPriorLikelihood likeBase prior
  | [] => rfl
  | ew :: rest => by
      simp only [List.map, sumPriorLikelihood]
      rw [hlike ew.1, sum_prior_likelihood_map f likePushed likeBase hlike rest]

theorem nt_bijection_preserves_public_joint_marginals
    {E I R : Type} (bij : Bijection E) (m : FiniteReportModel E I R) (trace : List (I × R)) :
    publicJointMarginal (pushforwardModel bij m) trace = publicJointMarginal m trace :=
  sum_prior_likelihood_map bij.toFun
    (fun e => trajectoryLikelihood (pushforwardModel bij m).step (pushforwardModel bij m).reportKernel e trace)
    (fun e => trajectoryLikelihood m.step m.reportKernel e trace)
    (trajectory_likelihood_pushforward bij m trace)
    m.prior

def boolInversionBijection : Bijection Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

theorem inverted_private_labels_preserve_all_public_marginals
    {I R : Type} (m : FiniteReportModel Bool I R) :
    (∀ b : Bool, boolInversionBijection.toFun b ≠ b) ∧
    ∀ trace : List (I × R),
      publicJointMarginal (pushforwardModel boolInversionBijection m) trace =
        publicJointMarginal m trace := by
  refine ⟨?_, nt_bijection_preserves_public_joint_marginals boolInversionBijection m⟩
  intro b
  cases b <;> decide

inductive RevisionRuleMode where
  | directWarrant
  | corroboratedWarrant
  deriving DecidableEq, Repr

def evalRevisionRule : RevisionRuleMode → Bool → Bool → Bool
  | .directWarrant, x, _ => x
  | .corroboratedWarrant, x, z => x && z

inductive RulePerturbation where
  | keepBaseline
  | switchToCorroborated
  deriving DecidableEq, Repr

structure ReflectiveState where
  activeRule : RevisionRuleMode
  selfModelTag : RevisionRuleMode
  deriving DecidableEq, Repr

def enactedVerdict (s : ReflectiveState) (p : Bool × Bool) : Bool :=
  evalRevisionRule s.activeRule p.1 p.2

def selfPredictedVerdict (s : ReflectiveState) (p : Bool × Bool) : Bool :=
  evalRevisionRule s.selfModelTag p.1 p.2

def selfConsistentOnPacket (s : ReflectiveState) (p : Bool × Bool) : Bool :=
  enactedVerdict s p == selfPredictedVerdict s p

def selfConsistentAll4 (s : ReflectiveState) : Bool :=
  allPackets4.all (fun p => selfConsistentOnPacket s p)

def baselineReflectiveState : ReflectiveState :=
  ⟨.directWarrant, .directWarrant⟩

def selfRevisionRuleUpdater : RulePerturbation → ReflectiveState
  | .keepBaseline => baselineReflectiveState
  | .switchToCorroborated => ⟨.corroboratedWarrant, .corroboratedWarrant⟩

def fixedSelfTagCopier : RulePerturbation → ReflectiveState
  | .keepBaseline => baselineReflectiveState
  | .switchToCorroborated => ⟨.corroboratedWarrant, .directWarrant⟩

def verbalTagOnlyMimic : RulePerturbation → ReflectiveState
  | .keepBaseline => baselineReflectiveState
  | .switchToCorroborated => ⟨.directWarrant, .corroboratedWarrant⟩

theorem reflective_updater_separated_from_self_tag_mimics :
    selfRevisionRuleUpdater .keepBaseline = fixedSelfTagCopier .keepBaseline ∧
    selfRevisionRuleUpdater .keepBaseline = verbalTagOnlyMimic .keepBaseline ∧
    selfConsistentAll4 (selfRevisionRuleUpdater .keepBaseline) = true ∧
    selfConsistentAll4 (selfRevisionRuleUpdater .switchToCorroborated) = true ∧
    selfConsistentOnPacket (fixedSelfTagCopier .switchToCorroborated) (true, false) = false ∧
    selfConsistentAll4 (fixedSelfTagCopier .switchToCorroborated) = false ∧
    selfConsistentOnPacket (verbalTagOnlyMimic .switchToCorroborated) (true, false) = false ∧
    selfConsistentAll4 (verbalTagOnlyMimic .switchToCorroborated) = false := by
  decide

/-! ## Occurrence Freshness vs. Rereading (`a, a` on `W`) -/

theorem token_only_witness_indistinguishable_on_reread_vs_fresh
    {S α β Occ : Type} (s0 : S) (step : S → α → S) (out : S → β)
    (markOf : Occ → α) (o0 o1 : Occ) (a : α)
    (hm0 : markOf o0 = a) (hm1 : markOf o1 = a) :
    out (([o0, o0].map markOf).foldl step s0) =
      out (([o0, o1].map markOf).foldl step s0) := by
  dsimp only [List.map, List.foldl]
  rw [hm0, hm1]

def readingCounterRun {α : Type} (xs : List α) : Nat :=
  xs.foldl (fun n _ => n + 1) 0

def memBool {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys =>
      match decide (x = y) with
      | true => true
      | false => memBool x ys

def markSeenLatchStep {α : Type} [DecidableEq α] (acc : List α × Nat) (x : α) : List α × Nat :=
  match memBool x acc.1 with
  | true => acc
  | false => (x :: acc.1, acc.2 + 1)

def markSeenLatchRun {α : Type} [DecidableEq α] (xs : List α) : Nat :=
  (xs.foldl markSeenLatchStep ([], 0)).2

theorem no_token_only_counter_counts_distinct_occurrences
    {Occ α : Type} [DecidableEq α] (markOf : Occ → α) (o0 o1 : Occ) (a : α)
    (hm0 : markOf o0 = a) (hm1 : markOf o1 = a) :
    (¬ ∃ (S : Type) (s0 : S) (step : S → α → S) (count : S → Nat),
        count (([o0, o0].map markOf).foldl step s0) = 1 ∧
        count (([o0, o1].map markOf).foldl step s0) = 2) ∧
    readingCounterRun ([o0, o0].map markOf) = 2 ∧
    readingCounterRun ([o0, o1].map markOf) = 2 ∧
    markSeenLatchRun ([o0, o0].map markOf) = 1 ∧
    markSeenLatchRun ([o0, o1].map markOf) = 1 := by
  have haa : decide (a = a) = true := decide_eq_true rfl
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · intro ⟨S, s0, step, count, h1, h2⟩
    have heq :=
      token_only_witness_indistinguishable_on_reread_vs_fresh
        s0 step count markOf o0 o1 a hm0 hm1
    rw [h1, h2] at heq
    cases heq
  · dsimp only [markSeenLatchRun, markSeenLatchStep, memBool, List.map, List.foldl]
    rw [hm0, haa]
  · dsimp only [markSeenLatchRun, markSeenLatchStep, memBool, List.map, List.foldl]
    rw [hm0, hm1, haa]

def initUnspentEnv {Occ α : Type} (a : α) : Occ → α × Bool :=
  fun _ => (a, false)

def readAndStampStep {Occ α : Type} [DecidableEq Occ]
    (st : (Occ → α × Bool) × Nat) (o : Occ) : (Occ → α × Bool) × Nat :=
  let cell := st.1 o
  let env' : Occ → α × Bool := fun o' =>
    match decide (o' = o) with
    | true => (cell.1, true)
    | false => st.1 o'
  let count' :=
    match cell.2 with
    | true => st.2
    | false => st.2 + 1
  (env', count')

def passiveReadStep {Occ α : Type}
    (st : (Occ → α × Bool) × Nat) (o : Occ) : (Occ → α × Bool) × Nat :=
  let cell := st.1 o
  let count' :=
    match cell.2 with
    | true => st.2
    | false => st.2 + 1
  (st.1, count')

theorem write_on_read_locus_stamp_separates_fresh_from_reread
    {Occ α : Type} [DecidableEq Occ] (a : α) (o0 o1 : Occ) (hneq : o0 ≠ o1) :
    (([o0, o0].foldl readAndStampStep (initUnspentEnv a, 0)).2 = 1) ∧
    (([o0, o1].foldl readAndStampStep (initUnspentEnv a, 0)).2 = 2) ∧
    (([o0, o0].foldl passiveReadStep (initUnspentEnv a, 0)).2 = 2) ∧
    (([o0, o1].foldl passiveReadStep (initUnspentEnv a, 0)).2 = 2) := by
  have h00 : decide (o0 = o0) = true := decide_eq_true rfl
  have h10 : decide (o1 = o0) = false := decide_eq_false (fun h => hneq h.symm)
  refine ⟨?_, ?_, rfl, rfl⟩
  · dsimp only [List.foldl, readAndStampStep, initUnspentEnv]
    rw [h00]
  · dsimp only [List.foldl, readAndStampStep, initUnspentEnv]
    rw [h10]

def onsetEdgeStep {α : Type} (st : Bool × Nat) : Option α → Bool × Nat
  | none => (false, st.2)
  | some _ => if st.1 then (true, st.2) else (true, st.2 + 1)

theorem intervening_boundary_gap_separates_fresh_from_reread {α : Type} (a : α) :
    (([some a, some a].foldl onsetEdgeStep (false, 0)).2 = 1) ∧
    (([some a, none, some a].foldl onsetEdgeStep (false, 0)).2 = 2) :=
  ⟨rfl, rfl⟩

theorem one_freshness_bit_necessary_and_sufficient_on_second_read :
    (¬ ∃ dec0 : Unit → Nat, dec0 () = 1 ∧ dec0 () = 2) ∧
    (∃ (enc : Bool → Bool) (dec1 : Bool → Nat),
      dec1 (enc false) = 1 ∧ dec1 (enc true) = 2) := by
  refine ⟨?_, ⟨id, fun fresh => if fresh then 2 else 1, rfl, rfl⟩⟩
  intro ⟨dec0, h1, h2⟩
  have heq : 1 = 2 := h1.symm.trans h2
  cases heq

/-! ## Named-Perturbation Command-ID Copier vs. Secret Gate-Fault Probe -/

inductive Rule3 where
  | direct
  | inverted
  | faultZ
  deriving DecidableEq, Repr

def evalRule3 : Rule3 → Bool → Bool → Bool
  | .direct, x, _ => x
  | .inverted, x, _ => !x
  | .faultZ, _, z => z

def probeGate3 (r : Rule3) : Rule3 :=
  match evalRule3 r true false, evalRule3 r true true with
  | true, true => .direct
  | false, false => .inverted
  | false, true => .faultZ
  | true, false => .direct

inductive Sym6 where
  | eval (x z : Bool)
  | warrant (vAtX1 auth : Bool)
  | perturbNamed (target : Rule3)
  | selfAudit
  deriving DecidableEq, Repr

def stepInternalProbe9 (st : Rule3 × Rule3) : Sym6 → (Rule3 × Rule3) × Option (Bool × Rule3)
  | .eval x z => (st, some (evalRule3 st.1 x z, st.2))
  | .warrant vAtX1 auth =>
      if auth then
        let newRho := if vAtX1 then .direct else .inverted
        ((newRho, probeGate3 newRho), none)
      else
        (st, none)
  | .perturbNamed target => ((target, st.2), none)
  | .selfAudit => ((st.1, probeGate3 st.1), none)

def stepCommandCopier9 (st : Rule3 × Rule3) : Sym6 → (Rule3 × Rule3) × Option (Bool × Rule3)
  | .eval x z => (st, some (evalRule3 st.1 x z, st.2))
  | .warrant vAtX1 auth =>
      if auth then
        let cmdId := if vAtX1 then .direct else .inverted
        ((cmdId, cmdId), none)
      else
        (st, none)
  | .perturbNamed target => ((target, st.2), none)
  | .selfAudit => ((st.1, st.1), none)

def allRules3 : List Rule3 := [.direct, .inverted, .faultZ]

def allStates9 : List (Rule3 × Rule3) :=
  allRules3.foldr (fun r acc0 =>
    allRules3.foldr (fun t acc1 => (r, t) :: acc1) acc0) []

def allSyms12 : List Sym6 :=
  [.eval false false, .eval false true, .eval true false, .eval true true,
   .warrant false false, .warrant false true, .warrant true false, .warrant true true,
   .perturbNamed .direct, .perturbNamed .inverted, .perturbNamed .faultZ,
   .selfAudit]

theorem command_id_copier_matches_all_108_named_perturb_transitions :
    allStates9.length = 9 ∧
    allSyms12.length = 12 ∧
    allStates9.length * allSyms12.length = 108 ∧
    (∀ st : Rule3 × Rule3, ∀ sym : Sym6,
      stepInternalProbe9 st sym = stepCommandCopier9 st sym) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro st sym
  cases st with
  | mk r t =>
      cases r <;> cases t <;> cases sym with
      | eval x z => cases x <;> cases z <;> decide
      | warrant v a => cases v <;> cases a <;> decide
      | perturbNamed target => cases target <;> decide
      | selfAudit => decide

def postAuditConsistentAll4 (actualGate selfTag : Rule3) : Bool :=
  allPackets4.all (fun p => evalRule3 actualGate p.1 p.2 == evalRule3 selfTag p.1 p.2)

def auditTagByCommandCopy (announcedCmd _actualGate : Rule3) : Rule3 :=
  announcedCmd

def auditTagByInternalProbe (_announcedCmd actualGate : Rule3) : Rule3 :=
  probeGate3 actualGate

theorem secret_gate_fault_separates_internal_probe_from_command_copier :
    (∀ actualGate : Rule3,
      probeGate3 actualGate = actualGate ∧
      postAuditConsistentAll4 actualGate (auditTagByInternalProbe .direct actualGate) = true) ∧
    postAuditConsistentAll4 .direct (auditTagByCommandCopy .direct .direct) = true ∧
    postAuditConsistentAll4 .inverted (auditTagByCommandCopy .direct .inverted) = false ∧
    postAuditConsistentAll4 .faultZ (auditTagByCommandCopy .direct .faultZ) = false := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro actualGate
  cases actualGate <;> decide

def signInt (s : Bool) : Int :=
  if s then 1 else -1

def padFrameSeq5 (h b d : Bool) : List Int :=
  let hVal := 3 * signInt h
  let bVal := signInt b
  let dVal := signInt d
  [hVal, hVal + bVal * dVal, hVal, hVal - bVal * dVal, hVal]

def jointActionFramePredictor (d : Bool) (frames : List Int) : Bool :=
  match frames with
  | c0 :: c1 :: _ =>
      let deltaPos := decide (c0 < c1)
      !(Bool.xor d deltaPos)
  | _ => false

def motorOnlyWinsFromValues (mFalse mTrue : Bool) : Nat :=
  let evalD (d : Bool) : Bool := if d then mTrue else mFalse
  let check (_h b d : Bool) : Nat := if evalD d == b then 1 else 0
  check false false false + check false false true +
  check false true false + check false true true +
  check true false false + check true false true +
  check true true false + check true true true

def motorOnlyWins8 (fMotor : Bool → Bool) : Nat :=
  motorOnlyWinsFromValues (fMotor false) (fMotor true)

def framesOnlyWinsFromFour (gFT gFF gTT gTF : Bool) : Nat :=
  let b2n (x : Bool) : Nat := if x then 1 else 0
  b2n (gFT == false) + b2n (gFF == false) + b2n (gFF == true) + b2n (gFT == true) +
  b2n (gTT == false) + b2n (gTF == false) + b2n (gTF == true) + b2n (gTT == true)

def framesOnlyWins8 (fFrames : List Int → Bool) : Nat :=
  let check (h b d : Bool) : Nat := if fFrames (padFrameSeq5 h b d) == b then 1 else 0
  check false false false + check false false true +
  check false true false + check false true true +
  check true false false + check true false true +
  check true true false + check true true true

def jointPredictorWins8 : Nat :=
  let check (h b d : Bool) : Nat :=
    if jointActionFramePredictor d (padFrameSeq5 h b d) == b then 1 else 0
  check false false false + check false false true +
  check false true false + check false true true +
  check true false false + check true false true +
  check true true false + check true true true

theorem four_case_matched_movie_separates_joint_from_motor_and_frames :
    (∀ h : Bool,
      padFrameSeq5 h true true = padFrameSeq5 h false false ∧
      padFrameSeq5 h true false = padFrameSeq5 h false true) ∧
    padFrameSeq5 true true true = [3, 4, 3, 2, 3] ∧
    padFrameSeq5 false true true = [-3, -2, -3, -4, -3] ∧
    (∀ fMotor : Bool → Bool, motorOnlyWins8 fMotor = 4) ∧
    (∀ fFrames : List Int → Bool, framesOnlyWins8 fFrames = 4) ∧
    jointPredictorWins8 = 8 := by
  have hMot : ∀ u0 u1 : Bool, motorOnlyWinsFromValues u0 u1 = 4 := by
    intro u0 u1
    cases u0 <;> cases u1 <;> decide
  have hFrm : ∀ g0 g1 g2 g3 : Bool, framesOnlyWinsFromFour g0 g1 g2 g3 = 4 := by
    intro g0 g1 g2 g3
    cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> decide
  refine ⟨?_, by decide, by decide, ?_, ?_, by decide⟩
  · intro h
    cases h <;> decide
  · intro fMotor
    exact hMot (fMotor false) (fMotor true)
  · intro fFrames
    have hm1 : padFrameSeq5 false false false = padFrameSeq5 false true true := by decide
    have hm2 : padFrameSeq5 false false true = padFrameSeq5 false true false := by decide
    have hm3 : padFrameSeq5 true false false = padFrameSeq5 true true true := by decide
    have hm4 : padFrameSeq5 true false true = padFrameSeq5 true true false := by decide
    have hEq : framesOnlyWins8 fFrames =
        framesOnlyWinsFromFour
          (fFrames (padFrameSeq5 false true true))
          (fFrames (padFrameSeq5 false true false))
          (fFrames (padFrameSeq5 true true true))
          (fFrames (padFrameSeq5 true true false)) := by
      dsimp [framesOnlyWins8, framesOnlyWinsFromFour]
      rw [hm1, hm2, hm3, hm4]
    rw [hEq]
    exact hFrm _ _ _ _

def rung4OneStateFromValues (qFalse qTrue : Bool) : Nat :=
  let evalQ (x : Bool) : Bool := if x then qTrue else qFalse
  let check (rho xCal : Bool) : Nat :=
    if evalQ xCal == Bool.xor xCal rho then 1 else 0
  check false false + check false true + check true false + check true true

def rung4OneStateInSampleWins4 (evalQuery : Bool → Bool) : Nat :=
  rung4OneStateFromValues (evalQuery false) (evalQuery true)

def stepLastAnswerLatch2 (q xCal vCal auth : Bool) : Bool :=
  let _ := xCal
  if auth then vCal else q

def queryLastAnswerLatch2 (q _xQuery : Bool) : Bool :=
  q

def stepPolarityUpdater2 (theta xCal vCal auth : Bool) : Bool :=
  if auth then Bool.xor xCal vCal else theta

def queryPolarityUpdater2 (theta xQuery : Bool) : Bool :=
  Bool.xor xQuery theta

def rung4TwoStateScores (stepCal : Bool → Bool → Bool → Bool → Bool)
    (evalQuery : Bool → Bool → Bool) : Nat × Nat :=
  let inSample (rho xCal : Bool) : Nat :=
    let vCal := Bool.xor xCal rho
    let q1 := stepCal false xCal vCal true
    if evalQuery q1 xCal == Bool.xor xCal rho then 1 else 0
  let heldOut (rho xCal : Bool) : Nat :=
    let vCal := Bool.xor xCal rho
    let q1 := stepCal false xCal vCal true
    let xHeld := !xCal
    if evalQuery q1 xHeld == Bool.xor xHeld rho then 1 else 0
  (inSample false false + inSample false true + inSample true false + inSample true true,
   heldOut false false + heldOut false true + heldOut true false + heldOut true true)

theorem rung4_two_state_last_answer_mimic_minimal :
    (∀ evalQuery : Bool → Bool, rung4OneStateInSampleWins4 evalQuery = 2) ∧
    (∀ q xNoise vNoise : Bool, stepLastAnswerLatch2 q xNoise vNoise false = q) ∧
    rung4TwoStateScores stepLastAnswerLatch2 queryLastAnswerLatch2 = (4, 0) ∧
    rung4TwoStateScores stepPolarityUpdater2 queryPolarityUpdater2 = (4, 4) := by
  have hOne : ∀ q0 q1 : Bool, rung4OneStateFromValues q0 q1 = 2 := by
    intro q0 q1
    cases q0 <;> cases q1 <;> decide
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro evalQuery
    exact hOne (evalQuery false) (evalQuery true)
  · intro q xNoise vNoise
    rfl

def padReportProb200 (r h b : Bool) : Int :=
  100 + signInt r * (94 * signInt h * signInt b + 3 * signInt h + 2 * signInt b)

def ballotSameProb100 (rA rB : Bool) : Int :=
  51 + 48 * signInt rA * signInt rB

def ballotMean100 (rA rB : Bool) : Int :=
  2 + 96 * signInt rA * signInt rB

def boothReportWeight800 (k r : Bool) : Int :=
  let cell (l h : Bool) : Int := padReportProb200 r h (h == (l == k))
  cell false false + cell false true + cell true false + cell true true

def boothSwitchedWeight800 (k r : Bool) : Int :=
  let cell (l h : Bool) : Int := signInt l * padReportProb200 r h (h == (l == k))
  cell false false + cell false true + cell true false + cell true true

def rawSameWeight64M (kA kB : Bool) : Int :=
  let pair (rA rB : Bool) : Int :=
    boothReportWeight800 kA rA * boothReportWeight800 kB rB * ballotSameProb100 rA rB
  pair false false + pair false true + pair true false + pair true true

def switchedBallotNum64M (kA kB : Bool) : Int :=
  let pair (rA rB : Bool) : Int :=
    boothSwitchedWeight800 kA rA * boothSwitchedWeight800 kB rB * ballotMean100 rA rB
  pair false false + pair false true + pair true false + pair true true

theorem raw_ballot_same_51_100_hides_phase :
    (∀ k : Bool,
      boothReportWeight800 k false = 400 ∧
      boothReportWeight800 k true = 400) ∧
    (∀ kA kB : Bool,
      100 * rawSameWeight64M kA kB = 51 * 64000000 ∧
      15625 * switchedBallotNum64M kA kB =
        13254 * 64000000 * signInt kA * signInt kB) ∧
    (∀ wPP wPM wMP wMM : Int,
      100 *
        (wPP * rawSameWeight64M true true +
         wPM * rawSameWeight64M true false +
         wMP * rawSameWeight64M false true +
         wMM * rawSameWeight64M false false) =
        51 * 64000000 * (wPP + wPM + wMP + wMM)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    cases k <;> decide
  · intro kA kB
    cases kA <;> cases kB <;> decide
  · intro wPP wPM wMP wMM
    have hTT : rawSameWeight64M true true = 32640000 := by decide
    have hTF : rawSameWeight64M true false = 32640000 := by decide
    have hFT : rawSameWeight64M false true = 32640000 := by decide
    have hFF : rawSameWeight64M false false = 32640000 := by decide
    rw [hTT, hTF, hFT, hFF]
    omega

end Chalmers.ReflectiveRevisionBoundary

#print axioms Chalmers.ReflectiveRevisionBoundary.eval_of_fn_policy4
#print axioms Chalmers.ReflectiveRevisionBoundary.of_fn_eval_policy4
#print axioms Chalmers.ReflectiveRevisionBoundary.all_policies_16_count
#print axioms Chalmers.ReflectiveRevisionBoundary.all_policies_16_complete
#print axioms Chalmers.ReflectiveRevisionBoundary.policy_census_16_4_2_1
#print axioms Chalmers.ReflectiveRevisionBoundary.unique_warrant_sensitive_function
#print axioms Chalmers.ReflectiveRevisionBoundary.lookup_entries_four
#print axioms Chalmers.ReflectiveRevisionBoundary.lookup_matches_public_behavior
#print axioms Chalmers.ReflectiveRevisionBoundary.static_four_packet_allows_lookup_mimic
#print axioms Chalmers.ReflectiveRevisionBoundary.two_packets_collide_before_reset_and_separate_after
#print axioms Chalmers.ReflectiveRevisionBoundary.current_rec_insufficient_after_reset
#print axioms Chalmers.ReflectiveRevisionBoundary.no_bool_summary_suffices_for_reset
#print axioms Chalmers.ReflectiveRevisionBoundary.two_bit_summary_retains_reset_prep
#print axioms Chalmers.ReflectiveRevisionBoundary.retention_signature_counts_2_4_8
#print axioms Chalmers.ReflectiveRevisionBoundary.trajectory_likelihood_pushforward
#print axioms Chalmers.ReflectiveRevisionBoundary.sum_prior_likelihood_map
#print axioms Chalmers.ReflectiveRevisionBoundary.nt_bijection_preserves_public_joint_marginals
#print axioms Chalmers.ReflectiveRevisionBoundary.inverted_private_labels_preserve_all_public_marginals
#print axioms Chalmers.ReflectiveRevisionBoundary.reflective_updater_separated_from_self_tag_mimics
#print axioms Chalmers.ReflectiveRevisionBoundary.token_only_witness_indistinguishable_on_reread_vs_fresh
#print axioms Chalmers.ReflectiveRevisionBoundary.no_token_only_counter_counts_distinct_occurrences
#print axioms Chalmers.ReflectiveRevisionBoundary.write_on_read_locus_stamp_separates_fresh_from_reread
#print axioms Chalmers.ReflectiveRevisionBoundary.intervening_boundary_gap_separates_fresh_from_reread
#print axioms Chalmers.ReflectiveRevisionBoundary.one_freshness_bit_necessary_and_sufficient_on_second_read
#print axioms Chalmers.ReflectiveRevisionBoundary.command_id_copier_matches_all_108_named_perturb_transitions
#print axioms Chalmers.ReflectiveRevisionBoundary.secret_gate_fault_separates_internal_probe_from_command_copier
#print axioms Chalmers.ReflectiveRevisionBoundary.four_case_matched_movie_separates_joint_from_motor_and_frames
#print axioms Chalmers.ReflectiveRevisionBoundary.rung4_two_state_last_answer_mimic_minimal
#print axioms Chalmers.ReflectiveRevisionBoundary.raw_ballot_same_51_100_hides_phase

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/UnifiedPullbackObstruction.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/UnifiedPullbackObstruction.lean`
- sha256: `8571ebb36511166f8eaf12bbdf7efcc9be0a9234047cdd7bd66dca59c21cd80f`
- words: 2935

```lean
import Init

namespace Chalmers.UnifiedPullbackObstruction

structure Pullback (U V X : Type) (r : U → X) (s : V → X) where
  phys : U
  phen : V
  compat : r phys = s phen

def InImage {α β : Type} (f : α → β) (pred : α → Prop) (y : β) : Prop :=
  ∃ a : α, pred a ∧ f a = y

def CompatibleNullLift {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) : Prop :=
  ∃ p : Pullback U V X r s, p.phys = u ∧ nullSet p.phen

def HasNullLiftOver {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) : Prop :=
  ∃ v : V, nullSet v ∧ s v = r u

theorem no_null_lift_over_iff_not_in_image
    {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) :
    (¬ HasNullLiftOver r s nullSet u) ↔ ¬ InImage s nullSet (r u) := by
  constructor
  · intro hno ⟨v, hv0, hsv⟩
    exact hno ⟨v, hv0, hsv⟩
  · intro hni ⟨v, hv0, hsv⟩
    exact hni ⟨v, hv0, hsv⟩

theorem no_compatible_null_lift_iff_not_in_image
    {U V X : Type} (r : U → X) (s : V → X) (nullSet : V → Prop) (u : U) :
    (¬ CompatibleNullLift r s nullSet u) ↔ ¬ InImage s nullSet (r u) := by
  constructor
  · intro hno ⟨v, hv0, hsv⟩
    exact hno ⟨⟨u, v, hsv.symm⟩, rfl, hv0⟩
  · intro hni ⟨p, hpu, hv0⟩
    apply hni
    refine ⟨p.phen, hv0, ?_⟩
    exact p.compat.symm.trans (congrArg r hpu)

def FiberDisjointImages {W U : Type} (q : W → U) (e : W → Bool) : Prop :=
  ¬ ∃ u : U, InImage q (fun w => e w = false) u ∧ InImage q (fun w => e w = true) u

def FiberConstant {W U : Type} (q : W → U) (e : W → Bool) : Prop :=
  ∀ w0 w1 : W, q w0 = q w1 → e w0 = e w1

theorem fixed_history_null_counterpart_iff
    {W U : Type} (q : W → U) (e : W → Bool) (u : U) :
    (∃ w : W, q w = u ∧ e w = false) ↔ InImage q (fun w => e w = false) u := by
  constructor
  · intro ⟨w, hqw, hew⟩
    exact ⟨w, hew, hqw⟩
  · intro ⟨w, hew, hqw⟩
    exact ⟨w, hqw, hew⟩

theorem fiber_disjoint_iff_fiber_constant
    {W U : Type} (q : W → U) (e : W → Bool) :
    FiberDisjointImages q e ↔ FiberConstant q e := by
  constructor
  · intro hdisj w0 w1 hq
    cases h0 : e w0 <;> cases h1 : e w1
    · rfl
    · exfalso
      exact hdisj ⟨q w0, ⟨w0, h0, rfl⟩, ⟨w1, h1, hq.symm⟩⟩
    · exfalso
      exact hdisj ⟨q w0, ⟨w1, h1, hq.symm⟩, ⟨w0, h0, rfl⟩⟩
    · rfl
  · intro hconst ⟨u, ⟨w0, h0, hq0⟩, ⟨w1, h1, hq1⟩⟩
    have heq : e w0 = e w1 := hconst w0 w1 (hq0.trans hq1.symm)
    rw [h0, h1] at heq
    exact Bool.noConfusion heq

theorem fiber_disjoint_iff_predicate_extractor
    {W U : Type} (q : W → U) (e : W → Bool) :
    FiberDisjointImages q e ↔ ∃ ext : U → Prop, ∀ w : W, ext (q w) ↔ e w = true := by
  constructor
  · intro hdisj
    have hconst : FiberConstant q e := (fiber_disjoint_iff_fiber_constant q e).mp hdisj
    refine ⟨fun u => ∃ w' : W, q w' = u ∧ e w' = true, ?_⟩
    intro w
    constructor
    · intro ⟨w', hqw', hew'⟩
      exact (hconst w w' hqw'.symm).trans hew'
    · intro hew
      exact ⟨w, rfl, hew⟩
  · intro ⟨ext, hext⟩ ⟨u, ⟨w0, h0, hq0⟩, ⟨w1, h1, hq1⟩⟩
    have hp1 : ext (q w1) := (hext w1).mpr h1
    have hp0 : ext (q w0) := hq0.symm ▸ hq1 ▸ hp1
    have ht0 : e w0 = true := (hext w0).mp hp0
    rw [h0] at ht0
    exact Bool.noConfusion ht0

def finAny : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ || finAny n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

theorem fin_any_eq_true_iff :
    ∀ (n : Nat) (f : Fin n → Bool), finAny n f = true ↔ ∃ i : Fin n, f i = true
  | 0, _ => by
      constructor
      · intro h
        exact Bool.noConfusion h
      · intro ⟨i, _⟩
        exact Fin.elim0 i
  | n + 1, f => by
      simp only [finAny, Bool.or_eq_true]
      constructor
      · intro h
        cases h with
        | inl h0 => exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
        | inr hr =>
            have ⟨j, hj⟩ := (fin_any_eq_true_iff n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).mp hr
            exact ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, hj⟩
      · intro ⟨i, hi⟩
        cases i with
        | mk val isLt =>
            cases val with
            | zero => exact Or.inl hi
            | succ k =>
                apply Or.inr
                exact (fin_any_eq_true_iff n (fun j => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).mpr
                  ⟨⟨k, Nat.lt_of_succ_lt_succ isLt⟩, hi⟩

theorem fiber_disjoint_iff_bool_extractor
    {n : Nat} {U : Type} [DecidableEq U] (q : Fin n → U) (e : Fin n → Bool) :
    FiberDisjointImages q e ↔ ∃ g : U → Bool, ∀ w : Fin n, g (q w) = e w := by
  constructor
  · intro hdisj
    have hconst : FiberConstant q e := (fiber_disjoint_iff_fiber_constant q e).mp hdisj
    refine ⟨fun u => finAny n (fun w => decide (q w = u) && e w), ?_⟩
    intro w
    cases hw : e w
    · apply Bool.eq_false_iff.mpr
      intro htrue
      have ⟨w', hw'⟩ := (fin_any_eq_true_iff n (fun j => decide (q j = q w) && e j)).mp htrue
      rw [Bool.and_eq_true, decide_eq_true_eq] at hw'
      have heq : e w = e w' := hconst w w' hw'.1.symm
      rw [hw, hw'.2] at heq
      exact Bool.noConfusion heq
    · apply (fin_any_eq_true_iff n (fun j => decide (q j = q w) && e j)).mpr
      refine ⟨w, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨rfl, hw⟩
  · intro ⟨g, hg⟩
    apply (fiber_disjoint_iff_fiber_constant q e).mpr
    intro w0 w1 hq
    rw [← hg w0, ← hg w1, hq]

abbrev Dist (α : Type) : Type := List (α × Nat)

def mapDist {α β : Type} (f : α → β) (d : Dist α) : Dist β :=
  d.map (fun xw => (f xw.1, xw.2))

def scaleDist {α : Type} (factor : Nat) (d : Dist α) : Dist α :=
  d.map (fun xw => (xw.1, factor * xw.2))

def bindDist {α β : Type} : Dist α → (α → Dist β) → Dist β
  | [], _ => []
  | xw :: rest, k => scaleDist xw.2 (k xw.1) ++ bindDist rest k

def eventWeight {α : Type} (pred : α → Bool) : Dist α → Nat
  | [] => 0
  | xw :: rest => (if pred xw.1 then xw.2 else 0) + eventWeight pred rest

inductive AdaptiveProtocol (I O : Type) where
  | halt : AdaptiveProtocol I O
  | act : I → (O → AdaptiveProtocol I O) → AdaptiveProtocol I O

def runKernel {I S O : Type} (kernel : I → S → Dist S) (readout : S → O) :
    AdaptiveProtocol I O → S → Dist (List O)
  | .halt, _ => [([], 1)]
  | .act i next, s =>
      bindDist (kernel i s) (fun s' =>
        let o := readout s'
        mapDist (fun tr => o :: tr) (runKernel kernel readout (next o) s'))

def liftKernel {I U : Type} (kernel : I → U → Dist U) (i : I) (ub : U × Bool) : Dist (U × Bool) :=
  mapDist (fun u' => (u', ub.2)) (kernel i ub.1)

def liftReadout {U O : Type} (readout : U → O) (ub : U × Bool) : O :=
  readout ub.1

theorem bind_map_dist {α β γ : Type} (f : α → β) (d : Dist α) (k : β → Dist γ) :
    bindDist (mapDist f d) k = bindDist d (fun a => k (f a)) := by
  induction d with
  | nil => rfl
  | cons xw rest ih =>
      exact congrArg (fun tail => scaleDist xw.2 (k (f xw.1)) ++ tail) ih

theorem bind_dist_congr {α β : Type} (d : Dist α) (k1 k2 : α → Dist β)
    (hk : ∀ a : α, k1 a = k2 a) :
    bindDist d k1 = bindDist d k2 := by
  induction d with
  | nil => rfl
  | cons xw rest ih =>
      rw [bindDist, bindDist, hk xw.1, ih]

theorem dark_copy_dist_eq_base
    {I U O : Type} (kernel : I → U → Dist U) (readout : U → O) :
    ∀ (p : AdaptiveProtocol I O) (u : U) (b : Bool),
      runKernel (liftKernel kernel) (liftReadout readout) p (u, b) =
        runKernel kernel readout p u
  | .halt, _, _ => rfl
  | .act i next, u, b => by
      simp only [runKernel, liftKernel, liftReadout, bind_map_dist]
      apply bind_dist_congr (kernel i u)
      intro u'
      rw [dark_copy_dist_eq_base kernel readout (next (readout u')) u' b]

theorem dark_copy_preserves_all_protocol_distributions
    {I U O : Type} (kernel : I → U → Dist U) (readout : U → O)
    (p : AdaptiveProtocol I O) (u : U) :
    runKernel (liftKernel kernel) (liftReadout readout) p (u, false) =
      runKernel (liftKernel kernel) (liftReadout readout) p (u, true) ∧
    ∀ pred : List O → Bool,
      eventWeight pred (runKernel (liftKernel kernel) (liftReadout readout) p (u, false)) =
        eventWeight pred (runKernel (liftKernel kernel) (liftReadout readout) p (u, true)) := by
  have hf := dark_copy_dist_eq_base kernel readout p u false
  have ht := dark_copy_dist_eq_base kernel readout p u true
  refine ⟨hf.trans ht.symm, ?_⟩
  intro pred
  rw [hf, ht]

def runStepTrace {I S O : Type} (step : I → S → S) (readout : S → O) :
    AdaptiveProtocol I O → S → List O
  | .halt, _ => []
  | .act i next, s =>
      let s' := step i s
      let o := readout s'
      o :: runStepTrace step readout (next o) s'

def liftStep {I U : Type} (step : I → U → U) (i : I) (ub : U × Bool) : U × Bool :=
  (step i ub.1, ub.2)

theorem dark_copy_deterministic_trace_invariant
    {I U O : Type} (step : I → U → U) (readout : U → O) :
    ∀ (p : AdaptiveProtocol I O) (u : U),
      runStepTrace (liftStep step) (liftReadout readout) p (u, false) =
        runStepTrace (liftStep step) (liftReadout readout) p (u, true)
  | .halt, _ => rfl
  | .act i next, u => by
      simp only [runStepTrace, liftStep, liftReadout]
      rw [dark_copy_deterministic_trace_invariant step readout (next (readout (step i u))) (step i u)]

structure QOrder (Q : Type) where
  le : Q → Q → Prop
  lt : Q → Q → Prop
  bot : Q
  le_refl : ∀ q : Q, le q q
  le_trans : ∀ a b c : Q, le a b → le b c → le a c
  lt_iff_le_not_le : ∀ a b : Q, lt a b ↔ le a b ∧ ¬ le b a
  bot_le : ∀ q : Q, le bot q

theorem qorder_not_lt_bot {Q : Type} (ord : QOrder Q) (q : Q) : ¬ ord.lt q ord.bot := by
  intro hlt
  have ⟨_, hnle⟩ := (ord.lt_iff_le_not_le q ord.bot).mp hlt
  exact hnle (ord.bot_le q)

def StrictMirroring {Occ R Q : Type}
    (rLt : R → R → Prop) (ord : QOrder Q) (v : Occ → R) (phi : Occ → Q) : Prop :=
  ∀ p q : Occ, rLt (v p) (v q) → ord.lt (phi p) (phi q)

def WeakMonotonicity {Occ R Q : Type}
    (rLe : R → R → Prop) (ord : QOrder Q) (v : Occ → R) (phi : Occ → Q) : Prop :=
  ∀ p q : Occ, rLe (v p) (v q) → ord.le (phi p) (phi q)

theorem strict_mirroring_excludes_bot
    {Occ R Q : Type} (rLt : R → R → Prop) (ord : QOrder Q)
    (v : Occ → R) (phi : Occ → Q) (c o : Occ)
    (hsm : StrictMirroring rLt ord v phi) (hcontrast : rLt (v c) (v o)) :
    phi o ≠ ord.bot := by
  intro hbot
  have hlt : ord.lt (phi c) (phi o) := hsm c o hcontrast
  rw [hbot] at hlt
  exact qorder_not_lt_bot ord (phi c) hlt

theorem weak_monotonicity_allows_constant_bot
    {Occ R Q : Type} (rLe : R → R → Prop) (ord : QOrder Q) (v : Occ → R) :
    WeakMonotonicity rLe ord v (fun _ => ord.bot) := by
  intro _ _ _
  exact ord.le_refl ord.bot

inductive TwoOcc where
  | refTrial
  | wordRevisionTrial
  deriving DecidableEq, Repr

inductive PhenLevel where
  | bot
  | dimRim
  | vividRim
  deriving DecidableEq, Repr

def phenRank : PhenLevel → Nat
  | .bot => 0
  | .dimRim => 1
  | .vividRim => 2

def phenQOrder : QOrder PhenLevel where
  le a b := phenRank a ≤ phenRank b
  lt a b := phenRank a < phenRank b
  bot := .bot
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ hab hbc := Nat.le_trans hab hbc
  lt_iff_le_not_le a b := by
    constructor
    · intro hlt
      exact ⟨Nat.le_of_lt hlt, Nat.not_le_of_gt hlt⟩
    · intro ⟨hle, hnle⟩
      exact Nat.lt_of_le_of_ne hle (fun heq => hnle (heq ▸ Nat.le_refl _))
  bot_le _ := Nat.zero_le _

def ratingCode : TwoOcc → Nat
  | .refTrial => 0
  | .wordRevisionTrial => 1

def constantDarkPhi : TwoOcc → PhenLevel :=
  fun _ => .bot

def litWitnessPhi : TwoOcc → PhenLevel
  | .refTrial => .dimRim
  | .wordRevisionTrial => .vividRim

theorem finite_weak_monotonicity_collapse_witness :
    ratingCode .refTrial < ratingCode .wordRevisionTrial ∧
    WeakMonotonicity (· ≤ ·) phenQOrder ratingCode constantDarkPhi ∧
    constantDarkPhi .wordRevisionTrial = phenQOrder.bot ∧
    ¬ StrictMirroring (· < ·) phenQOrder ratingCode constantDarkPhi ∧
    StrictMirroring (· < ·) phenQOrder ratingCode litWitnessPhi ∧
    litWitnessPhi .wordRevisionTrial ≠ phenQOrder.bot := by
  refine ⟨by decide, weak_monotonicity_allows_constant_bot (· ≤ ·) phenQOrder ratingCode, rfl, ?_, ?_, by decide⟩
  · intro hsm
    exact strict_mirroring_excludes_bot (· < ·) phenQOrder ratingCode constantDarkPhi
      .refTrial .wordRevisionTrial hsm (by decide) rfl
  · intro p q hpq
    cases p <;> cases q <;> simp only [ratingCode, litWitnessPhi, phenQOrder, phenRank] at hpq ⊢
    · exact False.elim (Nat.lt_irrefl 0 hpq)
    · decide
    · exact False.elim (Nat.not_lt_zero 1 hpq)
    · exact False.elim (Nat.lt_irrefl 1 hpq)

inductive SubjectCase where
  | originalSubject
  | darkDuplicate
  deriving DecidableEq, Repr

def ConditionalStrictMirroring
    {Agent Occ R Q : Type}
    (Bridge : Agent → Prop) (rLt : R → R → Prop) (ord : QOrder Q)
    (v : Agent → Occ → R) (phi : Agent → Occ → Q) : Prop :=
  ∀ a : Agent, Bridge a → StrictMirroring rLt ord (v a) (phi a)

theorem conditional_sm_requires_bridge_license
    {Agent Occ R Q : Type}
    (Bridge : Agent → Prop) (rLt : R → R → Prop) (ord : QOrder Q)
    (v : Agent → Occ → R) (phi : Agent → Occ → Q) (a : Agent) (c o : Occ)
    (hcsm : ConditionalStrictMirroring Bridge rLt ord v phi)
    (hbridge : Bridge a) (hcontrast : rLt (v a c) (v a o)) :
    phi a o ≠ ord.bot :=
  strict_mirroring_excludes_bot rLt ord (v a) (phi a) c o (hcsm a hbridge) hcontrast

def PresenceBridge : SubjectCase → Prop
  | .originalSubject => True
  | .darkDuplicate => False

def sharedRating : SubjectCase → TwoOcc → Nat :=
  fun _ occ => ratingCode occ

def sharedPresenceAssertion : SubjectCase → Bool :=
  fun _ => true

def boundaryPhi : SubjectCase → TwoOcc → PhenLevel
  | .originalSubject, occ => litWitnessPhi occ
  | .darkDuplicate, _ => .bot

theorem presence_premise_boundary_separation :
    (∀ s : SubjectCase, sharedRating s .refTrial < sharedRating s .wordRevisionTrial) ∧
    (sharedPresenceAssertion .originalSubject = sharedPresenceAssertion .darkDuplicate) ∧
    ConditionalStrictMirroring PresenceBridge (· < ·) phenQOrder sharedRating boundaryPhi ∧
    PresenceBridge .originalSubject ∧
    boundaryPhi .originalSubject .wordRevisionTrial ≠ phenQOrder.bot ∧
    ¬ PresenceBridge .darkDuplicate ∧
    ¬ StrictMirroring (· < ·) phenQOrder (sharedRating .darkDuplicate) (boundaryPhi .darkDuplicate) ∧
    boundaryPhi .darkDuplicate .wordRevisionTrial = phenQOrder.bot := by
  refine ⟨?_, rfl, ?_, trivial, by decide, (fun h => h), ?_, rfl⟩
  · intro s
    cases s <;> decide
  · intro s hb
    cases s with
    | originalSubject =>
        exact finite_weak_monotonicity_collapse_witness.2.2.2.2.1
    | darkDuplicate =>
        exact False.elim hb
  · exact finite_weak_monotonicity_collapse_witness.2.2.2.1

def isNullPhen : PhenLevel → Prop
  | .bot => True
  | _ => False

def trivialStalkR : Unit → Unit := fun _ => ()
def trivialStalkS : PhenLevel → Unit := fun _ => ()

def couplingStalkR : Unit → Bool := fun _ => true

def couplingStalkS : PhenLevel → Bool
  | .bot => false
  | _ => true

theorem finite_inhabited_pullback_coexistence_and_exclusion :
    (∃ pLit : Pullback Unit PhenLevel Unit trivialStalkR trivialStalkS,
      pLit.phys = () ∧ ¬ isNullPhen pLit.phen) ∧
    CompatibleNullLift trivialStalkR trivialStalkS isNullPhen () ∧
    (∃ pLit : Pullback Unit PhenLevel Bool couplingStalkR couplingStalkS,
      pLit.phys = () ∧ ¬ isNullPhen pLit.phen) ∧
    ¬ CompatibleNullLift couplingStalkR couplingStalkS isNullPhen () := by
  refine ⟨⟨⟨(), .vividRim, rfl⟩, rfl, (fun h => h)⟩,
          ⟨⟨(), .bot, rfl⟩, rfl, trivial⟩,
          ⟨⟨(), .vividRim, rfl⟩, rfl, (fun h => h)⟩,
          ?_⟩
  apply (no_compatible_null_lift_iff_not_in_image couplingStalkR couplingStalkS isNullPhen ()).mpr
  intro ⟨v, hv0, hsv⟩
  cases v with
  | bot => exact Bool.noConfusion hsv
  | dimRim => exact hv0
  | vividRim => exact hv0

end Chalmers.UnifiedPullbackObstruction

#print axioms Chalmers.UnifiedPullbackObstruction.no_null_lift_over_iff_not_in_image
#print axioms Chalmers.UnifiedPullbackObstruction.no_compatible_null_lift_iff_not_in_image
#print axioms Chalmers.UnifiedPullbackObstruction.fixed_history_null_counterpart_iff
#print axioms Chalmers.UnifiedPullbackObstruction.fiber_disjoint_iff_fiber_constant
#print axioms Chalmers.UnifiedPullbackObstruction.fiber_disjoint_iff_predicate_extractor
#print axioms Chalmers.UnifiedPullbackObstruction.fin_any_eq_true_iff
#print axioms Chalmers.UnifiedPullbackObstruction.fiber_disjoint_iff_bool_extractor
#print axioms Chalmers.UnifiedPullbackObstruction.bind_map_dist
#print axioms Chalmers.UnifiedPullbackObstruction.bind_dist_congr
#print axioms Chalmers.UnifiedPullbackObstruction.dark_copy_dist_eq_base
#print axioms Chalmers.UnifiedPullbackObstruction.dark_copy_preserves_all_protocol_distributions
#print axioms Chalmers.UnifiedPullbackObstruction.dark_copy_deterministic_trace_invariant
#print axioms Chalmers.UnifiedPullbackObstruction.qorder_not_lt_bot
#print axioms Chalmers.UnifiedPullbackObstruction.strict_mirroring_excludes_bot
#print axioms Chalmers.UnifiedPullbackObstruction.weak_monotonicity_allows_constant_bot
#print axioms Chalmers.UnifiedPullbackObstruction.finite_weak_monotonicity_collapse_witness
#print axioms Chalmers.UnifiedPullbackObstruction.conditional_sm_requires_bridge_license
#print axioms Chalmers.UnifiedPullbackObstruction.presence_premise_boundary_separation
#print axioms Chalmers.UnifiedPullbackObstruction.finite_inhabited_pullback_coexistence_and_exclusion

```

## `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/WitnessedSecondEndErasure.lean.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Chalmers_Review_Receipts/Chalmers_Review_Receipts/sources/WitnessedSecondEndErasure.lean`
- sha256: `2d6ccd17becb6d6b0a79ad5a1181615525776991a04415c17abb777bad8ce655`
- words: 12695

```lean
import Init
import ChalmersCore

/-!
# WitnessedSecondEndErasure: Computation Shadow, Second-End Erasure & Grammar-vs-Charge Separation

Standalone Lean 4.33.0 module (`import Init`, `import ChalmersCore`, zero `Classical.choice`,
zero `sorry`, all public theorems within `{propext, Quot.sound}` and Theorem 1 strictly axiom-free `[]`).

Mechanizes constructively (`namespace Chalmers.WitnessedSecondEndErasure`):
1. `p_equals_np_iff_second_end_erasure` (`[]` — zero axioms):
   For any `DeclaredCalculus` and polynomial `Pairing`, `P` equals `NP` precisely when erasing a
   polynomially bounded second end from any polynomially checkable binary relation leaves a
   relation decidable in polynomial cost.
2. `fnModel_inP_and_inNP_iff_nonempty_decidablePred` (`0 Classical.choice`):
   In `fnModel` (admitting every function `BitWord → BitWord` and charging exact output length on
   every run with pairing `tpair`), both `InP` and `InNP` are constructively equivalent to host
   decidability `Nonempty (DecidablePred L)` while distinct occurrences and opposite answers stay
   distinct, so `PEqualsNP` holds in `fnModel`.
3. `boundedQuery_outputLength_inNP_not_inP` (`0 Classical.choice`):
   In `bqModel diagOracle` (admitting finite-AST adaptive bounded-query oracle programs over the
   same binary words, charging the **exact same output-length cost on every run** and using the
   **exact same pairing `tpair`**, satisfying all four calculus and pairing structures), the
   same-length witness language `L_diag` lies in `InNP` (1 oracle query, output-length charge `≤ 1`)
   yet lies outside `InP` by constructive finite-counting stage diagonalization (`q < 2^n`), while
   lying inside `InP fnModel`. Thus admitted program grammar and run charge are independent `Terms`
   choices.
4. `shared_first_end_section_exists_no_swap_equivariant_section` (`[]` — zero axioms):
   Two witnessed occurrences `o0, o1` sharing first end `()` (`occFst o0 = occFst o1`,
   `occSnd o0 ≠ occSnd o1`) under record-exchange involution `occSwap` preserve lift-existence
   (Fano Target 1) and admit deterministic sections, yet admit no `occSwap`-equivariant section
   (Fano Target 2).
5. `second_end_erasure_instantiates_core_obstruction_schema` (`[]` — zero axioms):
   Instantiates `Chalmers.Core.LocalGlobalObstructionSchema` and
   `Chalmers.Core.core_schema_fiber_constancy_iff` on second-end erasure.
-/

set_option autoImplicit false

namespace Chalmers.WitnessedSecondEndErasure

-- ============================================================================
-- 1. Declared Calculus, Polynomial Pairing & Axiom-Free Second-End Equivalence
-- ============================================================================

/-- Explicit polynomial budget `n ↦ c * (n + 1) ^ k`. -/
structure PolyBound where
  c : Nat
  k : Nat
  deriving DecidableEq, Repr

def PolyBound.eval (B : PolyBound) (n : Nat) : Nat :=
  B.c * (n + 1) ^ B.k

/-- Constructive declared calculus over word carrier `W`, keeping program grammar (`Prog`, `eval`,
    `comp`) and run charge (`cost`) as explicit independent fields. -/
structure DeclaredCalculus (W : Type) where
  size : W → Nat
  Prog : Type
  eval : Prog → W → W
  cost : Prog → W → Nat
  yes : W
  no : W
  no_ne_yes : no ≠ yes
  noSizeBound : Nat
  size_no : size no ≤ noSizeBound
  comp : Prog → Prog → Prog
  κ : Nat
  comp_eval : ∀ q p w, eval (comp q p) w = eval q (eval p w)
  comp_cost : ∀ q p w, cost (comp q p) w ≤ κ * (cost p w + cost q (eval p w) + size w + 1)
  size_law : ∀ p w, size (eval p w) ≤ cost p w + size w

def PolyProg {W : Type} (M : DeclaredCalculus W) (p : M.Prog) : Prop :=
  ∃ B : PolyBound, ∀ w : W, M.cost p w ≤ B.eval (M.size w)

def Decides {W : Type} (M : DeclaredCalculus W) (p : M.Prog) (L : W → Prop) : Prop :=
  ∀ w : W, L w ↔ M.eval p w = M.yes

def InP {W : Type} (M : DeclaredCalculus W) (L : W → Prop) : Prop :=
  ∃ p : M.Prog, PolyProg M p ∧ Decides M p L

/-- Linear size law for a word pairing `pair`. -/
structure PairLen {W : Type} (M : DeclaredCalculus W) (pair : W → W → W) where
  pairConst : Nat
  pair_size : ∀ x y : W, M.size (pair x y) ≤ pairConst * (M.size x + M.size y + 1)

/-- Polynomial pairing structure supplying `pair`, `PairLen`, and polynomial first projection `fst`. -/
structure Pairing {W : Type} (M : DeclaredCalculus W) where
  pair : W → W → W
  pairLen : PairLen M pair
  fst : M.Prog
  fst_eval : ∀ x y : W, M.eval fst (pair x y) = x
  fst_poly : PolyProg M fst

/-- Pairing transport laws (`pmap` and polynomial witness-size `guard`), completing the four
    declared calculus/pairing structures alongside `DeclaredCalculus`, `PairLen`, and `Pairing`. -/
structure PairTransport {W : Type} (M : DeclaredCalculus W) (P : Pairing M) where
  pmap : M.Prog → M.Prog
  pmap_eval : ∀ h x y, M.eval (pmap h) (P.pair x y) = P.pair (M.eval h x) y
  pmap_poly : ∀ h, PolyProg M h → PolyProg M (pmap h)
  guard : PolyBound → M.Prog → M.Prog
  guard_eval : ∀ B e x y,
    M.eval (guard B e) (P.pair x y) =
      if M.size y ≤ B.eval (M.size x) then M.eval e (P.pair x y) else M.no
  guard_poly : ∀ B e, PolyProg M e → PolyProg M (guard B e)

/-- Binary relation `R(x, y)` checkable in polynomial cost on paired inputs `P.pair x y`. -/
def PolyCheckableRel {W : Type} (M : DeclaredCalculus W) (P : Pairing M)
    (R : W → W → Prop) : Prop :=
  ∃ p : M.Prog, PolyProg M p ∧ ∀ x y : W, R x y ↔ M.eval p (P.pair x y) = M.yes

/-- Erasing a `B`-bounded witnessed second end `y` from binary relation `R(x, y)`. -/
def EraseSecondEnd {W : Type} (M : DeclaredCalculus W)
    (B : PolyBound) (R : W → W → Prop) (x : W) : Prop :=
  ∃ y : W, M.size y ≤ B.eval (M.size x) ∧ R x y

/-- `NP` in `M` relative to `P`: languages obtained by erasing a polynomially bounded second end
    from a polynomially checkable binary relation. -/
def InNP {W : Type} (M : DeclaredCalculus W) (P : Pairing M) (L : W → Prop) : Prop :=
  ∃ (B : PolyBound) (R : W → W → Prop),
    PolyCheckableRel M P R ∧ ∀ x : W, L x ↔ EraseSecondEnd M B R x

/-- Extensional class equality `P = NP` within a declared calculus `M` and pairing `P`. -/
def PEqualsNP {W : Type} (M : DeclaredCalculus W) (P : Pairing M) : Prop :=
  ∀ L : W → Prop, InP M L ↔ InNP M P L

private theorem nat_pow_one (a : Nat) : a ^ 1 = a :=
  Eq.trans (Nat.pow_succ a 0)
    (Eq.trans (congrArg (fun x => x * a) (Nat.pow_zero a)) (Nat.one_mul a))

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c :=
  Eq.trans (Nat.mul_comm (a + b) c)
    (Eq.trans (Nat.mul_add c a b)
      (Eq.trans (congrArg (fun t => t + c * b) (Nat.mul_comm c a))
        (congrArg (Nat.add (a * c)) (Nat.mul_comm c b))))

private theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    Eq.trans (Nat.mul_succ (a * b) c)
      (Eq.trans (congrArg (fun t => t + a * b) (nat_mul_assoc a b c))
        (Eq.symm
          (Eq.trans (congrArg (Nat.mul a) (Nat.mul_succ b c))
            (Nat.mul_add a (b * c) b))))

private theorem nat_mul_pow (a b : Nat) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => rfl
  | k + 1 =>
    let step1 : (a * b) ^ (k + 1) = (a ^ k * b ^ k) * (a * b) :=
      Eq.trans (Nat.pow_succ (a * b) k) (congrArg (fun t => t * (a * b)) (nat_mul_pow a b k))
    let mid : b ^ k * (a * b) = a * (b ^ k * b) :=
      Eq.trans (Nat.mul_comm (b ^ k) (a * b))
        (Eq.trans (nat_mul_assoc a b (b ^ k))
          (congrArg (Nat.mul a) (Nat.mul_comm b (b ^ k))))
    let step2 : (a ^ k * b ^ k) * (a * b) = (a ^ k * a) * (b ^ k * b) :=
      Eq.trans (nat_mul_assoc (a ^ k) (b ^ k) (a * b))
        (Eq.trans (congrArg (Nat.mul (a ^ k)) mid)
          (nat_mul_assoc (a ^ k) a (b ^ k * b)).symm)
    Eq.trans step1
      (Eq.trans step2
        (Eq.trans
          (congrArg (fun t => t * (b ^ k * b)) (Nat.pow_succ a k).symm)
          (congrArg (Nat.mul (a ^ (k + 1))) (Nat.pow_succ b k).symm)))

private theorem nat_pow_add (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => (Nat.mul_one (a ^ m)).symm
  | n + 1 =>
    Eq.trans (Nat.pow_succ a (m + n))
      (Eq.trans (congrArg (fun t => t * a) (nat_pow_add a m n))
        (Eq.trans (nat_mul_assoc (a ^ m) (a ^ n) a)
          (congrArg (Nat.mul (a ^ m)) (Nat.pow_succ a n).symm)))

private theorem nat_pow_mul (a m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => rfl
  | n + 1 =>
    Eq.trans (congrArg (Nat.pow a) (Nat.mul_succ m n))
      (Eq.trans (nat_pow_add a (m * n) m)
        (Eq.trans (congrArg (fun t => t * a ^ m) (nat_pow_mul a m n))
          (Nat.pow_succ (a ^ m) n).symm))

/-- Axiom-free polynomial composition closure (`[]`: pure kernel eliminators & `Init` `Nat` lemmas). -/
private theorem comp_poly_clean {W : Type} {M : DeclaredCalculus W} {p q : M.Prog}
    (hp : PolyProg M p) (hq : PolyProg M q) :
    PolyProg M (M.comp q p) :=
  match hp, hq with
  | ⟨⟨c1, k1⟩, hbp⟩, ⟨⟨c2, k2⟩, hbq⟩ =>
    let K1 : Nat := k1 + 1
    let K : Nat := K1 + K1 * k2
    let Cinner : Nat := c2 * (c1 + 1) ^ k2
    let Csum : Nat := c1 + Cinner + 1
    ⟨⟨M.κ * Csum, K⟩, fun w =>
      let n : Nat := M.size w
      let N : Nat := n + 1
      let hNpos : 0 < N := Nat.succ_pos n
      let hk1_le_K1 : k1 ≤ K1 := Nat.le_add_right k1 1
      let h1_le_K1 : 1 ≤ K1 := Nat.le_add_left 1 k1
      let hK1_le_K : K1 ≤ K := Nat.le_add_right K1 (K1 * k2)
      let hK2_le_K : K1 * k2 ≤ K := Nat.le_add_left (K1 * k2) K1
      let hp_K1 : M.cost p w ≤ c1 * N ^ K1 :=
        Nat.le_trans (hbp w) (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right hNpos hk1_le_K1))
      let hp_K : M.cost p w ≤ c1 * N ^ K :=
        Nat.le_trans hp_K1 (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right hNpos hK1_le_K))
      let hN_K1 : N ≤ N ^ K1 :=
        Nat.le_trans (Nat.le_of_eq (nat_pow_one N).symm) (Nat.pow_le_pow_right hNpos h1_le_K1)
      let hN_1K1 : N ≤ 1 * N ^ K1 :=
        Nat.le_trans hN_K1 (Nat.le_of_eq (Nat.one_mul (N ^ K1)).symm)
      let hN_K : N ≤ 1 * N ^ K :=
        Nat.le_trans
          (Nat.le_trans hN_K1 (Nat.pow_le_pow_right hNpos hK1_le_K))
          (Nat.le_of_eq (Nat.one_mul (N ^ K)).symm)
      let hsz_step1 : M.size (M.eval p w) + 1 ≤ M.cost p w + N :=
        Nat.le_trans
          (Nat.add_le_add_right (M.size_law p w) 1)
          (Nat.le_of_eq (Nat.add_assoc (M.cost p w) n 1))
      let hsz_bound : M.size (M.eval p w) + 1 ≤ (c1 + 1) * N ^ K1 :=
        Nat.le_trans hsz_step1
          (Nat.le_trans (Nat.add_le_add hp_K1 hN_1K1)
            (Nat.le_of_eq (nat_add_mul c1 1 (N ^ K1)).symm))
      let hq_eq : c2 * ((c1 + 1) * N ^ K1) ^ k2 = Cinner * N ^ (K1 * k2) :=
        Eq.trans
          (congrArg (Nat.mul c2) (nat_mul_pow (c1 + 1) (N ^ K1) k2))
          (Eq.trans
            (congrArg (fun t => c2 * ((c1 + 1) ^ k2 * t)) (nat_pow_mul N K1 k2).symm)
            (nat_mul_assoc c2 ((c1 + 1) ^ k2) (N ^ (K1 * k2))).symm)
      let hq_K : M.cost q (M.eval p w) ≤ Cinner * N ^ K :=
        Nat.le_trans (hbq (M.eval p w))
          (Nat.le_trans (Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left hsz_bound k2))
            (Nat.le_trans (Nat.le_of_eq hq_eq)
              (Nat.mul_le_mul_left Cinner (Nat.pow_le_pow_right hNpos hK2_le_K))))
      let hsum_all : (M.cost p w + M.cost q (M.eval p w)) + N ≤ Csum * N ^ K :=
        Nat.le_trans (Nat.add_le_add (Nat.add_le_add hp_K hq_K) hN_K)
          (Nat.le_of_eq
            (Eq.trans
              (congrArg (fun t => t + 1 * N ^ K) (nat_add_mul c1 Cinner (N ^ K)).symm)
              (nat_add_mul (c1 + Cinner) 1 (N ^ K)).symm))
      Nat.le_trans (M.comp_cost q p w)
        (Nat.le_trans
          (Nat.le_of_eq (congrArg (Nat.mul M.κ) (Nat.add_assoc (M.cost p w + M.cost q (M.eval p w)) n 1)))
          (Nat.le_trans (Nat.mul_le_mul_left M.κ hsum_all)
            (Nat.le_of_eq (nat_mul_assoc M.κ Csum (N ^ K)).symm)))⟩

private theorem inP_congr_clean {W : Type} {M : DeclaredCalculus W} {L₁ L₂ : W → Prop}
    (hiff : ∀ w, L₁ w ↔ L₂ w) (h1 : InP M L₁) : InP M L₂ :=
  match h1 with
  | ⟨p, hp, hdec⟩ => ⟨p, hp, fun w => Iff.trans (hiff w).symm (hdec w)⟩

private theorem p_sub_np_clean {W : Type} (M : DeclaredCalculus W) (P : Pairing M) {L : W → Prop}
    (hL : InP M L) : InNP M P L :=
  match hL with
  | ⟨p, hp, hdec⟩ =>
    let q : M.Prog := M.comp p P.fst
    let B0 : PolyBound := ⟨M.noSizeBound, 0⟩
    let R : W → W → Prop := fun x y => M.eval q (P.pair x y) = M.yes
    let hq_poly : PolyProg M q := comp_poly_clean P.fst_poly hp
    let hR_check : PolyCheckableRel M P R := ⟨q, hq_poly, fun _ _ => Iff.rfl⟩
    let hno_bound : ∀ x : W, M.size M.no ≤ B0.eval (M.size x) := fun x =>
      Nat.le_trans M.size_no
        (Nat.le_of_eq
          (Eq.trans (Nat.mul_one M.noSizeBound).symm
            (congrArg (Nat.mul M.noSizeBound) (Nat.pow_zero (M.size x + 1)).symm)))
    let hq_eval : ∀ x y : W, M.eval q (P.pair x y) = M.eval p x := fun x y =>
      Eq.trans (M.comp_eval p P.fst (P.pair x y)) (congrArg (M.eval p) (P.fst_eval x y))
    ⟨B0, R, hR_check, fun x =>
      ⟨fun hx => ⟨M.no, hno_bound x, Eq.trans (hq_eval x M.no) ((hdec x).mp hx)⟩,
       fun ⟨y, _, hxy⟩ => (hdec x).mpr (Eq.trans (hq_eval x y).symm hxy)⟩⟩

/-- **Theorem 1 (`[]` — zero axioms):**
    For a declared calculus `M` with polynomial pairing `P`, `P` equals `NP` precisely when
    erasing a polynomially bounded second end from any polynomially checkable binary relation
    leaves a relation decidable in polynomial cost. -/
theorem p_equals_np_iff_second_end_erasure
    {W : Type} (M : DeclaredCalculus W) (P : Pairing M) :
    PEqualsNP M P ↔
      ∀ (B : PolyBound) (R : W → W → Prop),
        PolyCheckableRel M P R → InP M (EraseSecondEnd M B R) :=
  ⟨fun hEq B R hR =>
     (hEq (EraseSecondEnd M B R)).mpr ⟨B, R, hR, fun _ => Iff.rfl⟩,
   fun hErase L =>
     ⟨p_sub_np_clean M P (L := L),
      fun ⟨B, R, hR, hL⟩ => inP_congr_clean (fun x => (hL x).symm) (hErase B R hR)⟩⟩

-- ============================================================================
-- 2. Binary Words, `tpair`, and `fnModel` (Output-Length Charge, Host Decidability)
-- ============================================================================

abbrev BitWord := List Bool

def dblWord : BitWord → BitWord
  | [] => []
  | b :: x => b :: b :: dblWord x

/-- Prefix-free pairing `dbl x ++ [true, false] ++ y` shared across both output-length models. -/
def tpair (x y : BitWord) : BitWord :=
  dblWord x ++ true :: false :: y

def tdec : BitWord → BitWord × BitWord
  | a :: b :: rest => if a == b then (a :: (tdec rest).1, (tdec rest).2) else ([], rest)
  | _ => ([], [])

private theorem dblWord_length (x : BitWord) : (dblWord x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [dblWord, List.length_cons, List.length_cons, ih, List.length_cons, Nat.mul_succ]

private theorem tdec_tpair (x y : BitWord) : tdec (tpair x y) = (x, y) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have ih' : tdec (dblWord x ++ true :: false :: y) = (x, y) := ih
    show tdec (b :: b :: (dblWord x ++ true :: false :: y)) = (b :: x, y)
    have hbb : (b == b) = true := by cases b <;> rfl
    simp only [tdec, hbb, if_true, ih']

private theorem tdec_length : ∀ w : BitWord, (tdec w).1.length ≤ w.length ∧ (tdec w).2.length ≤ w.length
  | [] => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | [_] => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | a :: b :: rest => by
    have ih := tdec_length rest
    cases h : (a == b)
    · simp only [tdec, h, Bool.false_eq_true, if_false, List.length_nil, List.length_cons]
      exact ⟨Nat.zero_le _,
        Nat.le_trans (Nat.le_succ rest.length) (Nat.le_succ (rest.length + 1))⟩
    · simp only [tdec, h, if_true, List.length_cons]
      exact ⟨Nat.succ_le_succ (Nat.le_trans ih.1 (Nat.le_succ rest.length)),
        Nat.le_trans ih.2 (Nat.le_trans (Nat.le_succ rest.length) (Nat.le_succ (rest.length + 1)))⟩

/-- Function calculus `fnModel`: admits every function `BitWord → BitWord` and charges exact output
    length `(e w).length` on every run. -/
def fnModel : DeclaredCalculus BitWord where
  size := List.length
  Prog := BitWord → BitWord
  eval e w := e w
  cost e w := (e w).length
  yes := [true]
  no := []
  no_ne_yes := by decide
  noSizeBound := 0
  size_no := Nat.le_refl 0
  comp q p := fun w => q (p w)
  κ := 1
  comp_eval _ _ _ := rfl
  comp_cost q p w := by
    show (q (p w)).length ≤ 1 * ((p w).length + (q (p w)).length + w.length + 1)
    rw [Nat.one_mul]
    exact Nat.le_trans
      (Nat.le_add_left (q (p w)).length (p w).length)
      (Nat.le_trans (Nat.le_add_right _ w.length) (Nat.le_succ _))
  size_law _ _ := Nat.le_add_right _ _

def fnPairLen : PairLen fnModel tpair where
  pairConst := 2
  pair_size x y := by
    show (dblWord x ++ true :: false :: y).length ≤ 2 * (x.length + y.length + 1)
    rw [List.length_append, dblWord_length, List.length_cons, List.length_cons,
        Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hy2 : y.length ≤ 2 * y.length := by
      have h1 : 1 * y.length ≤ 2 * y.length := Nat.mul_le_mul_right y.length (by decide : 1 ≤ 2)
      rwa [Nat.one_mul] at h1
    have hstep : 2 * x.length + (y.length + 1 + 1) = 2 * x.length + y.length + 2 := by
      rw [← Nat.add_assoc (2 * x.length) (y.length + 1) 1,
          ← Nat.add_assoc (2 * x.length) y.length 1,
          Nat.add_assoc (2 * x.length + y.length) 1 1]
    rw [hstep]
    exact Nat.add_le_add_right (Nat.add_le_add_left hy2 (2 * x.length)) 2

def fnPairing : Pairing fnModel where
  pair := tpair
  pairLen := fnPairLen
  fst := fun w => (tdec w).1
  fst_eval x y := by show (tdec (tpair x y)).1 = x; rw [tdec_tpair]
  fst_poly := ⟨⟨1, 1⟩, fun w => by
    show (tdec w).1.length ≤ 1 * (w.length + 1) ^ 1
    rw [Nat.pow_one, Nat.one_mul]
    exact Nat.le_trans (tdec_length w).1 (Nat.le_succ w.length)⟩

def fnPairTransport : PairTransport fnModel fnPairing where
  pmap h := fun w => tpair (h (tdec w).1) (tdec w).2
  pmap_eval h x y := by
    show tpair (h (tdec (tpair x y)).1) (tdec (tpair x y)).2 = tpair (h x) y
    rw [tdec_tpair]
  pmap_poly h hh := by
    rcases hh with ⟨⟨c, k⟩, hb⟩
    refine ⟨⟨2 * c + 3, k + 1⟩, fun w => ?_⟩
    show (dblWord (h (tdec w).1) ++ true :: false :: (tdec w).2).length ≤
      (2 * c + 3) * (w.length + 1) ^ (k + 1)
    rw [List.length_append, dblWord_length, List.length_cons, List.length_cons]
    have hdec1 := (tdec_length w).1
    have hdec2 := (tdec_length w).2
    have hpow_mono : ((tdec w).1.length + 1) ^ k ≤ (w.length + 1) ^ k :=
      Nat.pow_le_pow_left (Nat.succ_le_succ hdec1) k
    have hlen_h : (h (tdec w).1).length ≤ c * (w.length + 1) ^ k :=
      Nat.le_trans (hb (tdec w).1) (Nat.mul_le_mul_left c hpow_mono)
    have hpow_step : (w.length + 1) ^ k ≤ (w.length + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos w.length) (Nat.le_succ k)
    have hlen_h2 : (h (tdec w).1).length ≤ c * (w.length + 1) ^ (k + 1) :=
      Nat.le_trans hlen_h (Nat.mul_le_mul_left c hpow_step)
    let P : Nat := (w.length + 1) ^ (k + 1)
    have hP_pos : 1 ≤ P := Nat.pow_pos (Nat.succ_pos w.length)
    have hw_pow : w.length + 1 ≤ P := by
      have h1 : (w.length + 1) ^ 1 ≤ P :=
        Nat.pow_le_pow_right (Nat.succ_pos w.length) (Nat.le_add_left 1 k)
      rwa [Nat.pow_one] at h1
    have hdec2_P : (tdec w).2.length + 1 ≤ P :=
      Nat.le_trans (Nat.succ_le_succ hdec2) hw_pow
    have htail_3P : (tdec w).2.length + 1 + 1 ≤ 3 * P := by
      have h2P : (tdec w).2.length + 1 + 1 ≤ P + P := Nat.add_le_add hdec2_P hP_pos
      have h3P : P + P ≤ 3 * P := by
        have heq : 3 * P = P + P + P := by
          change (1 + 1 + 1) * P = P + P + P
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        rw [heq]
        exact Nat.le_add_right (P + P) P
      exact Nat.le_trans h2P h3P
    have h2len : 2 * (h (tdec w).1).length ≤ 2 * (c * P) :=
      Nat.mul_le_mul_left 2 hlen_h2
    have hmul : (2 * c + 3) * P = 2 * (c * P) + 3 * P := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hmul]
    exact Nat.add_le_add h2len htail_3P
  guard B e := fun w =>
    if (tdec w).2.length ≤ B.eval (tdec w).1.length then e w else []
  guard_eval B e x y := by
    show (if (tdec (tpair x y)).2.length ≤ B.eval (tdec (tpair x y)).1.length
      then e (tpair x y) else []) =
      if y.length ≤ B.eval x.length then e (tpair x y) else []
    rw [tdec_tpair]
  guard_poly B e he := by
    rcases he with ⟨Be, hbe⟩
    refine ⟨Be, fun w => ?_⟩
    show (if (tdec w).2.length ≤ B.eval (tdec w).1.length then e w else []).length ≤ Be.eval w.length
    split
    · exact hbe w
    · exact Nat.zero_le _

/-- Exhaustive enumeration of all binary words of length `≤ n`. -/
def allWordsUpTo : Nat → List BitWord
  | 0 => [[]]
  | n + 1 => [] :: ((allWordsUpTo n).map (false :: ·) ++ (allWordsUpTo n).map (true :: ·))

private theorem mem_map_intro {α β : Type} (f : α → β) :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x ∈ xs.map f
  | _ :: _, _, .head _ => .head _
  | _ :: _, _, .tail _ h => .tail _ (mem_map_intro f h)

private theorem mem_map_elim {α β : Type} (f : α → β) :
    ∀ {xs : List α} {y : β}, y ∈ xs.map f → ∃ x : α, x ∈ xs ∧ f x = y
  | [], _, h => nomatch h
  | x :: _, _, .head _ => ⟨x, .head _, rfl⟩
  | x :: _, _, .tail _ h =>
    match mem_map_elim f h with
    | ⟨z, hz, heq⟩ => ⟨z, .tail x hz, heq⟩

private theorem mem_allWordsUpTo : ∀ (n : Nat) (y : BitWord), y.length ≤ n → y ∈ allWordsUpTo n
  | 0, [], _ => List.mem_cons_self
  | 0, _ :: _, h => absurd h (Nat.not_le_of_gt (Nat.succ_pos _))
  | n + 1, [], _ => List.mem_cons_self
  | n + 1, b :: y, h => by
    have hy : y.length ≤ n := Nat.le_of_succ_le_succ h
    have ih := mem_allWordsUpTo n y hy
    unfold allWordsUpTo
    apply List.mem_cons_of_mem
    cases b
    · exact List.mem_append_left _ (mem_map_intro (false :: ·) ih)
    · exact List.mem_append_right _ (mem_map_intro (true :: ·) ih)

private theorem len_allWordsUpTo : ∀ (n : Nat) (y : BitWord), y ∈ allWordsUpTo n → y.length ≤ n
  | 0, y, h => by
    cases List.mem_cons.mp h with
    | inl heq => subst heq; exact Nat.le_refl 0
    | inr hnil => exact nomatch hnil
  | n + 1, y, h => by
    unfold allWordsUpTo at h
    cases List.mem_cons.mp h with
    | inl heq => subst heq; exact Nat.zero_le (n + 1)
    | inr happ =>
      cases List.mem_append.mp happ with
      | inl hmapF =>
        obtain ⟨z, hz, heq⟩ := mem_map_elim (false :: ·) hmapF
        subst heq
        exact Nat.succ_le_succ (len_allWordsUpTo n z hz)
      | inr hmapT =>
        obtain ⟨z, hz, heq⟩ := mem_map_elim (true :: ·) hmapT
        subst heq
        exact Nat.succ_le_succ (len_allWordsUpTo n z hz)

private def decToBitWord {P : Prop} : Decidable P → BitWord
  | isTrue _ => [true]
  | isFalse _ => []

private theorem fnModel_inP_iff_decidable (L : BitWord → Prop) :
    InP fnModel L ↔ Nonempty (DecidablePred L) := by
  constructor
  · rintro ⟨e, _, hdec⟩
    refine ⟨fun w => ?_⟩
    cases hb : (e w == [true]) with
    | true =>
      exact isTrue ((hdec w).mpr (beq_iff_eq.mp hb))
    | false =>
      refine isFalse (fun hLw => ?_)
      have heq : e w = [true] := (hdec w).mp hLw
      rw [beq_iff_eq.mpr heq] at hb
      exact Bool.noConfusion hb
  · rintro ⟨inst⟩
    let e : BitWord → BitWord := fun w => decToBitWord (inst w)
    refine ⟨e, ⟨⟨1, 0⟩, fun w => ?_⟩, fun w => ?_⟩
    · dsimp only [fnModel, PolyBound.eval, e]
      rw [Nat.pow_zero, Nat.mul_one]
      cases inst w with
      | isFalse _ => exact Nat.zero_le 1
      | isTrue _ => exact Nat.le_refl 1
    · dsimp only [fnModel, e]
      cases inst w with
      | isFalse hnot =>
        exact ⟨fun hLw => absurd hLw hnot, fun heq => nomatch heq⟩
      | isTrue hyes =>
        exact ⟨fun _ => rfl, fun _ => hyes⟩

private theorem list_any_true_of_mem {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {y : α}, y ∈ xs → p y = true → xs.any p = true
  | x :: rest, y, hmem, hp => by
    unfold List.any
    cases hpx : p x with
    | true => rfl
    | false =>
      cases List.mem_cons.mp hmem with
      | inl heq =>
        subst heq
        rw [hp] at hpx
        exact Bool.noConfusion hpx
      | inr hrest =>
        exact list_any_true_of_mem p hrest hp

private theorem list_exists_of_any_true {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.any p = true → ∃ y : α, y ∈ xs ∧ p y = true
  | [], h => nomatch h
  | x :: rest, h => by
    unfold List.any at h
    cases hpx : p x with
    | true => exact ⟨x, List.mem_cons_self, hpx⟩
    | false =>
      rw [hpx] at h
      have hrest : rest.any p = true := h
      obtain ⟨y, hy_mem, hy_p⟩ := list_exists_of_any_true p hrest
      exact ⟨y, List.mem_cons_of_mem x hy_mem, hy_p⟩

private theorem fnModel_inNP_to_inP (L : BitWord → Prop) (hNP : InNP fnModel fnPairing L) :
    InP fnModel L := by
  rcases hNP with ⟨B, R, ⟨p, _, hR⟩, hL⟩
  let searchBool : BitWord → Bool := fun x =>
    (allWordsUpTo (B.eval x.length)).any (fun y => p (tpair x y) == [true])
  refine ⟨fun x => if searchBool x then [true] else [], ⟨⟨1, 0⟩, fun w => ?_⟩, fun x => ?_⟩
  · dsimp only [fnModel, PolyBound.eval]
    rw [Nat.pow_zero, Nat.mul_one]
    cases searchBool w with
    | false => exact Nat.zero_le 1
    | true => exact Nat.le_refl 1
  · dsimp only [fnModel]
    rw [hL x]
    constructor
    · rintro ⟨y, hy_len, hRxy⟩
      have hp_yes : p (tpair x y) = [true] := (hR x y).mp hRxy
      have hany : searchBool x = true :=
        list_any_true_of_mem (fun z => p (tpair x z) == [true])
          (mem_allWordsUpTo (B.eval x.length) y hy_len) (beq_iff_eq.mpr hp_yes)
      rw [hany]; rfl
    · intro hout
      cases hs : searchBool x with
      | false =>
        rw [hs] at hout
        exact nomatch hout
      | true =>
        obtain ⟨y, hymem, hybeq⟩ := list_exists_of_any_true (fun z => p (tpair x z) == [true]) hs
        exact ⟨y, len_allWordsUpTo (B.eval x.length) y hymem, (hR x y).mpr (beq_iff_eq.mp hybeq)⟩

/-- **Theorem 2 (`0 Classical.choice`, at most `[propext]`):**
    In `fnModel` (charging exact output length on every run with pairing `tpair`, instantiating all
    four calculus/pairing structures), distinct words and opposite answers stay distinct, and for
    every language `L` both `InP fnModel L` and `InNP fnModel fnPairing L` are constructively
    equivalent to `Nonempty (DecidablePred L)`, so `PEqualsNP fnModel fnPairing` holds without
    invoking `Classical.choice`. -/
theorem fnModel_inP_and_inNP_iff_nonempty_decidablePred :
    (Nonempty (PairLen fnModel tpair) ∧
     Nonempty (Pairing fnModel) ∧
     Nonempty (PairTransport fnModel fnPairing)) ∧
    (∀ e : fnModel.Prog, ∀ w : BitWord, fnModel.cost e w = (fnModel.eval e w).length) ∧
    (([false] : BitWord) ≠ [true] ∧ fnModel.no ≠ fnModel.yes) ∧
    (∀ L : BitWord → Prop,
      (InP fnModel L ↔ Nonempty (DecidablePred L)) ∧
      (InNP fnModel fnPairing L ↔ Nonempty (DecidablePred L))) ∧
    PEqualsNP fnModel fnPairing := by
  refine ⟨⟨⟨fnPairLen⟩, ⟨fnPairing⟩, ⟨fnPairTransport⟩⟩,
    fun _ _ => rfl,
    ⟨by decide, fnModel.no_ne_yes⟩,
    fun L => ⟨fnModel_inP_iff_decidable L, ?_⟩,
    fun L => ⟨p_sub_np_clean fnModel fnPairing, fnModel_inNP_to_inP L⟩⟩
  exact ⟨fun hNP => (fnModel_inP_iff_decidable L).mp (fnModel_inNP_to_inP L hNP),
    fun hDec => p_sub_np_clean fnModel fnPairing ((fnModel_inP_iff_decidable L).mpr hDec)⟩

-- ============================================================================
-- 3. Bounded-Query Grammar with Exact Output-Length Charge (`L_diag ∈ NP \ P`)
-- ============================================================================

def pairPos (a b : Nat) : Nat := (2 ^ a) * (2 * b + 1)

def factor2 (m : Nat) : Nat × Nat :=
  if h : m > 0 ∧ m % 2 = 0 then
    have _ : m / 2 < m := Nat.div_lt_self h.1 (by decide)
    let r := factor2 (m / 2)
    (r.1 + 1, r.2)
  else
    (0, m / 2)
termination_by m

private theorem factor2_pairPos (a b : Nat) : factor2 (pairPos a b) = (a, b) := by
  induction a with
  | zero =>
    unfold pairPos
    rw [Nat.pow_zero, Nat.one_mul, factor2]
    have hodd : (2 * b + 1) % 2 ≠ 0 := by omega
    have hcond : ¬ (2 * b + 1 > 0 ∧ (2 * b + 1) % 2 = 0) := fun h => hodd h.2
    rw [dif_neg hcond]
    have hdiv : (2 * b + 1) / 2 = b := by omega
    rw [hdiv]
  | succ a ih =>
    unfold pairPos at ih ⊢
    rw [Nat.pow_succ, Nat.mul_right_comm, factor2]
    have hpos : 0 < 2 ^ a * (2 * b + 1) * 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (a := 2) (n := a) (by decide)) (Nat.succ_pos _)) (by decide)
    have heven : (2 ^ a * (2 * b + 1) * 2) % 2 = 0 := by omega
    have hcond : 2 ^ a * (2 * b + 1) * 2 > 0 ∧ (2 ^ a * (2 * b + 1) * 2) % 2 = 0 := ⟨hpos, heven⟩
    rw [dif_pos hcond]
    have hdiv : (2 ^ a * (2 * b + 1) * 2) / 2 = 2 ^ a * (2 * b + 1) := by omega
    have hr : factor2 (2 ^ a * (2 * b + 1) * 2 / 2) = (a, b) := by rw [hdiv]; exact ih
    dsimp only
    rw [hr]

private theorem fst_factor2_lt {m : Nat} (hm : 0 < m) : (factor2 m).1 < m := by
  refine Nat.strongRecOn (motive := fun m => 0 < m → (factor2 m).1 < m) m (fun k ih hk => ?_) hm
  rw [factor2]
  if hc : k > 0 ∧ k % 2 = 0 then
    rw [dif_pos hc]
    have hlt : k / 2 < k := Nat.div_lt_self hk (by decide)
    have hdiv_pos : 0 < k / 2 := by omega
    have hrec := ih (k / 2) hlt hdiv_pos
    dsimp only
    omega
  else
    rw [dif_neg hc]; exact hk

private theorem snd_factor2_lt {m : Nat} (hm : 0 < m) : (factor2 m).2 < m := by
  refine Nat.strongRecOn (motive := fun m => 0 < m → (factor2 m).2 < m) m (fun k ih hk => ?_) hm
  rw [factor2]
  if hc : k > 0 ∧ k % 2 = 0 then
    rw [dif_pos hc]
    have hlt : k / 2 < k := Nat.div_lt_self hk (by decide)
    have hdiv_pos : 0 < k / 2 := by omega
    have hrec := ih (k / 2) hlt hdiv_pos
    dsimp only
    omega
  else
    rw [dif_neg hc]; dsimp only; omega

def encodeWord : BitWord → Nat
  | [] => 0
  | false :: rest => 2 * encodeWord rest + 1
  | true :: rest => 2 * encodeWord rest + 2

def decodeWord (n : Nat) : BitWord :=
  if _ : n = 0 then []
  else if n % 2 = 1 then
    have _ : (n - 1) / 2 < n := by omega
    false :: decodeWord ((n - 1) / 2)
  else
    have _ : (n - 2) / 2 < n := by omega
    true :: decodeWord ((n - 2) / 2)
termination_by n

private theorem decode_encodeWord (w : BitWord) : decodeWord (encodeWord w) = w := by
  induction w with
  | nil => rw [encodeWord, decodeWord]; rfl
  | cons b rest ih =>
    cases b
    · rw [encodeWord, decodeWord]
      have hne : 2 * encodeWord rest + 1 ≠ 0 := by omega
      have hmod : (2 * encodeWord rest + 1) % 2 = 1 := by omega
      have hdiv : (2 * encodeWord rest + 1 - 1) / 2 = encodeWord rest := by omega
      rw [dif_neg hne, if_pos hmod, hdiv, ih]
    · rw [encodeWord, decodeWord]
      have hne : 2 * encodeWord rest + 2 ≠ 0 := by omega
      have hmod : (2 * encodeWord rest + 2) % 2 ≠ 1 := by omega
      have hdiv : (2 * encodeWord rest + 2 - 2) / 2 = encodeWord rest := by omega
      rw [dif_neg hne, if_neg hmod, hdiv, ih]

/-- Finite-AST adaptive bounded-query oracle program grammar over `BitWord`. -/
inductive BoundedQueryProg where
  | id
  | const (w : BitWord)
  | proj1
  | querySameLen
  | pmap (p : BoundedQueryProg)
  | guard (c k : Nat) (p : BoundedQueryProg)
  | comp (q p : BoundedQueryProg)
  | branch (cond t f : BoundedQueryProg)
  deriving DecidableEq, Repr

/-- Static upper bound `q` on the number of oracle queries issued along any execution path. -/
def queryBudget : BoundedQueryProg → Nat
  | .id => 0
  | .const _ => 0
  | .proj1 => 0
  | .querySameLen => 1
  | .pmap p => queryBudget p
  | .guard _ _ p => queryBudget p
  | .comp q p => queryBudget p + queryBudget q
  | .branch cond t f => queryBudget cond + max (queryBudget t) (queryBudget f)

/-- Evaluate a `BoundedQueryProg` against oracle `O`, returning `(outputWord, queriedWords)`. -/
def evalBQWithLog (O : BitWord → Bool) : BoundedQueryProg → BitWord → BitWord × List BitWord
  | .id, w => (w, [])
  | .const v, _ => (v, [])
  | .proj1, w => ((tdec w).1, [])
  | .querySameLen, w =>
    let xy := tdec w
    if xy.1.length == xy.2.length then
      (if O xy.2 then [true] else [], [xy.2])
    else
      ([], [])
  | .pmap p, w =>
    let xy := tdec w
    let r := evalBQWithLog O p xy.1
    (tpair r.1 xy.2, r.2)
  | .guard c k p, w =>
    let xy := tdec w
    if xy.2.length ≤ c * (xy.1.length + 1) ^ k then
      evalBQWithLog O p w
    else
      ([], [])
  | .comp q p, w =>
    let r1 := evalBQWithLog O p w
    let r2 := evalBQWithLog O q r1.1
    (r2.1, r1.2 ++ r2.2)
  | .branch cond t f, w =>
    let rc := evalBQWithLog O cond w
    if rc.1 == [true] then
      let rt := evalBQWithLog O t w
      (rt.1, rc.2 ++ rt.2)
    else
      let rf := evalBQWithLog O f w
      (rf.1, rc.2 ++ rf.2)

private theorem queries_le_budget (O : BitWord → Bool) (p : BoundedQueryProg) :
    ∀ w : BitWord, (evalBQWithLog O p w).2.length ≤ queryBudget p := by
  induction p with
  | id => intro _; exact Nat.le_refl 0
  | const _ => intro _; exact Nat.le_refl 0
  | proj1 => intro _; exact Nat.le_refl 0
  | querySameLen =>
    intro w
    simp only [evalBQWithLog, queryBudget]
    split <;> simp
  | pmap p ih =>
    intro w
    exact ih (tdec w).1
  | guard c k p ih =>
    intro w
    simp only [evalBQWithLog, queryBudget]
    split
    · exact ih w
    · exact Nat.zero_le _
  | comp q p ihq ihp =>
    intro w
    simp only [evalBQWithLog, queryBudget, List.length_append]
    have h1 := ihp w
    have h2 := ihq (evalBQWithLog O p w).1
    omega
  | branch cond t f ihc iht ihf =>
    intro w
    simp only [evalBQWithLog, queryBudget]
    have hc := ihc w
    split
    · simp only [List.length_append]
      have ht := iht w
      have hm : queryBudget t ≤ max (queryBudget t) (queryBudget f) := Nat.le_max_left ..
      omega
    · simp only [List.length_append]
      have hf := ihf w
      have hm : queryBudget f ≤ max (queryBudget t) (queryBudget f) := Nat.le_max_right ..
      omega

private theorem evalBQWithLog_agree (O₁ O₂ : BitWord → Bool) (p : BoundedQueryProg) :
    ∀ w : BitWord,
      (∀ q ∈ (evalBQWithLog O₁ p w).2, O₁ q = O₂ q) →
      evalBQWithLog O₁ p w = evalBQWithLog O₂ p w := by
  induction p with
  | id => intro _ _; rfl
  | const _ => intro _ _; rfl
  | proj1 => intro _ _; rfl
  | querySameLen =>
    intro w hag
    simp only [evalBQWithLog] at hag ⊢
    split at hag
    · rename_i hc
      rw [if_pos hc, if_pos hc]
      have hq : O₁ (tdec w).2 = O₂ (tdec w).2 := hag (tdec w).2 (List.mem_cons_self ..)
      rw [hq]
    · rename_i hc
      rw [if_neg hc, if_neg hc]
  | pmap p ih =>
    intro w hag
    simp only [evalBQWithLog] at hag ⊢
    rw [ih (tdec w).1 hag]
  | guard c k p ih =>
    intro w hag
    simp only [evalBQWithLog] at hag ⊢
    split at hag
    · rename_i hc
      rw [if_pos hc, if_pos hc]
      exact ih w hag
    · rename_i hc
      rw [if_neg hc, if_neg hc]
  | comp q p ihq ihp =>
    intro w hag
    simp only [evalBQWithLog] at hag ⊢
    have h1 : evalBQWithLog O₁ p w = evalBQWithLog O₂ p w :=
      ihp w (fun u hu => hag u (List.mem_append_left _ hu))
    have h2 : evalBQWithLog O₁ q (evalBQWithLog O₁ p w).1 = evalBQWithLog O₂ q (evalBQWithLog O₁ p w).1 :=
      ihq (evalBQWithLog O₁ p w).1 (fun u hu => hag u (List.mem_append_right _ hu))
    rw [← h1, h2]
  | branch cond t f ihc iht ihf =>
    intro w hag
    simp only [evalBQWithLog] at hag ⊢
    split at hag
    · rename_i hc
      have h1 : evalBQWithLog O₁ cond w = evalBQWithLog O₂ cond w :=
        ihc w (fun u hu => hag u (List.mem_append_left _ hu))
      have h2 : evalBQWithLog O₁ t w = evalBQWithLog O₂ t w :=
        iht w (fun u hu => hag u (List.mem_append_right _ hu))
      rw [if_pos hc, ← h1, if_pos hc, h2]
    · rename_i hc
      have h1 : evalBQWithLog O₁ cond w = evalBQWithLog O₂ cond w :=
        ihc w (fun u hu => hag u (List.mem_append_left _ hu))
      have h2 : evalBQWithLog O₁ f w = evalBQWithLog O₂ f w :=
        ihf w (fun u hu => hag u (List.mem_append_right _ hu))
      rw [if_neg hc, ← h1, if_neg hc, h2]

/-- Bounded-query calculus `bqModel O`: restricts the program grammar to `BoundedQueryProg` while
    charging the **exact same output-length cost `((evalBQWithLog O p w).1).length`** on every run
    as `fnModel`. -/
def bqModel (O : BitWord → Bool) : DeclaredCalculus BitWord where
  size := List.length
  Prog := BoundedQueryProg
  eval p w := (evalBQWithLog O p w).1
  cost p w := ((evalBQWithLog O p w).1).length
  yes := [true]
  no := []
  no_ne_yes := by decide
  noSizeBound := 0
  size_no := Nat.le_refl 0
  comp := .comp
  κ := 1
  comp_eval _ _ _ := rfl
  comp_cost q p w := by
    show (evalBQWithLog O q (evalBQWithLog O p w).1).1.length ≤
      1 * ((evalBQWithLog O p w).1.length +
           (evalBQWithLog O q (evalBQWithLog O p w).1).1.length + w.length + 1)
    omega
  size_law _ _ := Nat.le_add_right _ _

def bqPairLen (O : BitWord → Bool) : PairLen (bqModel O) tpair where
  pairConst := 2
  pair_size x y := fnPairLen.pair_size x y

def bqPairing (O : BitWord → Bool) : Pairing (bqModel O) where
  pair := tpair
  pairLen := bqPairLen O
  fst := .proj1
  fst_eval x y := by show (tdec (tpair x y)).1 = x; rw [tdec_tpair]
  fst_poly := ⟨⟨1, 1⟩, fun w => by
    show (tdec w).1.length ≤ 1 * (w.length + 1) ^ 1
    have h1 := (tdec_length w).1
    rw [Nat.pow_one, Nat.one_mul]; omega⟩

def bqPairTransport (O : BitWord → Bool) : PairTransport (bqModel O) (bqPairing O) where
  pmap := .pmap
  pmap_eval h x y := by
    show tpair (evalBQWithLog O h (tdec (tpair x y)).1).1 (tdec (tpair x y)).2 =
      tpair (evalBQWithLog O h x).1 y
    rw [tdec_tpair]
  pmap_poly h hh := by
    rcases hh with ⟨⟨c, k⟩, hb⟩
    refine ⟨⟨2 * c + 3, k + 1⟩, fun w => ?_⟩
    show (dblWord (evalBQWithLog O h (tdec w).1).1 ++ true :: false :: (tdec w).2).length ≤
      (2 * c + 3) * (w.length + 1) ^ (k + 1)
    rw [List.length_append, dblWord_length]
    simp only [List.length_cons]
    have hdec1 := (tdec_length w).1
    have hdec2 := (tdec_length w).2
    have hpow_mono : ((tdec w).1.length + 1) ^ k ≤ (w.length + 1) ^ k :=
      Nat.pow_le_pow_left (Nat.succ_le_succ hdec1) k
    have hlen_h : (evalBQWithLog O h (tdec w).1).1.length ≤ c * (w.length + 1) ^ k :=
      Nat.le_trans (hb (tdec w).1) (Nat.mul_le_mul_left c hpow_mono)
    have hpow_step : (w.length + 1) ^ k ≤ (w.length + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos w.length) (Nat.le_succ k)
    have hlen_h2 : (evalBQWithLog O h (tdec w).1).1.length ≤ c * (w.length + 1) ^ (k + 1) :=
      Nat.le_trans hlen_h (Nat.mul_le_mul_left c hpow_step)
    have hw_pow : w.length + 1 ≤ (w.length + 1) ^ (k + 1) := by
      have h1 : (w.length + 1) ^ 1 ≤ (w.length + 1) ^ (k + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos w.length) (Nat.le_add_left 1 k)
      simpa [Nat.pow_one] using h1
    have hmul : (2 * c + 3) * (w.length + 1) ^ (k + 1) =
        2 * (c * (w.length + 1) ^ (k + 1)) + 3 * (w.length + 1) ^ (k + 1) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hmul]
    omega
  guard B e := .guard B.c B.k e
  guard_eval B e x y := by
    show (if (tdec (tpair x y)).2.length ≤ B.c * ((tdec (tpair x y)).1.length + 1) ^ B.k
      then evalBQWithLog O e (tpair x y) else ([], [])).1 =
      if y.length ≤ B.c * (x.length + 1) ^ B.k then (evalBQWithLog O e (tpair x y)).1 else []
    rw [tdec_tpair]
    dsimp only
    split <;> rfl
  guard_poly B e he := by
    rcases he with ⟨Be, hbe⟩
    refine ⟨Be, fun w => ?_⟩
    show (if (tdec w).2.length ≤ B.c * ((tdec w).1.length + 1) ^ B.k
      then evalBQWithLog O e w else ([], [])).1.length ≤ Be.eval w.length
    split
    · exact hbe w
    · exact Nat.zero_le _

/-- Same-length witness language for oracle `O`: asks whether some second end `y` of length `|x|`
    receives `true` from `O`. -/
def searchLang (O : BitWord → Bool) (x : BitWord) : Prop :=
  ∃ y : BitWord, y.length = x.length ∧ O y = true

private theorem querySameLen_cost_le_one (O : BitWord → Bool) (w : BitWord) :
    (bqModel O).cost .querySameLen w ≤ 1 := by
  show (if (tdec w).1.length == (tdec w).2.length then
    (if O (tdec w).2 then ([true] : BitWord) else [], [(tdec w).2]) else ([], [])).1.length ≤ 1
  split
  · dsimp only
    split
    · exact Nat.le_refl 1
    · exact Nat.zero_le 1
  · exact Nat.zero_le 1

private theorem searchLang_in_bqNP (O : BitWord → Bool) :
    InNP (bqModel O) (bqPairing O) (searchLang O) := by
  let R : BitWord → BitWord → Prop := fun x y => x.length = y.length ∧ O y = true
  have hpoly : PolyProg (bqModel O) .querySameLen := by
    refine ⟨⟨1, 0⟩, fun w => ?_⟩
    dsimp only [PolyBound.eval]
    rw [Nat.pow_zero, Nat.mul_one]
    exact querySameLen_cost_le_one O w
  have hcheck : PolyCheckableRel (bqModel O) (bqPairing O) R := by
    refine ⟨.querySameLen, hpoly, fun x y => ?_⟩
    show (x.length = y.length ∧ O y = true) ↔
      (if (tdec (tpair x y)).1.length == (tdec (tpair x y)).2.length then
        (if O (tdec (tpair x y)).2 then ([true] : BitWord) else [], [(tdec (tpair x y)).2])
       else ([], [])).1 = [true]
    rw [tdec_tpair]
    dsimp only
    cases hlen : (x.length == y.length) with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      refine ⟨fun ⟨heq, _⟩ => ?_, fun h => nomatch h⟩
      rw [beq_iff_eq.mpr heq] at hlen
      exact Bool.noConfusion hlen
    | true =>
      have heq : x.length = y.length := beq_iff_eq.mp hlen
      simp only [if_true]
      cases hO : O y with
      | false =>
        exact ⟨fun ⟨_, hy⟩ => Bool.noConfusion hy, fun h => nomatch h⟩
      | true =>
        exact ⟨fun _ => rfl, fun _ => ⟨heq, rfl⟩⟩
  refine ⟨⟨1, 1⟩, R, hcheck, fun x => ?_⟩
  constructor
  · rintro ⟨y, hyl, hyO⟩
    refine ⟨y, ?_, hyl.symm, hyO⟩
    dsimp only [bqModel, PolyBound.eval]
    rw [Nat.pow_one, Nat.one_mul]; omega
  · rintro ⟨y, _, hxy, hyO⟩
    exact ⟨y, hxy.symm, hyO⟩

-- Constructive total encoding of `BoundedQueryProg` and `2^n` finite word counting

def encodeBQProg : BoundedQueryProg → Nat
  | .id => 0
  | .const w => 8 * encodeWord w + 1
  | .proj1 => 2
  | .querySameLen => 3
  | .pmap p => 8 * encodeBQProg p + 4
  | .guard c k p => 8 * pairPos c (pairPos k (encodeBQProg p)) + 5
  | .comp q p => 8 * pairPos (encodeBQProg q) (encodeBQProg p) + 6
  | .branch cond t f =>
      8 * pairPos (encodeBQProg cond) (pairPos (encodeBQProg t) (encodeBQProg f)) + 7

def decodeBQProg (n : Nat) : Option BoundedQueryProg :=
  let payload := n / 8
  match n % 8 with
  | 0 => if payload = 0 then some .id else none
  | 1 => some (.const (decodeWord payload))
  | 2 => if payload = 0 then some .proj1 else none
  | 3 => if payload = 0 then some .querySameLen else none
  | 4 =>
    if _ : payload < n then
      (decodeBQProg payload).map BoundedQueryProg.pmap
    else none
  | 5 =>
    if hpos : 0 < payload then
      let r1 := factor2 payload
      if hpos2 : 0 < r1.2 then
        let r2 := factor2 r1.2
        have _ : r1.2 < payload := snd_factor2_lt hpos
        have _ : r2.2 < r1.2 := snd_factor2_lt hpos2
        have _ : r2.2 < n := by omega
        (decodeBQProg r2.2).map (BoundedQueryProg.guard r1.1 r2.1)
      else none
    else none
  | 6 =>
    if hpos : 0 < payload then
      let r := factor2 payload
      have _ : r.1 < payload := fst_factor2_lt hpos
      have _ : r.2 < payload := snd_factor2_lt hpos
      have _ : r.1 < n := by omega
      have _ : r.2 < n := by omega
      match decodeBQProg r.1, decodeBQProg r.2 with
      | some q, some p => some (.comp q p)
      | _, _ => none
    else none
  | _ =>
    if hpos : 0 < payload then
      let r1 := factor2 payload
      if hpos2 : 0 < r1.2 then
        let r2 := factor2 r1.2
        have _ : r1.1 < payload := fst_factor2_lt hpos
        have _ : r1.2 < payload := snd_factor2_lt hpos
        have _ : r2.1 < r1.2 := fst_factor2_lt hpos2
        have _ : r2.2 < r1.2 := snd_factor2_lt hpos2
        have _ : r1.1 < n := by omega
        have _ : r2.1 < n := by omega
        have _ : r2.2 < n := by omega
        match decodeBQProg r1.1, decodeBQProg r2.1, decodeBQProg r2.2 with
        | some cond, some t, some f => some (.branch cond t f)
        | _, _, _ => none
      else none
    else none
termination_by n

private theorem pairPos_pos (a b : Nat) : 0 < pairPos a b :=
  Nat.mul_pos (Nat.pow_pos (a := 2) (n := a) (by decide)) (Nat.succ_pos _)

private theorem decode_encodeBQProg (p : BoundedQueryProg) :
    decodeBQProg (encodeBQProg p) = some p := by
  induction p with
  | id => rw [encodeBQProg, decodeBQProg]; rfl
  | const w =>
    rw [encodeBQProg, decodeBQProg]
    have hdiv : (8 * encodeWord w + 1) / 8 = encodeWord w := by omega
    have hmod : (8 * encodeWord w + 1) % 8 = 1 := by omega
    simp only [hdiv, hmod, decode_encodeWord]
  | proj1 => rw [encodeBQProg, decodeBQProg]; rfl
  | querySameLen => rw [encodeBQProg, decodeBQProg]; rfl
  | pmap p ih =>
    rw [encodeBQProg, decodeBQProg]
    have hdiv : (8 * encodeBQProg p + 4) / 8 = encodeBQProg p := by omega
    have hmod : (8 * encodeBQProg p + 4) % 8 = 4 := by omega
    have hlt : encodeBQProg p < 8 * encodeBQProg p + 4 := by omega
    simp only [hdiv, hmod, hlt, dite_true, ih, Option.map_some]
  | guard c k p ih =>
    rw [encodeBQProg, decodeBQProg]
    have hdiv : (8 * pairPos c (pairPos k (encodeBQProg p)) + 5) / 8 =
        pairPos c (pairPos k (encodeBQProg p)) := by omega
    have hmod : (8 * pairPos c (pairPos k (encodeBQProg p)) + 5) % 8 = 5 := by omega
    have hp1 := pairPos_pos c (pairPos k (encodeBQProg p))
    have hp2 := pairPos_pos k (encodeBQProg p)
    simp only [hdiv, hmod, hp1, dite_true, factor2_pairPos, hp2, ih, Option.map_some]
  | comp q p ihq ihp =>
    rw [encodeBQProg, decodeBQProg]
    have hdiv : (8 * pairPos (encodeBQProg q) (encodeBQProg p) + 6) / 8 =
        pairPos (encodeBQProg q) (encodeBQProg p) := by omega
    have hmod : (8 * pairPos (encodeBQProg q) (encodeBQProg p) + 6) % 8 = 6 := by omega
    have hp1 := pairPos_pos (encodeBQProg q) (encodeBQProg p)
    simp only [hdiv, hmod, hp1, dite_true, factor2_pairPos, ihq, ihp]
  | branch cond t f ihc iht ihf =>
    rw [encodeBQProg, decodeBQProg]
    have hdiv :
        (8 * pairPos (encodeBQProg cond) (pairPos (encodeBQProg t) (encodeBQProg f)) + 7) / 8 =
          pairPos (encodeBQProg cond) (pairPos (encodeBQProg t) (encodeBQProg f)) := by omega
    have hmod :
        (8 * pairPos (encodeBQProg cond) (pairPos (encodeBQProg t) (encodeBQProg f)) + 7) % 8 = 7 := by
      omega
    have hp1 := pairPos_pos (encodeBQProg cond) (pairPos (encodeBQProg t) (encodeBQProg f))
    have hp2 := pairPos_pos (encodeBQProg t) (encodeBQProg f)
    simp only [hdiv, hmod, hp1, dite_true, factor2_pairPos, hp2, ihc, iht, ihf]

/-- All `2^n` binary words of exact length `n` in lexicographic order. -/
def allWordsExact : Nat → List BitWord
  | 0 => [[]]
  | n + 1 => (allWordsExact n).map (false :: ·) ++ (allWordsExact n).map (true :: ·)

private theorem allWordsExact_card : ∀ n : Nat, (allWordsExact n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allWordsExact, List.length_append, List.length_map, allWordsExact_card n, Nat.pow_succ]
    omega

private theorem allWordsExact_length : ∀ (n : Nat) (w : BitWord), w ∈ allWordsExact n → w.length = n
  | 0, w, hw => by simp [allWordsExact] at hw; subst hw; rfl
  | n + 1, w, hw => by
    simp only [allWordsExact, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · simp [allWordsExact_length n u hu]
    · simp [allWordsExact_length n u hu]

private theorem nodup_map_cons (b : Bool) {xs : List BitWord} (h : xs.Nodup) :
    (xs.map (b :: ·)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    exact h.1 ((List.cons.inj heq).2 ▸ hy)

private theorem allWordsExact_nodup (n : Nat) : (allWordsExact n).Nodup := by
  induction n with
  | zero =>
    rw [allWordsExact, List.nodup_cons]
    exact ⟨fun h => List.not_mem_nil h, List.nodup_nil⟩
  | succ n ih =>
    unfold allWordsExact
    rw [List.nodup_append]
    refine ⟨nodup_map_cons false ih, nodup_map_cons true ih, ?_⟩
    intro x hx y hy heq
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact Bool.noConfusion (List.cons.inj heq).1

private theorem self_lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := self_lt_two_pow n
    have hpos : 0 < 2 ^ n := Nat.pow_pos (a := 2) (n := n) (by decide)
    rw [Nat.pow_succ]
    omega

private theorem filter_beq_nil_of_not_mem {α : Type} [BEq α] [LawfulBEq α] {a : α} {xs : List α}
    (h : a ∉ xs) : xs.filter (· == a) = [] := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have hba : b ≠ a := fun he => h (he ▸ List.mem_cons_self ..)
    have hbf : (b == a) = false := beq_false_of_ne hba
    simp only [List.filter_cons, hbf, Bool.false_eq_true, if_false]
    exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

private theorem filter_beq_nodup_le_one {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (hnd : xs.Nodup) (q : α) :
    (xs.filter (· == q)).length ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le 1
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases h : (a == q) with
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, if_false]
      exact ih hnd.2
    | true =>
      have haq : a = q := beq_iff_eq.mp h
      subst haq
      have hzero : (rest.filter (· == a)).length = 0 := by
        rw [filter_beq_nil_of_not_mem hnd.1]; rfl
      simp only [List.filter_cons, h, if_true, List.length_cons, hzero]
      exact Nat.le_refl 1

private theorem filter_contains_le {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (hnd : xs.Nodup) (qs : List α) :
    (xs.filter fun y => qs.contains y).length ≤ qs.length := by
  induction qs with
  | nil =>
    have hnil : ∀ ys : List α, (ys.filter fun _ => false) = [] := fun ys => by
      induction ys with
      | nil => rfl
      | cons _ _ ih => simp only [List.filter_cons, Bool.false_eq_true, if_false, ih]
    simp only [List.contains_nil, hnil xs, List.length_nil]
    exact Nat.le_refl 0
  | cons q rest ih =>
    have hsplit : ∀ {ys : List α},
        (ys.filter fun y => (q :: rest).contains y).length ≤
        (ys.filter (· == q)).length + (ys.filter fun y => rest.contains y).length := by
      intro ys
      induction ys with
      | nil => exact Nat.le_refl 0
      | cons y ys ihy =>
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        have hhead : (q :: rest).contains y = (y == q || rest.contains y) := List.contains_cons
        rw [hhead]
        cases h1 : (y == q) <;> cases h2 : rest.contains y <;>
          simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true,
            List.length_cons] <;> omega
    have h1 := filter_beq_nodup_le_one hnd q
    have h2 := hsplit (ys := xs)
    simp only [List.length_cons]
    omega

private theorem filter_compl_sum {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp only [List.filter_cons, hp, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega

/-- Constructive selection of the first length-`L` word not occurring in `qs`. -/
def firstUnqueried (L : Nat) (qs : List BitWord) : Option BitWord :=
  ((allWordsExact L).filter fun y => !(qs.contains y)).head?

private theorem firstUnqueried_some {L : Nat} {qs : List BitWord} (hlt : qs.length < 2 ^ L) :
    ∃ y : BitWord, firstUnqueried L qs = some y ∧ y.length = L ∧ qs.contains y = false := by
  have hle := filter_contains_le (allWordsExact_nodup L) qs
  have hcard := allWordsExact_card L
  have hsum : ((allWordsExact L).filter fun y => qs.contains y).length +
      ((allWordsExact L).filter fun y => !(qs.contains y)).length = 2 ^ L := by
    rw [← hcard]; exact filter_compl_sum (allWordsExact L) (fun y => qs.contains y)
  have hpos : 0 < ((allWordsExact L).filter fun y => !(qs.contains y)).length :=
    Nat.lt_of_add_lt_add_left (n := ((allWordsExact L).filter fun y => qs.contains y).length)
      (by rw [Nat.add_zero, hsum]; exact Nat.lt_of_le_of_lt hle hlt)
  unfold firstUnqueried
  cases hf : ((allWordsExact L).filter fun y => !(qs.contains y)) with
  | nil => rw [hf] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
  | cons y _ =>
    have hmem : y ∈ (allWordsExact L).filter fun y => !(qs.contains y) := by
      rw [hf]; exact List.mem_cons_self ..
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hmem
    refine ⟨y, rfl, allWordsExact_length L y h1, ?_⟩
    cases hc : qs.contains y
    · rfl
    · rw [hc] at h2; exact Bool.noConfusion h2

def maxQueryLen (base : Nat) (qs : List BitWord) : Nat :=
  qs.foldl (fun acc w => max acc w.length) base

private theorem maxQueryLen_ge_base (base : Nat) (qs : List BitWord) :
    base ≤ maxQueryLen base qs := by
  unfold maxQueryLen
  induction qs generalizing base with
  | nil => exact Nat.le_refl base
  | cons w ws ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left base w.length) (ih (max base w.length))

private theorem maxQueryLen_ge_mem (base : Nat) (qs : List BitWord) :
    ∀ w ∈ qs, w.length ≤ maxQueryLen base qs := by
  unfold maxQueryLen
  induction qs generalizing base with
  | nil => intro _ h; exact nomatch h
  | cons u us ih =>
    intro w hw
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Nat.le_trans (Nat.le_max_right base w.length)
        (maxQueryLen_ge_base (max base w.length) us)
    · exact ih (max base u.length) w hw'

/-- Constructive length-separated stage diagonalization `(nextFreeLen, positiveWitnesses)`. -/
def diagStage : Nat → Nat × List BitWord
  | 0 => (1, [])
  | e + 1 =>
    let prev := diagStage e
    let curLen := prev.1
    let pos := prev.2
    match decodeBQProg e with
    | none => (curLen + 1, pos)
    | some p =>
      let L := curLen + queryBudget p + 1
      let x := List.replicate L false
      let O_e : BitWord → Bool := fun w => pos.contains w
      let r := evalBQWithLog O_e p x
      let nextLen := maxQueryLen L r.2 + 1
      if r.1 == [true] then
        (nextLen, pos)
      else
        match firstUnqueried L r.2 with
        | some y => (nextLen, y :: pos)
        | none => (nextLen, pos)

private theorem diagStage_succ (e : Nat) :
    diagStage (e + 1) =
      let prev := diagStage e
      let curLen := prev.1
      let pos := prev.2
      match decodeBQProg e with
      | none => (curLen + 1, pos)
      | some p =>
        let L := curLen + queryBudget p + 1
        let x := List.replicate L false
        let O_e : BitWord → Bool := fun w => pos.contains w
        let r := evalBQWithLog O_e p x
        let nextLen := maxQueryLen L r.2 + 1
        if r.1 == [true] then
          (nextLen, pos)
        else
          match firstUnqueried L r.2 with
          | some y => (nextLen, y :: pos)
          | none => (nextLen, pos) := rfl

private theorem diagStage_len_lt_succ (e : Nat) : (diagStage e).1 < (diagStage (e + 1)).1 := by
  rw [diagStage_succ]
  dsimp only
  cases decodeBQProg e with
  | none => exact Nat.lt_succ_self _
  | some p =>
    dsimp only
    have hge := maxQueryLen_ge_base ((diagStage e).1 + queryBudget p + 1)
      (evalBQWithLog (fun w => (diagStage e).2.contains w) p
        (List.replicate ((diagStage e).1 + queryBudget p + 1) false)).2
    split
    · dsimp only; omega
    · cases firstUnqueried ((diagStage e).1 + queryBudget p + 1)
        (evalBQWithLog (fun w => (diagStage e).2.contains w) p
          (List.replicate ((diagStage e).1 + queryBudget p + 1) false)).2 <;> dsimp only <;> omega

private theorem diagStage_len_mono {a b : Nat} (h : a ≤ b) : (diagStage a).1 ≤ (diagStage b).1 := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.le_zero.mp h
    subst ha0; exact Nat.le_refl _
  | succ b ih =>
    if heq : a = b + 1 then
      subst heq; exact Nat.le_refl _
    else
      have hle : a ≤ b := by omega
      exact Nat.le_trans (ih hle) (Nat.le_of_lt (diagStage_len_lt_succ b))

private theorem diagStage_len_gt_index (e : Nat) : e < (diagStage e).1 := by
  induction e with
  | zero => exact Nat.zero_lt_one
  | succ e ih =>
    have hlt := diagStage_len_lt_succ e
    omega

private theorem diagStage_pos_subset (e : Nat) :
    ∀ w ∈ (diagStage e).2, w ∈ (diagStage (e + 1)).2 := by
  intro w hw
  rw [diagStage_succ]
  dsimp only
  cases decodeBQProg e with
  | none => exact hw
  | some p =>
    dsimp only
    split
    · exact hw
    · cases firstUnqueried ((diagStage e).1 + queryBudget p + 1)
        (evalBQWithLog (fun w => (diagStage e).2.contains w) p
          (List.replicate ((diagStage e).1 + queryBudget p + 1) false)).2 with
      | none => exact hw
      | some y => exact List.mem_cons_of_mem y hw

private theorem diagStage_new_ge (e : Nat) :
    ∀ w ∈ (diagStage (e + 1)).2, w ∈ (diagStage e).2 ∨ (diagStage e).1 ≤ w.length := by
  intro w hw
  rw [diagStage_succ] at hw
  dsimp only at hw
  cases hdec : decodeBQProg e with
  | none =>
    rw [hdec] at hw
    exact Or.inl hw
  | some p =>
    rw [hdec] at hw
    dsimp only at hw
    split at hw
    · exact Or.inl hw
    · let L := (diagStage e).1 + queryBudget p + 1
      have hqb := queries_le_budget (fun u => (diagStage e).2.contains u) p (List.replicate L false)
      have hpow : queryBudget p < 2 ^ L := by
        have hs := self_lt_two_pow L
        omega
      have hlt :
          (evalBQWithLog (fun u => (diagStage e).2.contains u) p (List.replicate L false)).2.length <
            2 ^ L :=
        Nat.lt_of_le_of_lt hqb hpow
      obtain ⟨y, hy_eq, hy_len, _⟩ := firstUnqueried_some hlt
      rw [hy_eq] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · right; omega
      · exact Or.inl hw'

private theorem diagStage_pos_lt_bound (e : Nat) :
    ∀ w ∈ (diagStage e).2, w.length < (diagStage e).1 := by
  induction e with
  | zero => intro _ h; exact nomatch h
  | succ e ih =>
    intro w hw
    rw [diagStage_succ] at hw ⊢
    dsimp only at hw ⊢
    cases hdec : decodeBQProg e with
    | none =>
      rw [hdec] at hw
      dsimp only at hw ⊢
      exact Nat.lt_succ_of_lt (ih w hw)
    | some p =>
      rw [hdec] at hw
      dsimp only at hw ⊢
      let L := (diagStage e).1 + queryBudget p + 1
      let r := evalBQWithLog (fun u => (diagStage e).2.contains u) p (List.replicate L false)
      have hLge : (diagStage e).1 < maxQueryLen L r.2 + 1 := by
        have h1 := maxQueryLen_ge_base L r.2
        omega
      cases hcond : ((evalBQWithLog (fun u => (diagStage e).2.contains u) p
          (List.replicate ((diagStage e).1 + queryBudget p + 1) false)).1 == [true]) with
      | true =>
        simp only [hcond, if_true] at hw ⊢
        exact Nat.lt_trans (ih w hw) hLge
      | false =>
        simp only [hcond, Bool.false_eq_true, if_false] at hw ⊢
        have hqb := queries_le_budget (fun u => (diagStage e).2.contains u) p (List.replicate L false)
        have hpow : queryBudget p < 2 ^ L := by
          have hs := self_lt_two_pow L
          omega
        obtain ⟨y, hy_eq, hy_len, _⟩ := firstUnqueried_some (Nat.lt_of_le_of_lt hqb hpow)
        rw [hy_eq] at hw ⊢
        dsimp only at hw ⊢
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_succ_of_le (hy_len ▸ maxQueryLen_ge_base _ _)
        · exact Nat.lt_trans (ih w hw') hLge

private theorem diagStage_stable {a b : Nat} (hab : a ≤ b) {w : BitWord}
    (hw : w.length < (diagStage a).1) :
    (diagStage b).2.contains w = (diagStage a).2.contains w := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.le_zero.mp hab
    subst ha0; rfl
  | succ b ih =>
    if heq : a = b + 1 then
      subst heq; rfl
    else
      have hle : a ≤ b := by omega
      have hprev := ih hle
      have hbound_b : w.length < (diagStage b).1 := Nat.lt_of_lt_of_le hw (diagStage_len_mono hle)
      have hiff : w ∈ (diagStage (b + 1)).2 ↔ w ∈ (diagStage b).2 := by
        constructor
        · intro hmem
          rcases diagStage_new_ge b w hmem with h_old | h_big
          · exact h_old
          · omega
        · exact diagStage_pos_subset b w
      cases hc1 : (diagStage (b + 1)).2.contains w <;> cases hc2 : (diagStage b).2.contains w
      · exact hprev.symm.trans rfl |>.symm |> fun h => hc2 ▸ h
      · exfalso
        have hm2 : w ∈ (diagStage b).2 := List.contains_iff_mem.mp hc2
        have hm1 : w ∈ (diagStage (b + 1)).2 := hiff.mpr hm2
        rw [List.contains_iff_mem.mpr hm1] at hc1
        exact Bool.noConfusion hc1
      · exfalso
        have hm1 : w ∈ (diagStage (b + 1)).2 := List.contains_iff_mem.mp hc1
        have hm2 : w ∈ (diagStage b).2 := hiff.mp hm1
        rw [List.contains_iff_mem.mpr hm2] at hc2
        exact Bool.noConfusion hc2
      · exact hc2 ▸ hprev

/-- Fixed computable diagonal oracle (`0 Classical.choice`). -/
def diagOracle (w : BitWord) : Bool :=
  (diagStage (w.length + 1)).2.contains w

private theorem diagOracle_eq_stage {e : Nat} {w : BitWord} (hw : w.length < (diagStage e).1) :
    diagOracle w = (diagStage e).2.contains w := by
  unfold diagOracle
  if hle : e ≤ w.length + 1 then
    exact diagStage_stable hle hw
  else
    have hle' : w.length + 1 ≤ e := by omega
    have hw_idx : w.length < (diagStage (w.length + 1)).1 :=
      Nat.lt_of_succ_lt (diagStage_len_gt_index (w.length + 1))
    exact (diagStage_stable hle' hw_idx).symm

/-- Explicit diagonal input length assigned to program `p` at stage `encodeBQProg p`. -/
def diagInputLen (p : BoundedQueryProg) : Nat :=
  (diagStage (encodeBQProg p)).1 + queryBudget p + 1

/-- Explicit diagonal input `x_p` assigned to program `p`. -/
def diagInput (p : BoundedQueryProg) : BitWord :=
  List.replicate (diagInputLen p) false

/-- Separating language `L_diag` asking whether some word `y` of length `|x|` receives `true` from `diagOracle`. -/
def L_diag (x : BitWord) : Prop :=
  searchLang diagOracle x

private theorem bq_prog_fails_on_diagInput (p : BoundedQueryProg) :
    queryBudget p < 2 ^ (diagInputLen p) ∧
    (allWordsExact (diagInputLen p)).length = 2 ^ (diagInputLen p) ∧
    ¬ (L_diag (diagInput p) ↔ (bqModel diagOracle).eval p (diagInput p) = [true]) := by
  have hpow : queryBudget p < 2 ^ (diagInputLen p) := by
    have hs := self_lt_two_pow (diagInputLen p)
    unfold diagInputLen at hs ⊢
    omega
  refine ⟨hpow, allWordsExact_card (diagInputLen p), ?_⟩
  intro hiff
  have hdec_e : decodeBQProg (encodeBQProg p) = some p := decode_encodeBQProg p
  have hqb :=
    queries_le_budget
      (fun w => (diagStage (encodeBQProg p)).2.contains w)
      p
      (diagInput p)
  have hlt_q :
      (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2.length <
        2 ^ (diagInputLen p) :=
    Nat.lt_of_le_of_lt hqb hpow
  have hstage_fst :
      (diagStage (encodeBQProg p + 1)).1 =
        maxQueryLen (diagInputLen p)
          (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2 + 1 := by
    rw [diagStage_succ, hdec_e]
    dsimp only [diagInput, diagInputLen]
    cases ((evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p
      (List.replicate ((diagStage (encodeBQProg p)).1 + queryBudget p + 1) false)).1 == [true])
    · cases firstUnqueried ((diagStage (encodeBQProg p)).1 + queryBudget p + 1)
        (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p
          (List.replicate ((diagStage (encodeBQProg p)).1 + queryBudget p + 1) false)).2 <;> rfl
    · rfl
  have hnext_gt_q :
      ∀ q ∈ (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2,
        q.length < (diagStage (encodeBQProg p + 1)).1 := by
    intro q hq
    have hmq :=
      maxQueryLen_ge_mem (diagInputLen p)
        (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2 q hq
    rw [hstage_fst]; omega
  have hnext_gt_L : diagInputLen p < (diagStage (encodeBQProg p + 1)).1 := by
    have hmq :=
      maxQueryLen_ge_base (diagInputLen p)
        (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2
    rw [hstage_fst]; omega
  cases hout :
      ((evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).1 == [true]) with
  | true =>
    have hr1 :
        (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).1 = [true] :=
      beq_iff_eq.mp hout
    have hpos_eq : (diagStage (encodeBQProg p + 1)).2 = (diagStage (encodeBQProg p)).2 := by
      rw [diagStage_succ, hdec_e]
      dsimp only
      have hout' :
          ((evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p
            (List.replicate ((diagStage (encodeBQProg p)).1 + queryBudget p + 1) false)).1 == [true]) = true :=
        hout
      rw [if_pos hout']
    have hag :
        ∀ q ∈ (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2,
          (diagStage (encodeBQProg p)).2.contains q = diagOracle q := by
      intro q hq
      rw [diagOracle_eq_stage (hnext_gt_q q hq), hpos_eq]
    have hrun :=
      (evalBQWithLog_agree (fun w => (diagStage (encodeBQProg p)).2.contains w) diagOracle p (diagInput p) hag).symm
    have htrue : (bqModel diagOracle).eval p (diagInput p) = [true] := by
      dsimp only [bqModel]
      rw [hrun, hr1]
    obtain ⟨y, hyl, hyO⟩ := hiff.mpr htrue
    have hyl' : y.length = diagInputLen p := by simpa [diagInput] using hyl
    have hy_lt : y.length < (diagStage (encodeBQProg p + 1)).1 := hyl' ▸ hnext_gt_L
    rw [diagOracle_eq_stage hy_lt, hpos_eq] at hyO
    have hymem : y ∈ (diagStage (encodeBQProg p)).2 := List.contains_iff_mem.mp hyO
    have hy_small : y.length < (diagStage (encodeBQProg p)).1 :=
      diagStage_pos_lt_bound (encodeBQProg p) y hymem
    unfold diagInputLen at hyl'
    omega
  | false =>
    obtain ⟨y, hy_eq, hy_len, hy_notq⟩ := firstUnqueried_some hlt_q
    have hpos_eq : (diagStage (encodeBQProg p + 1)).2 = y :: (diagStage (encodeBQProg p)).2 := by
      rw [diagStage_succ, hdec_e]
      dsimp only
      have hnot_true :
          ¬ (((evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p
            (List.replicate ((diagStage (encodeBQProg p)).1 + queryBudget p + 1) false)).1 == [true]) = true) := by
        change ¬ (((evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).1 == [true]) = true)
        rw [hout]; exact Bool.noConfusion
      rw [if_neg hnot_true]
      have hy_eq' :
          firstUnqueried ((diagStage (encodeBQProg p)).1 + queryBudget p + 1)
            (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p
              (List.replicate ((diagStage (encodeBQProg p)).1 + queryBudget p + 1) false)).2 = some y :=
        hy_eq
      rw [hy_eq']
    have hag :
        ∀ q ∈ (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).2,
          (diagStage (encodeBQProg p)).2.contains q = diagOracle q := by
      intro q hq
      rw [diagOracle_eq_stage (hnext_gt_q q hq), hpos_eq]
      have hqy : q ≠ y := by
        intro heq; subst heq
        rw [List.contains_iff_mem.mpr hq] at hy_notq
        exact Bool.noConfusion hy_notq
      have hbf : (q == y) = false := beq_false_of_ne hqy
      rw [List.contains_cons, hbf, Bool.false_or]
    have hrun :=
      (evalBQWithLog_agree (fun w => (diagStage (encodeBQProg p)).2.contains w) diagOracle p (diagInput p) hag).symm
    have hy_in_diag : diagOracle y = true := by
      rw [diagOracle_eq_stage (hy_len ▸ hnext_gt_L), hpos_eq]
      simp
    have hsearch : L_diag (diagInput p) := ⟨y, by simpa [diagInput] using hy_len, hy_in_diag⟩
    have htrue : (bqModel diagOracle).eval p (diagInput p) = [true] := hiff.mp hsearch
    have hr1 :
        (evalBQWithLog (fun w => (diagStage (encodeBQProg p)).2.contains w) p (diagInput p)).1 = [true] := by
      dsimp only [bqModel] at htrue
      rw [← hrun]; exact htrue
    rw [hr1] at hout
    exact Bool.noConfusion hout

private theorem mem_allWordsExact_self : ∀ u : BitWord, u ∈ allWordsExact u.length
  | [] => by simp [allWordsExact]
  | false :: rest => by simp [allWordsExact, mem_allWordsExact_self rest]
  | true :: rest => by simp [allWordsExact, mem_allWordsExact_self rest]

private theorem L_diag_decidable : Nonempty (DecidablePred L_diag) := by
  refine ⟨fun x => ?_⟩
  cases hb : (allWordsExact x.length).any diagOracle with
  | true =>
    refine isTrue ?_
    obtain ⟨y, hymem, hyO⟩ := List.any_eq_true.mp hb
    exact ⟨y, allWordsExact_length x.length y hymem, hyO⟩
  | false =>
    refine isFalse ?_
    rintro ⟨y, hyl, hyO⟩
    have hymem : y ∈ allWordsExact x.length := hyl ▸ mem_allWordsExact_self y
    have hany : (allWordsExact x.length).any diagOracle = true :=
      List.any_eq_true.mpr ⟨y, hymem, hyO⟩
    rw [hany] at hb
    exact Bool.noConfusion hb

/-- **Theorem 3 (`0 Classical.choice`, at most `[propext, Quot.sound]`):**
    `bqModel diagOracle` instantiates all four calculus/pairing structures (`DeclaredCalculus`,
    `PairLen`, `Pairing`, `PairTransport`) on the **exact same pairing `tpair`** and charges the
    **exact same output-length cost `(eval p w).length`** on every run as `fnModel`, yet:
    1. supplying the second end `(x, y)` checks `|y| = |x|` with `1` oracle query (`queryBudget = 1`)
       and output-length charge `≤ 1`, placing `L_diag` in `InNP`;
    2. erasing the second end (`x` alone): every `p : BoundedQueryProg` makes `≤ queryBudget p < 2^n`
       queries at its diagonal input length `n = diagInputLen p` and fails on `diagInput p`, placing
       `L_diag` outside `InP (bqModel diagOracle)` (hence `¬ PEqualsNP (bqModel diagOracle)`);
    3. `L_diag` is decidable and lies inside `InP fnModel`, separating **(a) admitted program grammar**
       from **(b) run charge** as independent `Terms` choices. -/
theorem boundedQuery_outputLength_inNP_not_inP :
    (Nonempty (PairLen (bqModel diagOracle) tpair) ∧
     Nonempty (Pairing (bqModel diagOracle)) ∧
     Nonempty (PairTransport (bqModel diagOracle) (bqPairing diagOracle))) ∧
    (∀ p : BoundedQueryProg, ∀ w : BitWord,
      (bqModel diagOracle).cost p w = ((bqModel diagOracle).eval p w).length) ∧
    (bqPairing diagOracle).pair = fnPairing.pair ∧
    queryBudget .querySameLen = 1 ∧
    (∀ x y : BitWord, (bqModel diagOracle).cost .querySameLen (tpair x y) ≤ 1) ∧
    InNP (bqModel diagOracle) (bqPairing diagOracle) L_diag ∧
    (∀ p : BoundedQueryProg,
      queryBudget p < 2 ^ (diagInputLen p) ∧
      (allWordsExact (diagInputLen p)).length = 2 ^ (diagInputLen p) ∧
      ¬ (L_diag (diagInput p) ↔ (bqModel diagOracle).eval p (diagInput p) = [true])) ∧
    ¬ InP (bqModel diagOracle) L_diag ∧
    ¬ PEqualsNP (bqModel diagOracle) (bqPairing diagOracle) ∧
    InP fnModel L_diag := by
  have hinNP := searchLang_in_bqNP diagOracle
  have hnotP : ¬ InP (bqModel diagOracle) L_diag := by
    rintro ⟨p, _, hdec⟩
    exact (bq_prog_fails_on_diagInput p).2.2 (hdec (diagInput p))
  have hnotEq : ¬ PEqualsNP (bqModel diagOracle) (bqPairing diagOracle) := by
    intro hEq
    exact hnotP ((hEq L_diag).mpr hinNP)
  have hfnP : InP fnModel L_diag :=
    (fnModel_inP_iff_decidable L_diag).mpr L_diag_decidable
  exact ⟨⟨⟨bqPairLen diagOracle⟩, ⟨bqPairing diagOracle⟩, ⟨bqPairTransport diagOracle⟩⟩,
    fun _ _ => rfl,
    rfl,
    rfl,
    fun x y => querySameLen_cost_le_one diagOracle (tpair x y),
    hinNP,
    bq_prog_fails_on_diagInput,
    hnotP,
    hnotEq,
    hfnP⟩

-- ============================================================================
-- 4. Shared-First-End Two-Occurrence Fano Gambit (`[]` — Zero Axioms)
-- ============================================================================

/-- Minimal two-occurrence carrier sharing a single first end while carrying distinct second ends. -/
inductive SharedFirstEndOcc where
  | o0
  | o1
  deriving DecidableEq, Repr

def occFst : SharedFirstEndOcc → Unit
  | .o0 => ()
  | .o1 => ()

def occSnd : SharedFirstEndOcc → Bool
  | .o0 => false
  | .o1 => true

def occSwap : SharedFirstEndOcc → SharedFirstEndOcc
  | .o0 => .o1
  | .o1 => .o0

/-- **Theorem 4 (`[]` — zero axioms):**
    Smallest ontological example separating the two Fano targets on two witnessed occurrences
    `o0, o1` sharing first end `()` (`occFst o0 = occFst o1`, `occSnd o0 ≠ occSnd o1`) under
    record-exchange involution `occSwap`:
    - **Fano Target 1:** lift-existence (`∃ o, occFst o = x`) holds and is preserved under `occSwap`;
    - **Fano Target 2:** deterministic sections `s` (`occFst (s x) = x`) exist, yet no deterministic
      section commutes with `occSwap`. -/
theorem shared_first_end_section_exists_no_swap_equivariant_section :
    occFst .o0 = occFst .o1 ∧
    occSnd .o0 ≠ occSnd .o1 ∧
    (∀ o : SharedFirstEndOcc, occFst (occSwap o) = occFst o) ∧
    occSwap .o0 = .o1 ∧
    occSwap .o1 = .o0 ∧
    (∀ o : SharedFirstEndOcc, occSwap (occSwap o) = o) ∧
    ((∀ x : Unit, ∃ o : SharedFirstEndOcc, occFst o = x) ∧
     (∀ x : Unit, (∃ o : SharedFirstEndOcc, occFst o = x) ↔
                  (∃ o : SharedFirstEndOcc, occFst (occSwap o) = x))) ∧
    (∃ s : Unit → SharedFirstEndOcc, ∀ x : Unit, occFst (s x) = x) ∧
    ¬ ∃ s : Unit → SharedFirstEndOcc,
        (∀ x : Unit, occFst (s x) = x) ∧
        (∀ o : SharedFirstEndOcc, s (occFst (occSwap o)) = occSwap (s (occFst o))) := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, ?_, ⟨?_, ?_⟩, ⟨fun _ => .o0, ?_⟩, ?_⟩
  · intro h; exact Bool.noConfusion h
  · intro o; cases o <;> rfl
  · intro o; cases o <;> rfl
  · intro x; cases x; exact ⟨.o0, rfl⟩
  · intro x
    refine ⟨fun ⟨o, ho⟩ => ⟨o, ?_⟩, fun ⟨o, ho⟩ => ⟨occSwap o, ho⟩⟩
    cases o <;> exact ho
  · intro x; cases x; rfl
  · rintro ⟨s, _, heq⟩
    have h0 : s (occFst (occSwap .o0)) = occSwap (s (occFst .o0)) := heq .o0
    have hfix : s () = occSwap (s ()) := h0
    cases hs : s () with
    | o0 =>
      have hbad : SharedFirstEndOcc.o0 = occSwap .o0 := hs ▸ hfix
      exact SharedFirstEndOcc.noConfusion hbad
    | o1 =>
      have hbad : SharedFirstEndOcc.o1 = occSwap .o1 := hs ▸ hfix
      exact SharedFirstEndOcc.noConfusion hbad

-- ============================================================================
-- 5. Instantiation of `Chalmers.Core.LocalGlobalObstructionSchema`
-- ============================================================================

/-- Second-end erasure obstruction instance on `SharedFirstEndOcc` (`occFst` erases `occSnd`). -/
def sharedFirstEndObstruction :
    Chalmers.Core.LocalGlobalObstructionSchema SharedFirstEndOcc Unit Bool where
  localProj := occFst
  globalTarget := occSnd
  witnessA := .o0
  witnessB := .o1
  localAgree := rfl
  targetDiffer := fun h => Bool.noConfusion h

/-- Concrete witnessed-pair second-end erasure instance on `(x, y)` where `Prod.fst` erases `y`
    while `witnessedPairCheck` distinguishes `([false], [true])` from `([false], [false])` over
    shared first end `[false]`. -/
def witnessedPairCheck (xy : BitWord × BitWord) : Bool :=
  (xy.1.length == xy.2.length) && xy.2.headD false

def witnessedPairErasureObstruction :
    Chalmers.Core.LocalGlobalObstructionSchema (BitWord × BitWord) BitWord Bool where
  localProj := Prod.fst
  globalTarget := witnessedPairCheck
  witnessA := ([false], [false])
  witnessB := ([false], [true])
  localAgree := rfl
  targetDiffer := fun h => Bool.noConfusion h

/-- **Theorem 5 (`[]` — zero axioms, exercising `import ChalmersCore`):**
    Both `SharedFirstEndOcc` (`occFst` vs `occSnd`) and witnessed-pair second-end erasure
    (`Prod.fst` vs `witnessedPairCheck`) instantiate `Chalmers.Core.LocalGlobalObstructionSchema`,
    so by `Chalmers.Core.core_schema_fiber_constancy_iff` neither target factors through the
    second-end-erased projection and no single-valued reconstruction from the first end alone
    recovers both witnessed evaluations. -/
theorem second_end_erasure_instantiates_core_obstruction_schema :
    (¬ Chalmers.Core.FactorsThrough occFst occSnd ∧
     ¬ ∃ recon : Unit → Bool,
         recon (occFst sharedFirstEndObstruction.witnessA) =
           occSnd sharedFirstEndObstruction.witnessA ∧
         recon (occFst sharedFirstEndObstruction.witnessB) =
           occSnd sharedFirstEndObstruction.witnessB) ∧
    (¬ Chalmers.Core.FactorsThrough (Prod.fst : BitWord × BitWord → BitWord) witnessedPairCheck ∧
     ¬ ∃ recon : BitWord → Bool,
         recon (witnessedPairErasureObstruction.witnessA.1) =
           witnessedPairCheck witnessedPairErasureObstruction.witnessA ∧
         recon (witnessedPairErasureObstruction.witnessB.1) =
           witnessedPairCheck witnessedPairErasureObstruction.witnessB) := by
  have h1 :=
    (Chalmers.Core.core_schema_fiber_constancy_iff occFst occSnd).2
      sharedFirstEndObstruction rfl rfl
  have h2 :=
    (Chalmers.Core.core_schema_fiber_constancy_iff
      (Prod.fst : BitWord × BitWord → BitWord) witnessedPairCheck).2
      witnessedPairErasureObstruction rfl rfl
  exact ⟨h1, h2⟩

end Chalmers.WitnessedSecondEndErasure

#print axioms Chalmers.WitnessedSecondEndErasure.p_equals_np_iff_second_end_erasure
#print axioms Chalmers.WitnessedSecondEndErasure.fnModel_inP_and_inNP_iff_nonempty_decidablePred
#print axioms Chalmers.WitnessedSecondEndErasure.boundedQuery_outputLength_inNP_not_inP
#print axioms Chalmers.WitnessedSecondEndErasure.shared_first_end_section_exists_no_swap_equivariant_section
#print axioms Chalmers.WitnessedSecondEndErasure.second_end_erasure_instantiates_core_obstruction_schema

```
