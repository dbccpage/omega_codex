import Aleph.«0.1.4.0.0.SeparationProgress»
import AdmissionReplay
import WitnessedDifference.IdentificationUndo
import WitnessedDifference.CancellationCertificate

namespace Reasoning.RegimeControls
open OmegaCodex.MinimalSeparation

/-- OWE-3959 to OWE-3961. The two-item response is evaluated at R2L, with its
original validity and price cap. Each corollary supplies a concrete strict-price proof. -/
theorem linear_price
    (a b : Item4) (valid : validResponse4 R2L4 0 1 [a,b])
    (cap : phiSum4 phiLinear4 [a,b] ≤ phiLinear4 1) :
    ∃ s, applyDelta4 R2L4 [a,b] = some s ∧ Nonempty (Iso4 s U0_4) :=
  mu2_unique_general phiLinear4 phiLinear4_strict a b valid cap

theorem multi_hole_price (n : Nat) (hn : 1 ≤ n)
    (a b : Item4) (valid : validResponse4 R2L4 0 1 [a,b])
    (cap : phiSum4 (phiMultiHole4 n) [a,b] ≤ (phiMultiHole4 n) 1) :
    ∃ s, applyDelta4 R2L4 [a,b] = some s ∧ Nonempty (Iso4 s U0_4) :=
  mu2_unique_general (phiMultiHole4 n) (phiMultiHole4_strict n hn) a b valid cap

theorem single_hole_price (n : Nat) (hn : 1 ≤ n)
    (a b : Item4) (valid : validResponse4 R2L4 0 1 [a,b])
    (cap : phiSum4 (phiSingleHole4 n) [a,b] ≤ (phiSingleHole4 n) 1) :
    ∃ s, applyDelta4 R2L4 [a,b] = some s ∧ Nonempty (Iso4 s U0_4) :=
  mu2_unique_general (phiSingleHole4 n) (phiSingleHole4_strict n hn) a b valid cap

/-- OWE-3967. A uniform rule accepts form zero with an empty argument list,
despite its declared arity one. No malformed admission through applyItem is claimed. -/
theorem malformed_derivable :
    let r : Regime4 := ⟨1,[1],[],[]⟩
    derivableWithRules r [0] (0,[]) ∧ ([] : List Nat).length ≠ r.forms.getD 0 0 :=
  ⟨Or.inr (by decide), by decide⟩

/-- OWE-3968 and OWE-3970. Empty facts and rules imply underivability.
Supplying the empty regime leaves it unchanged. -/
theorem genesis_inertia :
    (∀ i, ¬ derivableWithRules ⟨0,[],[],[]⟩ [] i) ∧
    (∀ (r : Regime4) (i : Inst4), r.insts = [] → ¬ derivableWithRules r [] i) ∧
    OmegaCodex.AdmissionReplay.presentedStep OmegaCodex.AdmissionReplay.emptyRegime (.supply "<>") =
      some OmegaCodex.AdmissionReplay.emptyRegime := by
  refine ⟨fun i => by simp [derivableWithRules], ?_, rfl⟩
  intro r i h
  simp [derivableWithRules,h]

/-- OWE-3972. Replacing the requirement list preserves derivability and separation. -/
theorem requirements_irrelevant (r : Regime4) (req : List (Nat × Nat)) (i : Inst4) (x y : Nat) :
    (derivable4 {r with reqs := req} i ↔ derivable4 r i) ∧
    (separable4 {r with reqs := req} x y ↔ separable4 r x y) := ⟨Iff.rfl,Iff.rfl⟩

open WitnessedDifference.PairExcessCost WitnessedDifference.IdentificationUndo

/-- OWE-4079 and OWE-4081. The two predicates impose opposite size changes. -/
theorem leftover_exclusive (G H : St) :
    ¬ (Leftover.holds .nothingLeft G H ∧ Leftover.holds .uncleared G H) := by
  intro ⟨rise,fall,_⟩
  change H.size = G.size + 1 at rise
  omega

open WitnessedDifference.CancellationCertificate

/-- OWE-4205. Cancel one ±1 and one ±2 pair, leaving two positive ones. -/
theorem historical_certificate : Certificate [1,2,-1,-2,1,1] := by
  refine ⟨[1,2],[1,1],rearr_of_perm ?_, Or.inl ?_⟩
  · exact List.Perm.cons 1 (List.Perm.swap (-1) 2 [-2,1,1])
  · intro x h
    simp at h
    omega

end Reasoning.RegimeControls
