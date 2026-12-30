import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.FiberwiseProduct

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K] {l : ℕ} [Fact l.Prime]

def coverBaseValuation (N : Subfield (Cl K)) (V : ValuationSubring N) : ValuationSubring (Cl K) :=
  Classical.epsilon fun w : ValuationSubring (Cl K) => w.comap (algebraMap N (Cl K)) = V

theorem comap_coverBaseValuation (N : Subfield (Cl K)) (V : ValuationSubring N) :
    (coverBaseValuation N V).comap (algebraMap N (Cl K)) = V := by
  obtain ⟨W, hW⟩ := ptAvgVal_ext (F := N) (E := Cl K) V
  exact Classical.epsilon_spec (p := fun w : ValuationSubring (Cl K) =>
    w.comap (algebraMap N (Cl K)) = V) ⟨W, hW⟩

theorem coverBaseValuation_ne_top (N : Subfield (Cl K)) {V : ValuationSubring N} (hV : V ≠ ⊤) : coverBaseValuation N V ≠ ⊤ := by
  intro h; apply hV; rw [← comap_coverBaseValuation N V, h]; ext z; exact ⟨fun _ => trivial, fun _ => trivial⟩

section
variable {p : ℕ} (et : GK K →* (PadicAlgCl l)ˣ) (N : Subfield (Cl K)) (hk : ClosureConstantField (K := K) p ≤ N)
  (hNs : ∀ s : GK K, ∀ z ∈ N, s z ∈ N)
  (hb2 : ∀ w w' : ValuationSubring (Cl K), w ≠ ⊤ → w' ≠ ⊤ →
    w.comap (algebraMap N (Cl K)) = w'.comap (algebraMap N (Cl K)) → valuationCharacterIndex p et w = valuationCharacterIndex p et w')

def coverPlaceIndex (P : letI := SubfieldInclusionAlgebra hk; B.HPlace (ClosureConstantField (K := K) p) N) : (PadicAlgCl l)ˣ :=
  valuationCharacterIndex p et (coverBaseValuation N P.1)

include hb2 in
theorem coverPlaceIndex_eq_of_over (P : letI := SubfieldInclusionAlgebra hk; B.HPlace (ClosureConstantField (K := K) p) N)
    (w : ValuationSubring (Cl K)) (hw : w ≠ ⊤) (hwP : w.comap (algebraMap N (Cl K)) = P.1) :
    valuationCharacterIndex p et w = coverPlaceIndex et N hk P :=
  hb2 w _ hw (coverBaseValuation_ne_top N P.2.2) (by rw [hwP, comap_coverBaseValuation])

include hb2 in
theorem coverPlaceIndex_push (s : GK K) (P : letI := SubfieldInclusionAlgebra hk; B.HPlace (ClosureConstantField (K := K) p) N) :
    letI := SubfieldInclusionAlgebra hk
    coverPlaceIndex et N hk (B.HPlace.push (stableSubfieldAut N hk hNs s) P) =
      valuationCharacterIndex p et (act s (coverBaseValuation N P.1)) := by
  letI := SubfieldInclusionAlgebra hk
  have hw := coverBaseValuation_ne_top N P.2.2
  exact (coverPlaceIndex_eq_of_over et N hk hb2 _ _ (act_valuationSubring_ne_top s hw)
    (push_place_eq_comap_act N hk hNs s P _ (comap_coverBaseValuation N P.1))).symm

end

end FunctionFieldLFunctionRoots
end G
end PadicSections
