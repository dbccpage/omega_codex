import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace K

open B

theorem SpanA_int {K L : Type} [Field K] [Field L] [Algebra K L] (τ : L) (f : L)
    (hf : ∀ P : HPlace K L, τ ∈ P.1 → f ∈ P.1) :
    IsIntegral (Algebra.adjoin K ({τ} : Set L)) f := by
  set s : Set L := insert τ (Set.range (algebraMap K L)) with hs
  have hmem : f ∈ (⨅ V : {V : ValuationSubring L // s ⊆ V.toSubring}, V.1.toSubring) := by
    refine Subring.mem_iInf.2 fun V => ?_
    by_cases hV : V.1 = ⊤
    · rw [hV]; trivial
    · exact hf ⟨V.1, fun c => V.2 (Set.mem_insert_of_mem _ ⟨c, rfl⟩), hV⟩
        (V.2 (Set.mem_insert _ _))
  rw [iInf_valuationSubring_superset] at hmem
  have hint : IsIntegral (Subring.closure s) f := hmem
  have hle : ∀ a ∈ Subring.closure s, a ∈ Algebra.adjoin K ({τ} : Set L) := by
    intro a ha
    refine (Subring.closure_le (t := (Algebra.adjoin K ({τ} : Set L)).toSubring)).2 ?_ ha
    rintro x (rfl | ⟨c, rfl⟩)
    · exact Algebra.self_mem_adjoin_singleton K x
    · exact (Algebra.adjoin K ({τ} : Set L)).algebraMap_mem c
  let φ : Subring.closure s →+* Algebra.adjoin K ({τ} : Set L) :=
    (algebraMap (Subring.closure s) L).codRestrict (Algebra.adjoin K ({τ} : Set L)).toSubring
      (fun a => hle a a.2)
  have := IsIntegral.map_of_comp_eq φ (RingHom.id L) (by ext; rfl) hint
  simpa using this

end K
end PadicSections
