import Mathlib

namespace PadicSections
namespace G

theorem isIntegral_adjoin_iff_forall_valuationSubring₂ {K F : Type} [Field K] [Field F] [Algebra K F] (x z : F) :
    IsIntegral (Algebra.adjoin K ({x} : Set F)) z ↔
      ∀ V : ValuationSubring F, (∀ c : K, algebraMap K F c ∈ V) → x ∈ V → z ∈ V := by
  classical
  have h := iInf_valuationSubring_superset (K := F) (s := Set.range (algebraMap K F) ∪ {x})
  have hc : Subring.closure (Set.range (algebraMap K F) ∪ {x}) =
      (Algebra.adjoin K ({x} : Set F)).toSubring := (Algebra.adjoin_eq_ring_closure (R := K) ({x} : Set F)).symm
  rw [hc] at h
  have hz : z ∈ (⨅ V : {V : ValuationSubring F // Set.range (algebraMap K F) ∪ {x} ⊆ V.toSubring},
      V.1.toSubring) ↔ IsIntegral (Algebra.adjoin K ({x} : Set F)) z := by
    rw [h]; exact Iff.rfl
  rw [← hz, Subring.mem_iInf]
  constructor
  · intro H V hK hx
    exact H ⟨V, by
      rintro _ (⟨c, rfl⟩ | hy)
      · exact hK c
      · rw [Set.mem_singleton_iff.1 hy]; exact hx⟩
  · rintro H ⟨V, hV⟩
    exact H V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))

end G
end PadicSections
