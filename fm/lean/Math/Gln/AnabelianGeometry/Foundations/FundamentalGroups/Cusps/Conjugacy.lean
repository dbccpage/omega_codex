import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Cusps.InertiaStatements

noncomputable section

namespace PadicSections
namespace G
namespace ConjugatePlacesOfClosure

theorem powMem {C : Type} [Field C] (W : ValuationSubring C) (z : C) {m : ℕ} (hm : m ≠ 0) :
    z ^ m ∈ W ↔ z ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff hm

theorem conj {K : Type} [Field K] (F : IntermediateField K (AlgebraicClosure K))
    (w₁ w₂ : ValuationSubring (AlgebraicClosure K))
    (h : w₁.comap (algebraMap F (AlgebraicClosure K)) = w₂.comap (algebraMap F (AlgebraicClosure K))) :
    ∃ σ : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure K, ∀ x, σ x ∈ w₁ ↔ x ∈ w₂ := by
  let E := separableClosure F (AlgebraicClosure K)
  have hc : (w₁.comap (algebraMap E (AlgebraicClosure K))).comap (algebraMap F E) =
      (w₂.comap (algebraMap E (AlgebraicClosure K))).comap (algebraMap F E) := by
    ext y
    exact SetLike.ext_iff.1 h y
  obtain ⟨ρ, hρ⟩ := ValConjTrans.trans (M := F) (K := E) _ _ hc
  let σ : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure K := ρ.liftNormal (AlgebraicClosure K)
  refine ⟨σ, fun x => ?_⟩
  obtain ⟨q, hq⟩ := ExpChar.exists E
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem E q x
  have hm : q ^ n ≠ 0 := pow_ne_zero _ (expChar_pos E q).ne'
  have h1 : σ (algebraMap E (AlgebraicClosure K) y) = algebraMap E (AlgebraicClosure K) (ρ y) :=
    AlgEquiv.liftNormal_commutes ρ (AlgebraicClosure K) y
  rw [← powMem w₁ _ hm, ← map_pow, ← hy, h1, ← powMem w₂ _ hm, ← hy]
  exact hρ y

end ConjugatePlacesOfClosure

namespace AffineCurveCorrespondences

theorem placesOverPlaceConjugate_holds : PadicSections.G.AffineCurveCorrespondences.PlacesOverPlaceConjugate := by
  intro p l _ _ _ ka K _ _ _ _ _ _
  intro F w₁ w₂ _ hw
  obtain ⟨σ, hσ⟩ := ConjugatePlacesOfClosure.conj F w₁ w₂ hw
  refine ⟨σ.symm.restrictScalars K, ?_, ?_⟩
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.symm.commutes ⟨x, hx⟩
  · ext x
    exact hσ x

end AffineCurveCorrespondences
end G
end PadicSections
