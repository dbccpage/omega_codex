import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationIsomorphism.ReductionOfRationalFunctions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationIsomorphism.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugatePlaces.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem exists_deck_reducing_to {k₁ k₂ : Type} [Field k₁] [Field k₂] {n l : ℕ} {a : Fin n → Option k₁}
    {b : Fin n → Option k₂} {O : ValuationSubring k₁} {pt : O →+* k₂}
    {W : ValuationSubring (MarkedLineTower l a)} {r : W →+* MarkedLineTower l b}
    (ht : ∃ h : tM l a ∈ W, r ⟨_, h⟩ = tM l b)
    (hc : ∀ (x : k₁) (h : x ∈ O) (h' : cM l a x ∈ W), r ⟨_, h'⟩ = cM l b (pt ⟨x, h⟩))
    (hcW : ∀ x : k₁, cM l a x ∈ W ↔ x ∈ O)
    (hker : ∀ x : W, r x = 0 ↔ x ∈ IsLocalRing.maximalIdeal W) (τ : MarkedLineGaloisGroup l b) :
    ∃ σ : MarkedLineGaloisGroup l a, IsDeckReduction W r σ τ := by
  have : Normal (RatFunc k₁) (MarkedLineTower l a) :=
    (twT_isGalois k₁ (RatFunc k₁) (AlgebraicClosure (RatFunc k₁)) l (ptS a)).to_normal
  let ι : MarkedLineTower l b →+* AlgebraicClosure (RatFunc k₂) := (MarkedLineTower l b).val.toRingHom
  have hι : Function.Injective ι := (MarkedLineTower l b).val.injective
  let π₁ : W →+* AlgebraicClosure (RatFunc k₂) := ι.comp ((τ.toRingEquiv.toRingHom).comp r)
  let π₂ : W →+* AlgebraicClosure (RatFunc k₂) := ι.comp r
  have hloc : ∀ (f : MarkedLineTower l b →+* AlgebraicClosure (RatFunc k₂)), Function.Injective f →
      IsLocalHom (f.comp r) := by
    intro f hf
    refine ⟨fun x hx => ?_⟩
    by_contra hnu
    have h0 : r x = 0 := (hker x).2 ((IsLocalRing.mem_maximalIdeal _).2 hnu)
    have : (f.comp r) x = 0 := by simp [h0]
    exact hx.ne_zero this
  have hl1 : IsLocalHom π₁ := by
    have := hloc (ι.comp τ.toRingEquiv.toRingHom) (hι.comp τ.injective)
    exact this
  have hl2 : IsLocalHom π₂ := hloc ι hι
  obtain ⟨σ, -, hσ⟩ := placesConjugateInNormalExtension_holds (RatFunc k₁) (MarkedLineTower l a) (AlgebraicClosure (RatFunc k₂)) W W π₁ π₂
    hl1 hl2 (fun _ => Iff.rfl) (by
      intro x h₁ h₂
      obtain ⟨z, hz⟩ := exists_reduction_eq_algebraMap_ratFunc ht hc hcW hker x h₁
      change ι (τ (r ⟨_, h₁⟩)) = ι (r ⟨_, h₂⟩)
      rw [hz, AlgEquiv.commutes])
  refine ⟨σ, fun x hx h' => hι ?_⟩
  exact hσ x hx h'

end HR
end G
end PadicSections
