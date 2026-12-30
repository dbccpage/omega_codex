import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.RestrictionReduction

noncomputable section

namespace PadicSections.G
namespace GenBCResStab

open B GenBCGlue TowerBaseChangeRestriction

def TowerPlacesConjugateOverBase : Prop :=
  ∀ (p l n g : ℕ) (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] (Sb : Fin n → HPlace ka Lb),
    Hyp p l n g ka Lb Ab A' Sb →
    ∀ (L' A'' : Type) [Field L'] [Field A''] [Algebra A' L'] [Algebra L' A'']
      (S' : Fin n → HPlace A' L') (jL : Lb →+* L'), Cons g ka Lb Ab A' L' A'' Sb S' jL →
    ∀ j : twT ka Lb Ab l (Set.range Sb) →+* twT A' L' A'' l (Set.range S'),
      (∀ x : Lb, j (algebraMap Lb _ x) = algebraMap L' _ (jL x)) →
    ∀ i (W₁ W₂ : ValuationSubring (twT A' L' A'' l (Set.range S'))),
      twOverSet A' L' {S' i} _ W₁ → twOverSet A' L' {S' i} _ W₂ → W₁.comap j = W₂.comap j →
      ∃ ρ : towerGaloisGroup₂ A' L' A'' l (Set.range S'), (∀ a, ρ (j a) = j a) ∧ ∀ b, ρ b ∈ W₁ ↔ b ∈ W₂

theorem resStab_of (hO : TowerAutExtendsAlongBaseChange) (hC : TowerPlacesConjugateOverBase) : PlaceStabiliserExtends := by
  intro p l n g ka Lb Ab A' _ _ _ _ _ _ _ Sb hH L' A'' _ _ _ _ S' jL hCo j hj i W' hW' τ hτ
  obtain ⟨σ₀, hσ₀⟩ := hO p l n g ka Lb Ab A' Sb hH L' A'' S' jL hCo j hj τ
  let W₂ : ValuationSubring (twT A' L' A'' l (Set.range S')) := W'.1.comap σ₀.toRingEquiv.toRingHom
  have hmem : ∀ b, b ∈ W₂ ↔ σ₀ b ∈ W'.1 := fun b => Iff.rfl
  have hW₂ : twOverSet A' L' {S' i} _ W₂ := by
    obtain ⟨V, hV, hVe⟩ := hW'
    refine ⟨V, hV, ?_⟩
    rw [← hVe]
    ext x
    change σ₀ (algebraMap L' _ x) ∈ W'.1 ↔ algebraMap L' _ x ∈ W'.1
    rw [AlgEquiv.commutes]
  have hcj : W'.1.comap j = W₂.comap j := by
    ext a
    change j a ∈ W'.1 ↔ σ₀ (j a) ∈ W'.1
    rw [hσ₀]
    exact (hτ a).symm
  obtain ⟨ρ, hρj, hρ⟩ := hC p l n g ka Lb Ab A' Sb hH L' A'' S' jL hCo j hj i W'.1 W₂ hW' hW₂ hcj
  refine ⟨σ₀ * ρ⁻¹, fun b => ?_, fun a => ?_⟩
  · change σ₀ (ρ⁻¹ b) ∈ W'.1 ↔ b ∈ W'.1
    rw [← hmem, ← hρ, show ρ (ρ⁻¹ b) = b from AlgEquiv.apply_symm_apply ρ b]
  · change σ₀ (ρ⁻¹ (j a)) = j (τ a)
    have : ρ⁻¹ (j a) = j a := by
      conv_lhs => rw [← hρj a]
      exact AlgEquiv.symm_apply_apply ρ (j a)
    rw [this, hσ₀]

theorem genBCStepRes_of_conj (hO : TowerAutExtendsAlongBaseChange) (hC : TowerPlacesConjugateOverBase) : StepRes :=
  genBCStepRes_of hO (resStab_of hO hC)

end GenBCResStab
end PadicSections.G
