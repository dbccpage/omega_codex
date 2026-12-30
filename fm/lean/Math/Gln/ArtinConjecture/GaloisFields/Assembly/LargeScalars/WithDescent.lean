import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LargeScalarsWithDescent
import Gln.ArtinConjecture.GaloisFields.Assembly.LargeScalars.Main

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.Lift
open ArtinSoluble.Main (Cond Data Middle MiddleAt FamilyTheorems)
noncomputable section

namespace ArtinGalois.LargeScalarFieldGivenDescent

theorem largeScalarsOfDescentScalarField_holds : ArtinGalois.LargeScalarFieldGivenDescent.LargeScalarsOfDescentScalarField := by
  unfold ArtinGalois.LargeScalarFieldGivenDescent.LargeScalarsOfDescentScalarField
  intro hD hL hL2 hI C hF h104 hM p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hι
  by_cases hex : ∃ (B : ArtinGalois.Fam.Base) (Δ : Data B), B.p = p ∧ Δ.d1 = d1 ∧ HEq Δ.d2 d2 ∧ HEq Δ.d3 d3 ∧ HEq Δ.d4 d4
  · obtain ⟨B₀, Δ₀, hp, k1, k2, k3, k4⟩ := hex
    subst hp
    obtain ⟨E₁, hfin₁, hlarge⟩ := hL hF B₀ d1 d2 d3 d4 d5 d6 d7 d8 d9 hι
    obtain ⟨E₂, hfin₂, hlarge2⟩ := hL2 hF h104 B₀ d1 d2 d3 d4 d5 d6 d7 d8 d9 hι
    have := hfin₁
    have := hfin₂
    have hfin : FiniteDimensional ℚ_[B₀.p] ↥(E₁ ⊔ E₂) := inferInstance
    refine ⟨E₁ ⊔ E₂, hfin, ?_⟩
    intro d10 S x₀ x₁ r₀ r₁ hE hAt d11 Q hQP auxDataAdmissible
    obtain ⟨B, Δ, hp, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ :=
      hD B₀.p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hι
    have hB : B = B₀ := ArtinGaloisProofs.BaseDataAssembly.base_eq B B₀ Δ Δ₀ hp (g1.trans k1.symm) (g2.trans k2.symm) (g3.trans k3.symm)
      (g4.trans k4.symm)
    subst hB
    subst g1
    cases eq_of_heq g2
    cases eq_of_heq g3
    cases eq_of_heq g4
    cases eq_of_heq g5
    cases eq_of_heq g6
    cases eq_of_heq g7
    cases eq_of_heq g8
    cases eq_of_heq g9
    cases eq_of_heq g10
    cases eq_of_heq g11
    exact hI B Δ hF h104 (hM B Δ hC) ⟨E₁ ⊔ E₂, hfin⟩
      (hlarge Δ rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl ⟨E₁ ⊔ E₂, hfin⟩ le_sup_left)
      (hlarge2 Δ rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl ⟨E₁ ⊔ E₂, hfin⟩ le_sup_right)
      S x₀ x₁ r₀ r₁ hE hAt Q hQP auxDataAdmissible
  · refine ⟨⊥, inferInstance, ?_⟩
    intro d10 S x₀ x₁ r₀ r₁ hE hAt d11 Q hQP auxDataAdmissible
    obtain ⟨B, Δ, hp, g1, g2, g3, g4, -⟩ := hD p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hι
    exact absurd ⟨B, Δ, hp, g1, g2, g3, g4⟩ hex

end ArtinGalois.LargeScalarFieldGivenDescent
