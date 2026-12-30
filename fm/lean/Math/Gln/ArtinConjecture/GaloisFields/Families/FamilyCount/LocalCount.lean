import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.ProductCount
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.TwistedRepresentation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount

theorem locCount : ArtinGalois.AutomorphicHeckeAnalysis.LocCountP := by
  intro e1 x n hn
  obtain ⟨c, C, hc, hC, -, h2⟩ := e1 n hn x
  refine ⟨C, fun e m σ hσ hsep => ?_⟩
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif x.v
  choose hell ω hω using hσ
  have hroot : ∀ i, ∃ r : ℂˣ, r ^ n = (ω i ϖ)⁻¹ := fun i => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (((ω i ϖ)⁻¹ : ℂˣ) : ℂ) (by omega : 0 < n)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hz
      exact (Units.ne_zero _) hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩
  choose r hr using hroot
  let χ : Fin m → x.Kˣ →* ℂˣ := fun i => unrChar (r i)⁻¹
  let τ : Fin m → LocalCorrespondence.Irr x n := fun i => twist (σ i) (χ i) (unrChar_unr _)
  apply h2 e ϖ 1 m τ (fun i => ω i * χ i ^ n) hϖ
  · intro i
    refine ⟨twist_ell _ _ _ (hell i), twist_cc _ _ _ (hω i), ?_⟩
    show ω i ϖ * (unrChar (x := x) (r i)⁻¹ ϖ) ^ n = 1
    rw [unrChar_unif _ hϖ, inv_inv, hr i, mul_inv_cancel]
  · intro i j hij
    apply hsep i j
    exact unrTw_trans ⟨χ i, unrChar_unr _, twist_isTw _ _ _⟩
      (unrTw_trans (unrTw_of_iso hij) (unrTw_symm ⟨χ j, unrChar_unr _, twist_isTw _ _ _⟩))

end ArtinGaloisProofs.FamilyCount
