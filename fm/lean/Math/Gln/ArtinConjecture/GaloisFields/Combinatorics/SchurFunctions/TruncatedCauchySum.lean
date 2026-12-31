import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.CauchyIdentity
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.LittlewoodSum
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
namespace ArtinGaloisProofs.TruncatedCauchyIdentity
open SymplecticTransfer WhittakerFunctionals RankinSelbergTheory CMBaseChange

theorem trunc {m : ℕ} (x y : Fin (m + 1) → ℂ) (h : ∀ i j, ‖x i * y j‖ < 1) :
    HasSum (fun l : ArtinGaloisProofs.LittlewoodSchurIdentity.PaddedPartition m =>
        JT (ArtinGaloisProofs.LittlewoodSchurIdentity.toD l).1 x * JT (ArtinGaloisProofs.LittlewoodSchurIdentity.toD l).1 y)
      ((1 - (∏ i, x i) * ∏ i, y i) * (∏ i, ∏ j, (1 - x i * y j))⁻¹) := by
  have ht := cauchy_all x h
  have hb : Summable ((fun μ : Dom (m + 1) => JT μ.1 x * JT μ.1 y) ∘ dominantExtendZero) :=
    ht.summable.comp_injective ArtinGaloisProofs.LittlewoodSchurIdentity.extendDominant_injective
  have ha : HasSum ((fun μ : Dom (m + 1) => JT μ.1 x * JT μ.1 y) ∘ shiftD)
      (((∏ i, x i) * ∏ i, y i) * (∏ i, ∏ j, (1 - x i * y j))⁻¹) :=
    hs_congr (ht.mul_left ((∏ i, x i) * ∏ i, y i)) (fun μ => by
      change JT (fun i => μ.1 i + 1) x * JT (fun i => μ.1 i + 1) y = _
      rw [jacobiTrudi_add_one, jacobiTrudi_add_one]; ring) rfl
  have e := (split_sum _ ha hb.hasSum).unique ht
  have hb2 : HasSum ((fun μ : Dom (m + 1) => JT μ.1 x * JT μ.1 y) ∘ dominantExtendZero)
      ((1 - (∏ i, x i) * ∏ i, y i) * (∏ i, ∏ j, (1 - x i * y j))⁻¹) := by
    convert hb.hasSum using 1
    linear_combination (-1 : ℂ) * e
  rw [← (Equiv.ofBijective _ ArtinGaloisProofs.LittlewoodSchurIdentity.ofDominant_bijective).hasSum_iff]
  refine hs_congr hb2 (fun ν => ?_) rfl
  simp only [Function.comp, Equiv.ofBijective_apply, ArtinGaloisProofs.LittlewoodSchurIdentity.toDominant_ofDominant]

end ArtinGaloisProofs.TruncatedCauchyIdentity
