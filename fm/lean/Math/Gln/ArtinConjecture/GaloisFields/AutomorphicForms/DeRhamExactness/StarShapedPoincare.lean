import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.PoincareLemma
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.Operator ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.DeRhamExactness

theorem hY_smul_eq_affine_combination {n : ℕ} (y : UnitaryBaseChange.Sy.ιP n → ℝ) (t : ℝ) :
    UnitaryBaseChange.Sy.hY (t • y) = (1 - t) • (1 : Matrix (Fin n) (Fin n) ℂ) + t • UnitaryBaseChange.Sy.hY y := by
  simp only [UnitaryBaseChange.Sy.hY, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  rw [smul_add, sub_smul, one_smul, smul_comm t (2 : ℝ)]
  abel

theorem uset_star {n : ℕ} (y : UnitaryBaseChange.Sy.ιP n → ℝ) (hy : y ∈ UnitaryBaseChange.Sy.Uset n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • y ∈ UnitaryBaseChange.Sy.Uset n := by
  show (UnitaryBaseChange.Sy.hY (t • y)).PosDef
  rw [hY_smul_eq_affine_combination]
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0; simpa using PosDef.one
  · have h1 : (t • UnitaryBaseChange.Sy.hY y).PosDef := PosDef.smul hy h0
    have h2 : ((1 - t) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef :=
      PosSemidef.smul PosSemidef.one (sub_nonneg.2 ht.2)
    rw [add_comm]; exact h1.add_posSemidef h2

theorem poincareSymmetricSpaceChartStarShaped_holds : ArtinGalois.HarmonicFormComparison.PoincareSymmetricSpaceChartStarShaped := by
  intro N I _ _ y hy t ht i
  exact uset_star _ (hy i) t ht

end ArtinGaloisProofs.DeRhamExactness
