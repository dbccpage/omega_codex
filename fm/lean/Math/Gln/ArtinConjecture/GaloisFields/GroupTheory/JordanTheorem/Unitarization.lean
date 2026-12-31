import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.UnitaryGroup

set_option autoImplicit false
open Matrix
open scoped MatrixOrder ComplexOrder

namespace ArtinGaloisProofs.e_jordan

theorem exists_conj_mem_unitary_of_finite (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)) (hG : Finite G) :
    ∃ X : GL (Fin n) ℂ, ∀ g ∈ G,
      ((X * g * X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
        unitary (Matrix (Fin n) (Fin n) ℂ) := by
  classical
  have := Fintype.ofFinite G
  let f : G → Matrix (Fin n) (Fin n) ℂ := fun h => ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  let M : Matrix (Fin n) (Fin n) ℂ := ∑ h : G, (f h)ᴴ * f h
  have hMpd : M.PosDef := by
    apply Matrix.posDef_sum Finset.univ_nonempty
    intro h _
    apply Matrix.PosDef.conjTranspose_mul_self
    exact Matrix.mulVec_injective_iff_isUnit.2 (Units.isUnit _)
  have hinv : ∀ g ∈ G, star (g : Matrix (Fin n) (Fin n) ℂ) * M * g = M := by
    intro g hg
    simp only [M, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : G)) _ _ ?_
    intro h
    simp only [f, Equiv.coe_mulRight, Subgroup.coe_mul, Units.val_mul, conjTranspose_mul,
      star_eq_conjTranspose, Matrix.mul_assoc]
  obtain ⟨Y, hY, -, hYY⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hMpd.posSemidef.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hMpd.posSemidef.nonneg)
  have hYu : IsUnit Y := by
    have : IsUnit (Y * Y) := hYY ▸ hMpd.isUnit
    exact isUnit_of_mul_isUnit_left this
  refine ⟨hYu.unit, fun g hg => ?_⟩
  have hYs : star Y = Y := hY.star_eq
  set Yi : Matrix (Fin n) (Fin n) ℂ := ((hYu.unit⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) with hYi
  have h1 : Y * Yi = 1 := by
    have := Units.mul_inv hYu.unit
    simpa [hYi] using this
  have h2 : ((hYu.unit * g * hYu.unit⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = Y * g * Yi := by
    simp [hYi]
  rw [h2]
  show _ ∈ Matrix.unitaryGroup (Fin n) ℂ
  rw [Matrix.mem_unitaryGroup_iff']
  calc star (Y * (g : Matrix (Fin n) (Fin n) ℂ) * Yi) * (Y * g * Yi)
      = star Yi * (star (g : Matrix (Fin n) (Fin n) ℂ) * (Y * Y) * g) * Yi := by
        simp only [star_mul, hYs, Matrix.mul_assoc]
    _ = star Yi * star Y := by rw [hYY, hinv g hg, ← hYY, hYs, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = 1 := by rw [← star_mul, h1, star_one]

end ArtinGaloisProofs.e_jordan
