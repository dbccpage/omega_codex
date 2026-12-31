import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.DerivativesUnderIntegral
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrbitDecay.Hilbert90
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrbitDecay.NormComparison
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ArtinGaloisProofs.AverageDecay
open ArtinGaloisProofs.DerivativeWordDecay (ComplexMatrixSpace₂ GLs OrthogonalGroupIntegral contDiffOn_Gf isOpen_GL borelSpace_realOrthogonalGroup orthogonalGroup_compactSpace orthogonalToComplexMatrix clmOf)
open ArtinGaloisProofs.UnitaryAverageTestFunction (uBorel u_compact u_det)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

abbrev ComplexUnitaryGroup (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ

def lr (A A' B B' : ComplexMatrixSpace₂ N) (h1 : A' * A = 1) (h2 : A * A' = 1) (h3 : B * B' = 1) (h4 : B' * B = 1) :
    ComplexMatrixSpace₂ N ≃L[ℝ] ComplexMatrixSpace₂ N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M => A * M * B
      invFun := fun M => A' * M * B'
      map_add' := fun M M' => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M => by simp
      left_inv := fun M => by
        simp only [Matrix.mul_assoc]
        rw [h3, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
      right_inv := fun M => by
        simp only [Matrix.mul_assoc]
        rw [h4, Matrix.mul_one, ← Matrix.mul_assoc, h2, Matrix.one_mul] }

theorem lr_apply (A A' B B' : ComplexMatrixSpace₂ N) (h1 : A' * A = 1) (h2 : A * A' = 1) (h3 : B * B' = 1) (h4 : B' * B = 1)
    (M : ComplexMatrixSpace₂ N) : lr A A' B B' h1 h2 h3 h4 M = A * M * B := rfl

theorem unitary_star_mul_self (k : ComplexUnitaryGroup N) : star (k : ComplexMatrixSpace₂ N) * (k : ComplexMatrixSpace₂ N) = 1 := Matrix.mem_unitaryGroup_iff'.1 k.2
theorem u_ss' (k : ComplexUnitaryGroup N) : (k : ComplexMatrixSpace₂ N) * star (k : ComplexMatrixSpace₂ N) = 1 := Matrix.mem_unitaryGroup_iff.1 k.2

def UnitaryRightMulEquiv (k : ComplexUnitaryGroup N) : ComplexMatrixSpace₂ N ≃L[ℝ] ComplexMatrixSpace₂ N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M => M * (k : ComplexMatrixSpace₂ N)
      invFun := fun M => M * star (k : ComplexMatrixSpace₂ N)
      map_add' := fun M M' => by simp [Matrix.add_mul]
      map_smul' := fun r M => by simp
      left_inv := fun M => by
        simp only [Matrix.mul_assoc]
        rw [u_ss' k, Matrix.mul_one]
      right_inv := fun M => by
        simp only [Matrix.mul_assoc]
        rw [unitary_star_mul_self k, Matrix.mul_one] }

theorem Rk_apply (k : ComplexUnitaryGroup N) (M : ComplexMatrixSpace₂ N) : UnitaryRightMulEquiv k M = M * k := rfl

def toContinuousLinearEquivOfFinite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : E ≃ₗ[ℝ] E) :
    E ≃L[ℝ] E :=
  f.toContinuousLinearEquiv

def UnitaryConjugationEquiv (k : ComplexUnitaryGroup N) := toContinuousLinearEquivOfFinite (E := ComplexMatrixSpace₂ N) (lr (star (k : ComplexMatrixSpace₂ N)) (k : ComplexMatrixSpace₂ N) (k : ComplexMatrixSpace₂ N) (star (k : ComplexMatrixSpace₂ N))
  (u_ss' k) (unitary_star_mul_self k) (u_ss' k) (unitary_star_mul_self k)).toLinearEquiv

theorem unitaryConj_apply (k : ComplexUnitaryGroup N) (Y : ComplexMatrixSpace₂ N) : UnitaryConjugationEquiv k Y = star (k : ComplexMatrixSpace₂ N) * Y * k := rfl

theorem Rk_cont : Continuous fun k : ComplexUnitaryGroup N => ((UnitaryRightMulEquiv k : ComplexMatrixSpace₂ N ≃L[ℝ] ComplexMatrixSpace₂ N) : ComplexMatrixSpace₂ N →L[ℝ] ComplexMatrixSpace₂ N) :=
  continuous_clm_apply.2 fun M => by
    show Continuous fun k : ComplexUnitaryGroup N => M * (k : ComplexMatrixSpace₂ N)
    exact continuous_const.matrix_mul continuous_subtype_val


def TkL (k : ComplexUnitaryGroup N) := clmOf (E := ComplexMatrixSpace₂ N) (UnitaryConjugationEquiv k).toLinearEquiv.toLinearMap

theorem unitaryConjCLM_apply (k : ComplexUnitaryGroup N) (Y : ComplexMatrixSpace₂ N) : TkL k Y = star (k : ComplexMatrixSpace₂ N) * Y * k := rfl

theorem continuous_unitaryConjCLM : Continuous (TkL (N := N)) :=
  continuous_clm_apply.2 fun Y => by
    show Continuous fun k : ComplexUnitaryGroup N => star (k : ComplexMatrixSpace₂ N) * Y * (k : ComplexMatrixSpace₂ N)
    exact (continuous_subtype_val.star.matrix_mul continuous_const).matrix_mul continuous_subtype_val

theorem ki {μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)} {v Φ : ComplexMatrixSpace₂ N → ℂ} (hΦ : ArtinGalois.EllipticWhittakerLocal.PhiOf μ v Φ)
    {g : ComplexMatrixSpace₂ N} (hg : IsUnit g.det) {M : ComplexMatrixSpace₂ N} (hM : IsUnit M.det) :
    Φ (M⁻¹ * (g⁻¹ * g.map conj) * M.map conj) = OrthogonalGroupIntegral μ v g M := by
  have h := hΦ (g * M) (by rw [det_mul]; exact hg.mul hM)
  rw [Matrix.mul_inv_rev, Matrix.map_mul] at h
  unfold OrthogonalGroupIntegral
  simp only [orthogonalToComplexMatrix, Matrix.mul_assoc] at h ⊢
  rw [h]

theorem sk_unit (k : ComplexUnitaryGroup N) {s : ComplexMatrixSpace₂ N} (hs : s * s.map conj = 1) :
    ((k : ComplexMatrixSpace₂ N)⁻¹ * s * (k : ComplexMatrixSpace₂ N).map conj) * ((k : ComplexMatrixSpace₂ N)⁻¹ * s * (k : ComplexMatrixSpace₂ N).map conj).map conj = 1 := by
  have e1 : (k : ComplexMatrixSpace₂ N).map conj * ((k : ComplexMatrixSpace₂ N)⁻¹).map conj = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (u_det k)]; simp
  have e2 : ((k : ComplexMatrixSpace₂ N).map conj).map conj = k := by ext; simp
  rw [Matrix.map_mul, Matrix.map_mul, e2]
  calc (k : ComplexMatrixSpace₂ N)⁻¹ * s * (k : ComplexMatrixSpace₂ N).map conj * (((k : ComplexMatrixSpace₂ N)⁻¹).map conj * s.map conj * k)
      = (k : ComplexMatrixSpace₂ N)⁻¹ * s * ((k : ComplexMatrixSpace₂ N).map conj * ((k : ComplexMatrixSpace₂ N)⁻¹).map conj) * s.map conj * k := by
        simp only [Matrix.mul_assoc]
    _ = (k : ComplexMatrixSpace₂ N)⁻¹ * (s * s.map conj) * k := by rw [e1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by rw [hs, Matrix.mul_one, Matrix.nonsing_inv_mul _ (u_det k)]

theorem mnorm_pos (hN : 0 < N) {s : ComplexMatrixSpace₂ N} (hs : s * s.map conj = 1) : 0 < ArtinGalois.KA.entrywiseNorm s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    simp at hs
  obtain ⟨i0, j0, hij⟩ : ∃ i j, s i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hs0 (Matrix.ext fun i j => by simpa using h i j)
  have hle : ‖s i0 j0‖ ≤ ArtinGalois.KA.entrywiseNorm s := by
    unfold ArtinGalois.KA.entrywiseNorm
    exact (Finset.single_le_sum (f := fun j => ‖s i0 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j0)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖s i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i0))
  exact (norm_pos_iff.2 hij).trans_le hle

end ArtinGaloisProofs.AverageDecay
