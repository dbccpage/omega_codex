import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.AdelicLevelFunctions

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.CornerCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke

theorem inv_row {m : ℕ} (N c d : ℤ) (i : Fin m) (R R' : Matrix (Fin m) (Fin m) ℤ) (h : R * R' = 1)
    (hcd : N ∣ c * d - 1) (hr : ∀ b, N ∣ (R - c • (1 : Matrix (Fin m) (Fin m) ℤ)) i b) (b : Fin m) :
    N ∣ (R' - d • (1 : Matrix (Fin m) (Fin m) ℤ)) i b := by
  have h1 : N ∣ ((R - c • (1 : Matrix (Fin m) (Fin m) ℤ)) * R') i b := by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum (fun x _ => Dvd.dvd.mul_right (hr x) _)
  rw [Matrix.sub_mul, h, Matrix.smul_mul, Matrix.one_mul] at h1
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
  obtain ⟨u, hu⟩ := h1
  obtain ⟨w, hw⟩ := hcd
  refine ⟨-(w * R' i b) - d * u, ?_⟩
  have e1 : (1 : Matrix (Fin m) (Fin m) ℤ) i b = N * u + c * R' i b := by linarith
  have e2 : c * d = N * w + 1 := by linarith
  rw [e1]
  linear_combination (-(R' i b)) * e2

def cm (k : ℕ) (a b N c : ℤ) : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ :=
  Matrix.reindex (finSumFinEquiv (m := k) (n := 2)) (finSumFinEquiv (m := k) (n := 2))
    (Matrix.fromBlocks 1 0 0 !![a, -b; N, c])

theorem cm_det (k : ℕ) (a b N c : ℤ) (h : a * c + b * N = 1) : (cm k a b N c).det = 1 := by
  unfold cm
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_fin_two_of]
  linarith

theorem last_eq (k : ℕ) : (Fin.last (k + 1) : Fin (k + 1 + 1)) = finSumFinEquiv (m := k) (n := 2) (Sum.inr 1) := by
  apply Fin.ext
  simp [finSumFinEquiv]

theorem cm_row (k : ℕ) (a b N c : ℤ) (y : Fin (k + 1 + 1)) :
    N ∣ (cm k a b N c - c • (1 : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ)) (Fin.last (k + 1)) y := by
  obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := k) (n := 2)).surjective y
  rw [last_eq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, cm, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases x with x | x
  · simp
  · fin_cases x <;> simp

theorem main : St_cor := by
  intro n N c hn hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, b, hab⟩ := hc
  let σ : SpecialLinearGroup (Fin (k + 1 + 1)) ℤ := ⟨cm k a b N c, cm_det k a b N c hab⟩
  have hcd : (N : ℤ) ∣ c * a - 1 := ⟨-b, by linarith⟩
  have hr : ∀ y, (N : ℤ) ∣ (σ.val - c • (1 : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ)) (Fin.last (k + 1)) y :=
    fun y => cm_row k a b N c y
  refine ⟨σ, a, hcd, hr, fun y => inv_row N c a _ σ.val (σ⁻¹).val ?_ hcd hr y⟩
  exact congrArg Subtype.val (mul_inv_cancel σ)

end GeneralLinearForms.Proofs₂.CornerCharacter
