import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.ComplexStructures.PolynomialInterpolation

open Complex Matrix

namespace MumfordTateTateForms

theorem entrySumNorm_diagonal {S : Type} [NormedCommRing S] {N : ℕ} (v : Fin N → S) :
    nm (diagonal v) = ∑ a, ‖v a‖ := by
  unfold nm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [diagonal_apply, Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem entrySumNorm_le_of_entry_le {S : Type} [NormedCommRing S] {N : ℕ} {U : Mat S N} {B : ℝ}
    (h : ∀ i j, ‖U i j‖ ≤ B) : nm U ≤ N * N * B := by
  calc nm U ≤ ∑ _i : Fin N, ∑ _j : Fin N, B :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = N * N * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring

theorem entrySumNorm_diagonal_le {S : Type} [NormedCommRing S] {N : ℕ} {v : Fin N → S} {B : ℝ}
    (h : ∀ a, ‖v a‖ ≤ B) : nm (diagonal v) ≤ N * B := by
  rw [entrySumNorm_diagonal]
  calc ∑ a, ‖v a‖ ≤ ∑ _a : Fin N, B := Finset.sum_le_sum fun a _ => h a
    _ = N * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem entrySumNorm_neg {S : Type} [NormedCommRing S] {a b : Type} [Fintype a] [Fintype b]
    (X : Matrix a b S) : nm (-X) = nm X := by
  simp [nm, norm_neg]

theorem hermitian_unitary_diagonalization {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {A : Mat 𝕜 N} (hA : A.IsHermitian) :
    ∃ U : Mat 𝕜 N, ∃ ν : Fin N → ℝ, U * star U = 1 ∧ star U * U = 1 ∧
      A = U * diagonal (fun a => (ν a : 𝕜)) * star U ∧ ∀ i j, ‖U i j‖ ≤ 1 := by
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues,
    Matrix.mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2,
    Matrix.mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.2, ?_,
    entry_norm_bound_of_unitary hA.eigenvectorUnitary.2⟩
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem real_symmetric_orthogonal_diagonalization {N : ℕ} {A : Mat ℝ N} (hA : A.IsHermitian) :
    ∃ U : Mat ℝ N, ∃ d : Fin N → ℝ, U * star U = 1 ∧ star U * U = 1 ∧
      A = U * diagonal d * star U ∧ ∀ i j, ‖U i j‖ ≤ 1 := by
  obtain ⟨U, ν, h1, h2, h3, h4⟩ := hermitian_unitary_diagonalization hA
  exact ⟨U, _, h1, h2, h3, h4⟩

theorem norm_star_entry_le_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ} {U : Mat 𝕜 N} (h : ∀ i j, ‖U i j‖ ≤ 1)
    (i j : Fin N) : ‖(star U) i j‖ ≤ 1 := by
  rw [Matrix.star_apply, norm_star]
  exact h j i

theorem skew_unitary_diagonalization {N : ℕ} {K : Mat ℝ N} (hK : ∀ i j, K j i = -K i j) :
    ∃ U : Mat ℂ N, ∃ μ : Fin N → ℝ, U * star U = 1 ∧ star U * U = 1 ∧
      cx K = U * diagonal (fun a => I * (μ a : ℂ)) * star U ∧ ∀ i j, ‖U i j‖ ≤ 1 := by
  have hA : (I • cx K).IsHermitian := by
    show (I • cx K)ᴴ = I • cx K
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, cx, Matrix.map_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, hK i j, Complex.ofReal_neg, map_neg]
    ring
  obtain ⟨U, ν, h1, h2, h3, h4⟩ := hermitian_unitary_diagonalization hA
  refine ⟨U, fun a => -ν a, h1, h2, ?_, h4⟩
  have e : cx K = (-I) • (I • cx K) := by
    rw [smul_smul]
    simp
  rw [e, h3, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  congr 2
  congr 1
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg, RCLike.ofReal_eq_complex_ofReal]
  ring

end MumfordTateTateForms
