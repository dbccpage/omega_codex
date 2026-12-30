import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.GeometricHypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.Lemmas
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SubdivisionArgument
open Matrix
open scoped ComplexOrder

variable {n : ℕ}

theorem herm_inv {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) : (A⁻¹)ᴴ = A⁻¹ := by
  rw [conjTranspose_nonsing_inv, hA.1.eq]

theorem star_inv_dot (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (w v : Fin n → ℂ) :
    star (A⁻¹ *ᵥ w) ⬝ᵥ v = star w ⬝ᵥ A⁻¹ *ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, herm_inv hA]

theorem inv_mulVec_cancel (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (x : Fin n → ℂ) :
    A *ᵥ (A⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA.det_pos.ne'), one_mulVec]

theorem inv_mulVec_cancel' (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (x : Fin n → ℂ) :
    A⁻¹ *ᵥ (A *ᵥ x) = x := by
  rw [mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA.det_pos.ne'), one_mulVec]

theorem re_dot_swap (x w : Fin n → ℂ) : (star w ⬝ᵥ x).re = (star x ⬝ᵥ w).re := by
  have : star w ⬝ᵥ x = star (star x ⬝ᵥ w) := by
    rw [star_dotProduct]
  rw [this]
  simp

theorem var_ineq (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (x w : Fin n → ℂ) :
    2 * (star x ⬝ᵥ w).re - (star x ⬝ᵥ A *ᵥ x).re ≤ (star w ⬝ᵥ A⁻¹ *ᵥ w).re := by
  have h0 := hA.posSemidef.re_dotProduct_nonneg (x - A⁻¹ *ᵥ w)
  have e1 : A *ᵥ (x - A⁻¹ *ᵥ w) = A *ᵥ x - w := by rw [mulVec_sub, inv_mulVec_cancel A hA]
  have e2 : star (A⁻¹ *ᵥ w) ⬝ᵥ (A *ᵥ x) = star w ⬝ᵥ x := by
    rw [star_inv_dot A hA, inv_mulVec_cancel' A hA]
  have e3 : star (A⁻¹ *ᵥ w) ⬝ᵥ w = star w ⬝ᵥ A⁻¹ *ᵥ w := star_inv_dot A hA w w
  rw [e1, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, e2, e3] at h0
  have h1 := re_dot_swap x w
  simp only [RCLike.re_to_complex, Complex.sub_re] at h0
  linarith

theorem inv_anti (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (hB : B.PosDef) (c : ℝ) (hc : 0 < c)
    (h : ∀ x, (star x ⬝ᵥ A *ᵥ x).re ≤ c * (star x ⬝ᵥ B *ᵥ x).re) (w : Fin n → ℂ) :
    (star w ⬝ᵥ B⁻¹ *ᵥ w).re ≤ c * (star w ⬝ᵥ A⁻¹ *ᵥ w).re := by
  set Q := (star w ⬝ᵥ B⁻¹ *ᵥ w).re
  have hv := var_ineq A hA (((c⁻¹ : ℝ) : ℂ) • (B⁻¹ *ᵥ w)) w
  have hx := h (((c⁻¹ : ℝ) : ℂ) • (B⁻¹ *ᵥ w))
  have s1 : star (((c⁻¹ : ℝ) : ℂ) • (B⁻¹ *ᵥ w)) = ((c⁻¹ : ℝ) : ℂ) • star (B⁻¹ *ᵥ w) := by
    rw [star_smul]; simp
  have e1 : (star (((c⁻¹ : ℝ) : ℂ) • (B⁻¹ *ᵥ w)) ⬝ᵥ w).re = c⁻¹ * Q := by
    rw [s1, smul_dotProduct, star_inv_dot B hB, smul_eq_mul, Complex.re_ofReal_mul]
  have e2 : (star (((c⁻¹ : ℝ) : ℂ) • (B⁻¹ *ᵥ w)) ⬝ᵥ B *ᵥ (((c⁻¹ : ℝ) : ℂ) • (B⁻¹ *ᵥ w))).re = c⁻¹ * c⁻¹ * Q := by
    rw [s1, mulVec_smul, inv_mulVec_cancel B hB, smul_dotProduct, dotProduct_smul, star_inv_dot B hB,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [e1] at hv
  rw [e2] at hx
  have hc1 : c * (c⁻¹ * c⁻¹ * Q) = c⁻¹ * Q := by field_simp
  have : c⁻¹ * Q ≤ (star w ⬝ᵥ A⁻¹ *ᵥ w).re := by nlinarith
  have hc2 : Q = c * (c⁻¹ * Q) := by field_simp
  rw [hc2]
  exact mul_le_mul_of_nonneg_left this hc.le


theorem conj_form (F M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star x ⬝ᵥ (F * M * Fᴴ) *ᵥ x = star (Fᴴ *ᵥ x) ⬝ᵥ M *ᵥ (Fᴴ *ᵥ x) := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]

theorem det_mono (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (h : ∀ x, (star x ⬝ᵥ A *ᵥ x).re ≤ (star x ⬝ᵥ B *ᵥ x).re) : A.det.re ≤ B.det.re := by
  obtain ⟨F, hF, hFu, hFd⟩ := ArtinGaloisProofs.z4mahler.exists_factor hB
  have hFh : IsUnit Fᴴ.det := by rw [det_conjTranspose]; exact hFu.star
  have h1 : Fᴴ * F * B = 1 := by
    rw [← hF]; exact nonsing_inv_mul B (isUnit_iff_ne_zero.2 hB.det_pos.ne')
  have e : Fᴴ⁻¹ * Fᴴ = 1 := nonsing_inv_mul _ hFh
  have h2 : F * B * Fᴴ = 1 := by
    calc F * B * Fᴴ = (Fᴴ⁻¹ * Fᴴ) * (F * B * Fᴴ) := by rw [e, one_mul]
      _ = Fᴴ⁻¹ * (Fᴴ * F * B) * Fᴴ := by simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, e]
  have hCh : (F * A * Fᴴ).IsHermitian := by
    simp [IsHermitian, conjTranspose_mul, hA.1.eq, mul_assoc]
  have hform : ∀ x, (star x ⬝ᵥ (F * A * Fᴴ) *ᵥ x).re ≤ (star x ⬝ᵥ x).re := fun x => by
    have hx := h (Fᴴ *ᵥ x)
    rw [conj_form]
    have eB := conj_form F B x
    rw [h2, one_mulVec] at eB
    rw [← eB] at hx
    exact hx
  have hpsd : ∀ x, 0 ≤ (star x ⬝ᵥ (F * A * Fᴴ) *ᵥ x).re := fun x => by
    rw [conj_form]; exact hA.posSemidef.re_dotProduct_nonneg _
  have hev : ∀ i, 0 ≤ hCh.eigenvalues i ∧ hCh.eigenvalues i ≤ 1 := fun i => by
    rw [hCh.eigenvalues_eq i]
    have hv1 : (star ⇑(hCh.eigenvectorBasis i) ⬝ᵥ ⇑(hCh.eigenvectorBasis i)).re = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hCh.eigenvectorBasis.orthonormal.1 i]
      simp
    exact ⟨hpsd _, (hform _).trans hv1.le⟩
  have hdC : (F * A * Fᴴ).det = ((∏ i, hCh.eigenvalues i : ℝ) : ℂ) := by
    rw [hCh.det_eq_prod_eigenvalues]; push_cast; rfl
  have hle : (∏ i, hCh.eigenvalues i) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hev i).1) fun i _ => (hev i).2
  have hnn : 0 ≤ (∏ i, hCh.eigenvalues i) := Finset.prod_nonneg fun i _ => (hev i).1
  have hB0 := hB.det_pos
  have hBre : B.det = (B.det.re : ℂ) := by
    apply Complex.ext <;> simp [((Complex.pos_iff.1 hB0).2).symm]
  have hAC : A.det = (F * A * Fᴴ).det * B.det := by
    have hB1 : B.det * B.det⁻¹ = 1 := mul_inv_cancel₀ hB0.ne'
    rw [det_mul, det_mul, det_conjTranspose]
    have : F.det * star F.det = B.det⁻¹ := by
      rw [← hFd]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc A.det = A.det * (B.det⁻¹ * B.det) := by rw [inv_mul_cancel₀ hB0.ne', mul_one]
      _ = F.det * A.det * star F.det * B.det := by rw [← this]; ring
  rw [hAC, hdC, hBre, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  have hBpos : 0 < B.det.re := (Complex.pos_iff.1 hB0).1
  nlinarith

end ArtinGaloisProofs.SubdivisionArgument
