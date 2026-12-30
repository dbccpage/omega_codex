import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.ShellFunction
import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerUnipotentIntegral.UniformBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.AveragingOverUnits
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding ArtinGalois.ShellFunctionIntegrals
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralChangeOfVariables
variable {x : LF} {n : ℕ}

theorem C0_eq (t : x.K) : C0 (n := n) t = dg t * C0 1 := by
  ext i j
  simp only [C0, cm, dg, diagonal_mul, of_apply]
  by_cases hi : i.val = 0
  · by_cases hj : j.val + 1 = n
    · simp [hi, hj]
    · have : ¬ (i.val = j.val + 1) := by omega
      simp [hi, hj, this]
  · simp [hi]

theorem det_C0 (hn : 1 ≤ n) (t : x.K) : ‖(C0 (n := n) t).det‖ = ‖t‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [C0, ArtinGaloisProofs.z6int2.cm_det]; simp

theorem C0_unit (hn : 1 ≤ n) {t : x.K} (ht : t ≠ 0) : IsUnit (C0 (n := n) t).det := by
  rw [isUnit_iff_ne_zero, ← norm_ne_zero_iff, det_C0 hn]; exact norm_ne_zero_iff.2 ht

theorem C0_zero_inv (hn : 1 ≤ n) : (C0 (n := n) (0 : x.K))⁻¹ = 0 := by
  apply Matrix.nonsing_inv_apply_not_isUnit
  rw [isUnit_iff_ne_zero, ne_eq, not_not, ← norm_eq_zero, det_C0 hn, norm_zero]

theorem diagonalElement_mul₄ (a b : x.K) : dg (n := n) a * dg b = dg (a * b) := by
  simp only [dg, diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

theorem diagonalElement_inv_of_ne_zero {t : x.K} (ht : t ≠ 0) : (dg (n := n) t)⁻¹ = dg t⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [diagonalElement_mul₄, inv_mul_cancel₀ ht]
  simp only [dg]; ext i j; simp [Matrix.one_apply, diagonal_apply]

theorem uR_dg_of_ne_zero {τ : x.K} (hτ : τ ≠ 0) (r : Fin (n - 1) → x.K) :
    uR (n := n) r * dg τ = dg τ * uR (τ⁻¹ • r) := by
  ext i j
  simp only [uR, dg, mul_diagonal, diagonal_mul, of_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h : i.val = 0 ∧ 0 < j.val
    · have hj : ¬ j.val = 0 := by omega
      simp only [if_neg hij, dif_pos h, if_neg hj, if_pos h.1]
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hτ, one_mul]
    · simp [hij, h]

theorem key_eq (hn : 1 ≤ n) {t τ : x.K} (ht : t ≠ 0) (hτ : τ ≠ 0) (r : Fin (n - 1) → x.K) :
    (C0 (n := n) t)⁻¹ * uR r * dg τ = CompanionTorusMatrix (t / τ) (τ⁻¹ • r) := by
  have hu : IsUnit (dg (n := n) t).det := by
    rw [isUnit_iff_ne_zero, ArtinGaloisProofs.ElementaryZetaIntegral.det_firstDiagonal₂ hn]; exact ht
  rw [C0_eq t, Matrix.mul_inv_rev, diagonalElement_inv_of_ne_zero ht, Matrix.mul_assoc, Matrix.mul_assoc, uR_dg_of_ne_zero hτ, ← Matrix.mul_assoc (dg t⁻¹),
    diagonalElement_mul₄, CompanionTorusMatrix, inv_div, div_eq_inv_mul, Matrix.mul_assoc]
  rfl

def vR (r : Fin (n - 1) → x.K) : UnipotentIndex n → x.K := fun p =>
  if h : p.1.1.val = 0 then r ⟨p.1.2.val - 1, by have := p.1.2.isLt; omega⟩ else 0

theorem uR_unip_coordinates (r : Fin (n - 1) → x.K) : uR (n := n) r = unip (vR r) := by
  ext i j
  simp only [uR, unip, vR, of_apply]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hlt : i < j
    · have h0 : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hlt
      by_cases hi : i.val = 0
      · simp [hij, hlt, hi, h0]
      · simp [hij, hlt, hi]
    · have : ¬ (i.val = 0 ∧ 0 < j.val) := fun h => hlt (by rw [Fin.lt_iff_val_lt_val]; omega)
      simp [hij, hlt, this]

theorem det_unipotentOfVector (r : Fin (n - 1) → x.K) : (uR (n := n) r).det = 1 := by rw [uR_unip_coordinates, det_unip]

theorem r0_eq (hn : 2 ≤ n) (r : Fin (n - 1) → x.K) : r0 r = r ⟨0, by omega⟩ := by
  unfold r0
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro b _ hb; have : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [this]
  · simp

theorem r0_smul (c : x.K) (r : Fin (n - 1) → x.K) : r0 (c • r) = c * r0 r := by
  unfold r0; rw [Finset.mul_sum]; congr 1; ext i; split_ifs <;> simp

theorem unip_lt {v : UnipotentIndex n → x.K} {i j : Fin n} (h : i < j) : unip v i j = v ⟨(i, j), h⟩ := by
  simp only [unip, of_apply, if_neg (ne_of_lt h), dif_pos h]

theorem unipotentCharacter_coordsOfVector (hn : 2 ≤ n) (D : Ms x) (r : Fin (n - 1) → x.K) : psiN D (vR (n := n) r) = (D.ψ (r0 r) : ℂ) := by
  unfold psiN
  congr 2
  rw [r0_eq hn, Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · have hl : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by rw [Fin.lt_def]; simp
      rw [if_pos rfl, unip_lt hl]
      simp [vR]
    · intro b _ hb; have : ¬ (0 + 1 = b.val) := fun h => hb (Fin.ext (by simp; omega)); rw [if_neg this]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : b.val + 1 = j.val
    · have hb0 : b.val ≠ 0 := fun h' => hb (Fin.ext h')
      have hne : b ≠ j := fun e => by rw [e] at h; omega
      have hlt : b < j := by rw [Fin.lt_def]; omega
      rw [if_pos h, unip_lt hlt]
      simp [vR, hb0]
    · simp [h]
  · simp

theorem InSh_det {D : Ms x} {a : Fin n → ℤ} {M : Matrix (Fin n) (Fin n) x.K} (h : InSh D a M) : M.det ≠ 0 := by
  obtain ⟨v, k, hk, e⟩ := h
  rw [e, det_mul, det_mul, det_unip, det_diagonal, one_mul]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (D.ϖ ^ a i).ne_zero) ?_
  exact k.isUnit.map Matrix.detMonoidHom |>.ne_zero

theorem det_Gm (hn : 1 ≤ n) (θ : x.K) (ρ : Fin (n - 1) → x.K) : ‖(CompanionTorusMatrix (n := n) θ ρ).det‖ = ‖θ‖⁻¹ := by
  have h1 : ‖(C0 (n := n) (1 : x.K)).det‖ = 1 := by rw [det_C0 hn, norm_one]
  rw [CompanionTorusMatrix, det_mul, det_mul, Matrix.det_nonsing_inv, det_unipotentOfVector, ArtinGaloisProofs.ElementaryZetaIntegral.det_firstDiagonal₂ hn, mul_one, norm_mul, norm_inv]
  · have : (cm (n := n) fun i => if i.val = 0 then (1 : x.K) else 0) = C0 1 := rfl
    rw [this]
    rw [Ring.inverse_eq_inv', norm_inv, h1]; simp

end ArtinGaloisProofs.ShellIntegralChangeOfVariables
