import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.LocalInvariance
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.SupportBounds
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.EllipticWhittakerLocal Matrix MeasureTheory Topology
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G) (n r : ℕ)

theorem s0_row (hr : 2 * r < n) (M : Matrix (Fin n) (Fin n) Q.x.K) (c : Fin r) (j : Fin n) :
    (blockSwapMatrix (K := Q.x.K) n r * M) ⟨n - r + c.val, by omega⟩ j = M ⟨c.val, by omega⟩ j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨c.val, by omega⟩]
  · have h1' : ¬ (c.val + (n - r) < r) := by omega
    have h2' : n - r ≤ c.val + (n - r) := by omega
    have h3 : n - r + c.val = c.val + (n - r) := by omega
    simp only [blockSwapMatrix, Matrix.of_apply, h3, h1', h2', if_false, if_true, one_mul]
  · intro d _ hd
    have h1 : ¬ (n - r + c.val < r) := by omega
    simp only [blockSwapMatrix, Matrix.of_apply, h1, if_false]
    rw [if_pos (by omega), if_neg]
    · simp
    · intro h; apply hd; ext; simp at h ⊢; omega
  · simp

theorem g_inv_formula (hr : 2 * r < n) (P₁ P₂ : Matrix (Fin n) (Fin n) Q.x.K)
    (hg : IsUnit (P₁⁻¹ * blockSwapMatrix (K := Q.x.K) n r * P₂).det) :
    (P₁⁻¹ * blockSwapMatrix (K := Q.x.K) n r * P₂)⁻¹ = P₂⁻¹ * blockSwapMatrix n r * P₁ ∧ IsUnit P₁.det ∧ IsUnit P₂.det := by
  have hdet := hg
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have h1 : IsUnit P₁⁻¹.det := by
    have := hdet.ne_zero; rw [isUnit_iff_ne_zero]; intro h0; apply this; rw [h0]; simp
  have h2 : IsUnit P₂.det := by
    have := hdet.ne_zero; rw [isUnit_iff_ne_zero]; intro h0; apply this; rw [h0]; simp
  have h1' : IsUnit P₁.det := (Matrix.isUnit_nonsing_inv_det_iff).mp h1
  refine ⟨?_, h1', h2⟩
  apply Matrix.inv_eq_right_inv
  calc P₁⁻¹ * blockSwapMatrix n r * P₂ * (P₂⁻¹ * blockSwapMatrix n r * P₁)
      = P₁⁻¹ * blockSwapMatrix n r * (P₂ * P₂⁻¹) * blockSwapMatrix n r * P₁ := by simp only [Matrix.mul_assoc]
    _ = P₁⁻¹ * (blockSwapMatrix n r * blockSwapMatrix n r) * P₁ := by
        rw [Matrix.mul_nonsing_inv _ h2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by rw [s0_sq n r hr, Matrix.mul_one, Matrix.nonsing_inv_mul _ h1']

theorem topRows_eq_inv_mul_bottomRows_inv (hr : 2 * r < n) (a₁ a₂ : Q.x.G r) (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF bF' : QL.OffBlockIndex n r → Q.x.K)
    (hg : IsUnit ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r bM bF)⁻¹ * blockSwapMatrix (K := Q.x.K) n r * (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 bF')).det)
    (c : Fin r) (j : Fin n) :
    Q.splitLocalYElement n r bM bF ⟨c.val, by omega⟩ j = ∑ d : Fin r, (a₁⁻¹).val c d *
      ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r bM bF)⁻¹ * blockSwapMatrix (K := Q.x.K) n r * (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 bF'))⁻¹
        ⟨n - r + d.val, by omega⟩ j := by
  set P₁ := upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r bM bF with hP₁
  set P₂ := upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 bF' with hP₂
  obtain ⟨hinv, -, h2⟩ := g_inv_formula Q n r hr P₁ P₂ hg
  rw [hinv]
  have hrow : ∀ d : Fin r, (P₂⁻¹ * blockSwapMatrix (K := Q.x.K) n r * P₁) ⟨n - r + d.val, by omega⟩ j = P₁ ⟨d.val, by omega⟩ j := by
    intro d
    have hi : n - r ≤ (⟨n - r + d.val, by omega⟩ : Fin n).val := by simp
    have h := row_of_mul P₂ (P₂⁻¹ * blockSwapMatrix (K := Q.x.K) n r * P₁) _
      (fun l => P_row_bot Q n r (by omega) a₂.val 0 bF' _ l hi) j
    rw [cancel3 _ _ _ h2] at h
    rw [← h, s0_row Q n r hr]
  simp only [hrow]
  have hY : Q.splitLocalYElement n r bM bF = upperLeftBlockEmbed n (a₁⁻¹).val * P₁ := by
    rw [hP₁, ← Matrix.mul_assoc, ← upperLeftBlockEmbed_mul Q n r (by omega), ← Units.val_mul, inv_mul_cancel, Units.val_one,
      upperLeftBlockEmbed_one, Matrix.one_mul]
  rw [hY, Matrix.mul_apply]
  have : ∀ e : Fin n, (upperLeftBlockEmbed n (a₁⁻¹).val : Matrix (Fin n) (Fin n) Q.x.K) ⟨c.val, by omega⟩ e * P₁ e j =
      if h : e.val < r then (a₁⁻¹).val c ⟨e.val, h⟩ * P₁ e j else 0 := by
    intro e
    by_cases he : e.val < r
    · rw [dif_pos he, upperLeftBlockEmbed_apply_of_lt₂ Q n r _ _ _ (by simp) he]
    · rw [dif_neg he, upperLeftBlockEmbed_apply_of_not_lt Q n r _ _ _ (by simp; omega), if_neg (by intro h; rw [← h] at he; exact he c.isLt),
        zero_mul]
  rw [Finset.sum_congr rfl (fun e _ => this e)]
  exact sum_lt (K := Q.x.K) (n := n) (r := r) (by omega) (fun d => (a₁⁻¹).val c d * P₁ ⟨d.val, by omega⟩ j)
theorem Y2_formula (hr : 2 * r < n) (a₁ a₂ : Q.x.G r) (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF bF' : QL.OffBlockIndex n r → Q.x.K)
    (hg : IsUnit ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r bM bF)⁻¹ * blockSwapMatrix (K := Q.x.K) n r * (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 bF')).det)
    (c : Fin r) (j : Fin n) :
    Q.splitLocalYElement n r 0 bF' ⟨c.val, by omega⟩ j = ∑ d : Fin r, (a₂⁻¹).val c d *
      ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r bM bF)⁻¹ * blockSwapMatrix (K := Q.x.K) n r * (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 bF'))
        ⟨n - r + d.val, by omega⟩ j := by
  set P₁ := upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r bM bF with hP₁
  set P₂ := upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 bF' with hP₂
  obtain ⟨-, h1, -⟩ := g_inv_formula Q n r hr P₁ P₂ hg
  have hrow : ∀ d : Fin r, (P₁⁻¹ * blockSwapMatrix (K := Q.x.K) n r * P₂) ⟨n - r + d.val, by omega⟩ j = P₂ ⟨d.val, by omega⟩ j := by
    intro d
    have hi : n - r ≤ (⟨n - r + d.val, by omega⟩ : Fin n).val := by simp
    have h := row_of_mul P₁ (P₁⁻¹ * blockSwapMatrix (K := Q.x.K) n r * P₂) _
      (fun l => P_row_bot Q n r (by omega) a₁.val bM bF _ l hi) j
    rw [cancel3 _ _ _ h1] at h
    rw [← h, s0_row Q n r hr]
  simp only [hrow]
  have hY : Q.splitLocalYElement n r 0 bF' = upperLeftBlockEmbed n (a₂⁻¹).val * P₂ := by
    rw [hP₂, ← Matrix.mul_assoc, ← upperLeftBlockEmbed_mul Q n r (by omega), ← Units.val_mul, inv_mul_cancel, Units.val_one,
      upperLeftBlockEmbed_one, Matrix.one_mul]
  rw [hY, Matrix.mul_apply]
  have : ∀ e : Fin n, (upperLeftBlockEmbed n (a₂⁻¹).val : Matrix (Fin n) (Fin n) Q.x.K) ⟨c.val, by omega⟩ e * P₂ e j =
      if h : e.val < r then (a₂⁻¹).val c ⟨e.val, h⟩ * P₂ e j else 0 := by
    intro e
    by_cases he : e.val < r
    · rw [dif_pos he, upperLeftBlockEmbed_apply_of_lt₂ Q n r _ _ _ (by simp) he]
    · rw [dif_neg he, upperLeftBlockEmbed_apply_of_not_lt Q n r _ _ _ (by simp; omega), if_neg (by intro h; rw [← h] at he; exact he c.isLt),
        zero_mul]
  rw [Finset.sum_congr rfl (fun e _ => this e)]
  exact sum_lt (K := Q.x.K) (n := n) (r := r) (by omega) (fun d => (a₂⁻¹).val c d * P₂ ⟨d.val, by omega⟩ j)
end ArtinGaloisProofs.SplitLocalKernelBlocks
