import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.MinorBounds
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Matrix Filter NumberField
noncomputable section
namespace ArtinGaloisProofs.UltrametricDiagonalRatios
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.DeepPlaceGluing
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem norm_varpi (D : LocalCorrespondence.Ms x) : ‖(D.ϖ : x.K)‖ = (SymplecticTransfer.qv x.v)⁻¹ := by
  have h := D.unif
  unfold RamanujanSelberg.Unif at h
  rw [NumberField.FinitePlace.norm_def, h]
  have hne : WithZero.exp (-1 : ℤ) ≠ 0 := WithZero.exp_ne_zero
  have e : Multiplicative.toAdd (WithZero.unzero hne) = -1 := by
    rw [WithZero.toAdd_unzero_eq_log, WithZero.log_exp]
  rw [WithZeroMulInt.toNNReal_neg_apply _ hne, e]
  simp [SymplecticTransfer.qv]

theorem q_eq : (x.q : ℝ) = SymplecticTransfer.qv x.v := rfl

theorem prod_sub_prod {ι : Type} (s : Finset ι) (a b : ι → x.K) (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ δ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      show a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i = (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) by ring]
    refine IsUltrametricDist.norm_add_le_max _ _ |>.trans (max_le ?_ ?_)
    · have hp : ‖∏ i ∈ s, a i‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ha i
      rw [norm_mul]
      calc ‖a j - b j‖ * ‖∏ i ∈ s, a i‖ ≤ δ * 1 := mul_le_mul (hab j) hp (norm_nonneg _) hδ
        _ = δ := mul_one δ
    · rw [norm_mul]
      calc ‖b j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ 1 * δ := mul_le_mul (hb j) ih (norm_nonneg _) zero_le_one
        _ = δ := one_mul δ

theorem det_one_add (Y : Matrix (Fin n) (Fin n) x.K) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hY : ∀ i j, ‖Y i j‖ ≤ δ) :
    ‖(1 + Y).det - 1‖ ≤ δ := by
  have h1 : ∀ i j, ‖(1 : Matrix (Fin n) (Fin n) x.K) i j‖ ≤ 1 := fun i j => by
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hA : ∀ i j, ‖(1 + Y) i j‖ ≤ 1 := fun i j => by
    rw [Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 _ _) ((hY _ _).trans hδ1))
  have hD : ∀ i j, ‖(1 + Y) i j - (1 : Matrix (Fin n) (Fin n) x.K) i j‖ ≤ δ := fun i j => by
    rw [Matrix.add_apply, add_sub_cancel_left]
    exact hY i j
  have hP : ∀ σ : Equiv.Perm (Fin n), ‖∏ i, (1 + Y) (σ i) i - ∏ i, (1 : Matrix (Fin n) (Fin n) x.K) (σ i) i‖ ≤ δ :=
    fun σ => prod_sub_prod _ _ _ δ hδ (fun i => hA _ _) (fun i => h1 _ _) (fun i => hD _ _)
  have e1 : (1 : x.K) = (1 : Matrix (Fin n) (Fin n) x.K).det := Matrix.det_one.symm
  rw [e1, Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun σ _ => ?_
  rw [← smul_sub]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hP σ
  · rw [hs, Units.neg_smul, one_smul, norm_neg]; exact hP σ

theorem det_one_add_ne (Y : Matrix (Fin n) (Fin n) x.K) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hY : ∀ i j, ‖Y i j‖ ≤ δ) :
    (1 + Y).det ≠ 0 := by
  intro h
  have := det_one_add Y δ hδ hδ1.le hY
  rw [h, zero_sub, norm_neg, norm_one] at this
  linarith

end ArtinGaloisProofs.UltrametricDiagonalRatios
