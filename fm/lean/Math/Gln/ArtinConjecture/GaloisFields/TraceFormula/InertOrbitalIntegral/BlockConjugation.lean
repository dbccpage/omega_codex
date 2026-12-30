import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalFormalSeries
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertLocalKernelBlocks
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem yU_apply_of_le_row (Q : QL G) {n r : ℕ} (bM : QL.InertMiddleCoordinates n r → Q.y.K) (bF : QL.OffBlockIndex n r → Q.x.K) (i l : Fin n)
    (hi : n - r ≤ i.val) : Q.yU n r bM bF i l = if i = l then 1 else 0 := by
  by_cases h : i = l
  · simp [QL.yU, h]
  · have h' : ¬ (i < l ∧ ¬ l.val < r ∧ ¬ n - r ≤ i.val) := fun h' => h'.2.2 hi
    simp only [QL.yU, Matrix.of_apply, if_neg h, dif_neg h']

theorem yU_apply_of_col_lt (Q : QL G) {n r : ℕ} (bM : QL.InertMiddleCoordinates n r → Q.y.K) (bF : QL.OffBlockIndex n r → Q.x.K) (t j : Fin n)
    (hj : j.val < r) : Q.yU n r bM bF t j = if t = j then 1 else 0 := by
  by_cases h : t = j
  · simp [QL.yU, h]
  · have h' : ¬ (t < j ∧ ¬ j.val < r ∧ ¬ n - r ≤ t.val) := fun h' => h'.2.1 hj
    simp only [QL.yU, Matrix.of_apply, if_neg h, dif_neg h']

theorem upperLeftBlock_apply_of_le_row (Q : QL G) {n r : ℕ} (a : Matrix (Fin r) (Fin r) Q.x.K) (i t : Fin n) (hi : r ≤ i.val) :
    Q.ul n a i t = if i = t then 1 else 0 := by
  have h' : ¬ (i.val < r ∧ t.val < r) := fun h' => by omega
  simp only [QL.ul, Matrix.of_apply, dif_neg h']

theorem upperLeftBlock_apply_of_lt (Q : QL G) {n r : ℕ} (a : Matrix (Fin r) (Fin r) Q.x.K) (i t : Fin n) (hi : i.val < r)
    (ht : t.val < r) : Q.ul n a i t = a ⟨i.val, hi⟩ ⟨t.val, ht⟩ := by
  simp only [QL.ul, Matrix.of_apply, dif_pos (And.intro hi ht)]

theorem s0_row (Q : QL G) {n r : ℕ} (hr : r ≤ n - r) (i l : Fin n) (hi : n - r ≤ i.val) :
    Q.s0 n r i l = if i.val = l.val + (n - r) then 1 else 0 := by
  have h1 : ¬ i.val < r := by omega
  simp only [QL.s0, Matrix.of_apply, if_neg h1, if_pos hi]

theorem g_row (Q : QL G) {n r : ℕ} (hr : r ≤ n - r) (a : Matrix (Fin r) (Fin r) Q.x.K)
    (bM : QL.InertMiddleCoordinates n r → Q.y.K) (bF : QL.OffBlockIndex n r → Q.x.K) (i l : Fin n) (hi : n - r ≤ i.val) :
    (Q.ul n a * Q.yU n r bM bF) i l = if i = l then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [upperLeftBlock_apply_of_le_row Q a i _ (by omega)]
  simp [yU_apply_of_le_row Q bM bF i l hi]

theorem g_col (Q : QL G) {n r : ℕ} (a : Matrix (Fin r) (Fin r) Q.x.K)
    (bM : QL.InertMiddleCoordinates n r → Q.y.K) (bF : QL.OffBlockIndex n r → Q.x.K) (i j : Fin n) (hi : i.val < r) (hj : j.val < r) :
    (Q.ul n a * Q.yU n r bM bF) i j = a ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  rw [Matrix.mul_apply]
  simp_rw [yU_apply_of_col_lt Q bM bF _ j hj]
  simp [upperLeftBlock_apply_of_lt Q a i j hi hj]

theorem act_bottomLeftBlock_eq_conj (Q : QL G) {n r : ℕ} (hr : r ≤ n - r) (g : Matrix (Fin n) (Fin n) Q.x.K) (hu : IsUnit g.det)
    (i0 l0 j0 : Fin n) (hi0 : i0.val = l0.val + (n - r))
    (hrow : ∀ l, g i0 l = if i0 = l then 1 else 0) :
    Q.act (Q.s0 n r) g i0 j0 = Q.σ (g l0 j0) := by
  have key : g * Q.act (Q.s0 n r) g = Q.s0 n r * Q.entrywiseConjugate g := by
    unfold QL.act
    rw [Matrix.mul_assoc (g⁻¹), Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  have e := congrArg (fun M => M i0 j0) key
  simp only [Matrix.mul_apply] at e
  have hL : (∑ l, g i0 l * Q.act (Q.s0 n r) g l j0) = Q.act (Q.s0 n r) g i0 j0 := by
    simp [hrow]
  rw [hL] at e
  rw [e, Finset.sum_eq_single l0]
  · rw [s0_row Q hr _ _ (by omega), if_pos hi0, one_mul]
    simp only [QL.entrywiseConjugate, Matrix.map_apply]
  · intro l _ hl
    rw [s0_row Q hr _ _ (by omega), if_neg (fun h => hl (Fin.ext (by omega))), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem act_blk (Q : QL G) {n r : ℕ} (hr : r ≤ n - r) (a : Matrix (Fin r) (Fin r) Q.x.K)
    (bM : QL.InertMiddleCoordinates n r → Q.y.K) (bF : QL.OffBlockIndex n r → Q.x.K) (hu : IsUnit (Q.ul n a * Q.yU n r bM bF).det)
    (i j : Fin r) (hi : i.val + (n - r) < n) (hj : j.val < n) :
    Q.act (Q.s0 n r) (Q.ul n a * Q.yU n r bM bF) ⟨i.val + (n - r), hi⟩ ⟨j.val, hj⟩ = Q.σ (a i j) := by
  rw [act_bottomLeftBlock_eq_conj Q hr _ hu _ ⟨i.val, by omega⟩ _ rfl (fun l => g_row Q hr a bM bF _ l (by simp)),
    g_col Q a bM bF _ _ i.isLt j.isLt]

theorem big (Q : QL G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    (hT : Q.Test ω Φ) (hr : 2 * (r' + 1) < m + 1) :
    ∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t → ∀ a : Q.x.G (r' + 1), ‖a.val.det‖ = (Q.x.q : ℝ) ^ t →
      Q.InertSliceIntegral (m + 1) (r' + 1) Φ a = 0 := by
  obtain ⟨hS, -, hcs, -⟩ := hT
  obtain ⟨R, hR⟩ := hcs.isCompact.exists_bound_of_continuousOn
    (f := fun s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K => ∑ i, ∑ j, ‖s i j‖)
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (continuous_apply i)).norm).continuousOn
  have hent : ∀ s, Φ s ≠ 0 → ∀ i j, ‖s i j‖ ≤ R := by
    intro s hs i j
    have h1 := hR s (subset_tsupport _ hs)
    rw [Real.norm_eq_abs] at h1
    calc ‖s i j‖ ≤ ∑ j', ‖s i j'‖ :=
          Finset.single_le_sum (f := fun j' => ‖s i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', ‖s i' j'‖ :=
          Finset.single_le_sum (f := fun i' => ∑ j', ‖s i' j'‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      _ ≤ R := (le_abs_self _).trans h1
  have hq : (1 : ℝ) < (Q.x.q : ℝ) := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm Q.x.v
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt
    ((Fintype.card (Fin (r' + 1))).factorial • R ^ Fintype.card (Fin (r' + 1))) hq
  refine ⟨N, fun t ht a hda => ?_⟩
  have hzero : ∀ b : (QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.y.K) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K),
      Φ (Q.act (Q.s0 (m + 1) (r' + 1)) (Q.ul (m + 1) a.val * Q.yU (m + 1) (r' + 1) b.1 b.2)) = 0 := by
    intro b
    by_contra hne
    have hu : IsUnit (Q.ul (m + 1) a.val * Q.yU (m + 1) (r' + 1) b.1 b.2).det := by
      by_contra hnu
      apply hne
      apply hS
      intro hin
      have h0 : Q.act (Q.s0 (m + 1) (r' + 1)) (Q.ul (m + 1) a.val * Q.yU (m + 1) (r' + 1) b.1 b.2) = 0 := by
        unfold QL.act
        rw [Matrix.nonsing_inv_apply_not_isUnit _ hnu]
        simp
      unfold QL.InLocalSymmetricSpace at hin
      rw [h0] at hin
      have := congrArg (fun M => M 0 0) hin
      simp at this
    have hb : ∀ i j, ‖a.val i j‖ ≤ R := by
      intro i j
      rw [← ArtinGaloisProofs.InertUnramifiedVector.norm_σ Q,
        ← act_blk Q (by omega) a.val b.1 b.2 hu i j (by omega) (by omega)]
      exact hent _ hne _ _
    have hdet : ‖a.val.det‖ ≤ (Fintype.card (Fin (r' + 1))).factorial • R ^ Fintype.card (Fin (r' + 1)) :=
      Matrix.det_le (abv := NormedField.toAbsoluteValue Q.x.K) (fun i j => hb i j)
    have hlt : (Q.x.q : ℝ) ^ (N : ℤ) < (Q.x.q : ℝ) ^ t := zpow_lt_zpow_right₀ hq ht
    rw [zpow_natCast] at hlt
    linarith
  unfold QL.InertSliceIntegral
  simp only [hzero, zero_mul, MeasureTheory.integral_zero, mul_zero]

end ArtinGaloisProofs.InertLocalKernelBlocks
