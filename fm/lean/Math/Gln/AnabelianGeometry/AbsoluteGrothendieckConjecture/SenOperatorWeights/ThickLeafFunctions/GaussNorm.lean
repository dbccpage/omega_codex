import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs
import Gln.ForMathlib.Compatibility.MemLp

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem finsupp_prod_pow_eq_prod (r : Fin (m + 1) → ℝ) (t : Fin (m + 1) →₀ ℕ) :
    t.prod (fun i n => r i ^ n) = ∏ i, r i ^ t i :=
  Finsupp.prod_fintype t _ (fun i => pow_zero (r i))

theorem prod_pow_multiIndex_nonneg {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) (I : Fin (m + 1) →₀ ℕ) :
    0 ≤ ∏ i, r i ^ I i := Finset.prod_nonneg fun i _ => pow_nonneg (hr i) _

theorem prod_pow_multiIndex_add (r : Fin (m + 1) → ℝ) (I J : Fin (m + 1) →₀ ℕ) :
    ∏ i, r i ^ (I + J) i = (∏ i, r i ^ I i) * ∏ i, r i ^ J i := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Finsupp.add_apply, pow_add]

theorem gaussLe_mono {r : Fin (m + 1) → ℝ} {g : PS m CC} {K K' : ℝ} (h : HasGaussNormLe r g K) (hK : K ≤ K') :
    HasGaussNormLe r g K' := ⟨h.1, fun I => (h.2 I).trans hK⟩

theorem Le_nonneg {r : Fin (m + 1) → ℝ} {g : PS m CC} {K : ℝ} (hr : ∀ i, 0 ≤ r i) (h : HasGaussNormLe r g K) :
    0 ≤ K := (mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hr 0)).trans (h.2 0)

theorem Le_mono_r {r r' : Fin (m + 1) → ℝ} {g : PS m CC} {K : ℝ} (hr' : ∀ i, 0 ≤ r' i)
    (hrr : ∀ i, r' i ≤ r i) (h : HasGaussNormLe r g K) : HasGaussNormLe r' g K := by
  have hP : ∀ I : Fin (m + 1) →₀ ℕ, ∏ i, r' i ^ I i ≤ ∏ i, r i ^ I i := fun I =>
    Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hr' i) _) fun i _ => pow_le_pow_left₀ (hr' i) (hrr i) _
  refine ⟨?_, fun I => (mul_le_mul_of_nonneg_left (hP I) (norm_nonneg _)).trans (h.2 I)⟩
  have h1 := h.1
  unfold MvPowerSeries.IsRestricted at h1 ⊢
  simp only [finsupp_prod_pow_eq_prod] at h1 ⊢
  exact squeeze_zero (fun I => mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hr' I))
    (fun I => mul_le_mul_of_nonneg_left (hP I) (norm_nonneg _)) h1

theorem gaussLe_zero (r : Fin (m + 1) → ℝ) {K : ℝ} (hK : 0 ≤ K) : HasGaussNormLe r (0 : PS m CC) K :=
  ⟨MvPowerSeries.isRestricted_zero r, fun I => by simpa using hK⟩

theorem gaussLe_neg {r : Fin (m + 1) → ℝ} {g : PS m CC} {K : ℝ} (h : HasGaussNormLe r g K) : HasGaussNormLe r (-g) K :=
  ⟨MvPowerSeries.isRestricted.neg r h.1, fun I => by simpa [map_neg, norm_neg] using h.2 I⟩

theorem gaussLe_add [IsUltrametricDist CC] {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {f g : PS m CC}
    {K L : ℝ} (hf : HasGaussNormLe r f K) (hg : HasGaussNormLe r g L) : HasGaussNormLe r (f + g) (max K L) := by
  refine ⟨MvPowerSeries.isRestricted.add r hf.1 hg.1, fun I => ?_⟩
  rw [map_add]
  calc ‖MvPowerSeries.coeff I f + MvPowerSeries.coeff I g‖ * ∏ i, r i ^ I i
      ≤ max ‖MvPowerSeries.coeff I f‖ ‖MvPowerSeries.coeff I g‖ * ∏ i, r i ^ I i :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (prod_pow_multiIndex_nonneg hr I)
    _ = max (‖MvPowerSeries.coeff I f‖ * ∏ i, r i ^ I i) (‖MvPowerSeries.coeff I g‖ * ∏ i, r i ^ I i) :=
        max_mul_of_nonneg _ _ (prod_pow_multiIndex_nonneg hr I)
    _ ≤ max K L := max_le_max (hf.2 I) (hg.2 I)

theorem gaussLe_sub [IsUltrametricDist CC] {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {f g : PS m CC}
    {K L : ℝ} (hf : HasGaussNormLe r f K) (hg : HasGaussNormLe r g L) : HasGaussNormLe r (f - g) (max K L) := by
  rw [sub_eq_add_neg]; exact gaussLe_add hr hf (gaussLe_neg hg)

theorem gaussLe_sum [IsUltrametricDist CC] {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {ι : Type}
    (s : Finset ι) (F : ι → PS m CC) {K : ℝ} (hK : 0 ≤ K) (h : ∀ x ∈ s, HasGaussNormLe r (F x) K) :
    HasGaussNormLe r (∑ x ∈ s, F x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussLe_zero (CC := CC) r hK
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simpa using gaussLe_add hr (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem gaussLe_C {r : Fin (m + 1) → ℝ} (c : CC) : HasGaussNormLe r (MvPowerSeries.C c : PS m CC) ‖c‖ := by
  classical
  refine ⟨MvPowerSeries.isRestricted_C r c, fun I => ?_⟩
  rw [MvPowerSeries.coeff_C]
  split_ifs with hI
  · subst hI; simp
  · simp [norm_nonneg]

theorem gaussLe_X {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) (j : Fin (m + 1)) :
    HasGaussNormLe r (MvPowerSeries.X j : PS m CC) (r j) := by
  classical
  refine ⟨?_, fun I => ?_⟩
  · rw [MvPowerSeries.X_def]; exact MvPowerSeries.isRestricted_monomial r _ _
  rw [MvPowerSeries.coeff_X]
  split_ifs with hI
  · subst hI
    rw [norm_one, one_mul, Finset.prod_eq_single j (fun i _ hi => by simp [Ne.symm hi])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp
  · simpa using hr j
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
