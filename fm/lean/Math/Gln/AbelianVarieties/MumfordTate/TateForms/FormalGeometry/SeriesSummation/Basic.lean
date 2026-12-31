import Gln.AbelianVarieties.MumfordTate.TateForms.FormalGeometry.SeriesSummation.Defs

open MvPowerSeries
noncomputable section
namespace MumfordTateTateForms.LG

section LGMSmRing
variable {F : Type} [NormedField F] [IsUltrametricDist F] {n : ℕ}

lemma growth_const_nonneg_of_coeff_le {f : MvPowerSeries (Fin n) F} {B : ℝ} {k : ℕ}
    (h : ∀ d : Fin n →₀ ℕ, ‖coeff d f‖ ≤ B * ((d.degree : ℝ) + 2) ^ k) : 0 ≤ B := by
  have h0 := h 0
  have hp : (0:ℝ) < (((0 : Fin n →₀ ℕ).degree : ℝ) + 2) ^ k := by positivity
  by_contra hB
  push_neg at hB
  have := mul_neg_of_neg_of_pos hB hp
  linarith [norm_nonneg (coeff 0 f)]

lemma one_le_degree_add_two (d : Fin n →₀ ℕ) : (1:ℝ) ≤ (d.degree : ℝ) + 2 := by
  have := Nat.cast_nonneg (α := ℝ) d.degree
  linarith

lemma hasPolynomialGrowthCoeff_add {f g : MvPowerSeries (Fin n) F} (hf : HasPolynomialGrowthCoeff f) (hg : HasPolynomialGrowthCoeff g) : HasPolynomialGrowthCoeff (f + g) := by
  obtain ⟨B, k, h⟩ := hf
  obtain ⟨B', k', h'⟩ := hg
  have hB := growth_const_nonneg_of_coeff_le h
  have hB' := growth_const_nonneg_of_coeff_le h'
  refine ⟨B + B', k + k', fun d => ?_⟩
  have e1 := pow_le_pow_right₀ (one_le_degree_add_two d) (Nat.le_add_right k k')
  have e2 := pow_le_pow_right₀ (one_le_degree_add_two d) (Nat.le_add_left k' k)
  rw [map_add]
  calc ‖coeff d f + coeff d g‖ ≤ ‖coeff d f‖ + ‖coeff d g‖ := norm_add_le _ _
    _ ≤ B * ((d.degree : ℝ) + 2) ^ k + B' * ((d.degree : ℝ) + 2) ^ k' := add_le_add (h d) (h' d)
    _ ≤ (B + B') * ((d.degree : ℝ) + 2) ^ (k + k') := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left e1 hB) (mul_le_mul_of_nonneg_left e2 hB')

lemma hasPolynomialGrowthCoeff_neg {f : MvPowerSeries (Fin n) F} (hf : HasPolynomialGrowthCoeff f) : HasPolynomialGrowthCoeff (-f) := by
  obtain ⟨B, k, h⟩ := hf
  exact ⟨B, k, fun d => by rw [map_neg, norm_neg]; exact h d⟩

lemma hasPolynomialGrowthCoeff_mul {f g : MvPowerSeries (Fin n) F} (hf : HasPolynomialGrowthCoeff f) (hg : HasPolynomialGrowthCoeff g) : HasPolynomialGrowthCoeff (f * g) := by
  classical
  obtain ⟨B, k, h⟩ := hf
  obtain ⟨B', k', h'⟩ := hg
  have hB := growth_const_nonneg_of_coeff_le h
  have hB' := growth_const_nonneg_of_coeff_le h'
  refine ⟨B * B', k + k', fun d => ?_⟩
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (mul_nonneg hB hB') (by positivity)) fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have a1 : ((p.1.degree : ℕ) : ℝ) ≤ d.degree := by
    rw [← hp, map_add, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) p.2.degree]
  have a2 : ((p.2.degree : ℕ) : ℝ) ≤ d.degree := by
    rw [← hp, map_add, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) p.1.degree]
  have x1 : B * ((p.1.degree : ℝ) + 2) ^ k ≤ B * ((d.degree : ℝ) + 2) ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) hB
  have x2 : B' * ((p.2.degree : ℝ) + 2) ^ k' ≤ B' * ((d.degree : ℝ) + 2) ^ k' :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k') hB'
  rw [norm_mul]
  calc ‖coeff p.1 f‖ * ‖coeff p.2 g‖
      ≤ (B * ((d.degree : ℝ) + 2) ^ k) * (B' * ((d.degree : ℝ) + 2) ^ k') :=
        mul_le_mul ((h p.1).trans x1) ((h' p.2).trans x2) (norm_nonneg _)
          (mul_nonneg hB (by positivity))
    _ = B * B' * ((d.degree : ℝ) + 2) ^ (k + k') := by ring

lemma hasPolynomialGrowthCoeff_C (c : F) : HasPolynomialGrowthCoeff (C c : MvPowerSeries (Fin n) F) := by
  classical
  refine ⟨‖c‖, 0, fun d => ?_⟩
  rw [coeff_C]
  split_ifs <;> simp

lemma hasPolynomialGrowthCoeff_X (i : Fin n) : HasPolynomialGrowthCoeff (X i : MvPowerSeries (Fin n) F) := by
  classical
  refine ⟨1, 0, fun d => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp

lemma hasPolynomialGrowthCoeff_one : HasPolynomialGrowthCoeff (1 : MvPowerSeries (Fin n) F) := by
  simpa using (hasPolynomialGrowthCoeff_C (n := n) (1 : F))

lemma hasPolynomialGrowthCoeff_zero : HasPolynomialGrowthCoeff (0 : MvPowerSeries (Fin n) F) :=
  ⟨0, 0, fun d => by simp⟩

end LGMSmRing

theorem exists_subring_hasPolynomialGrowthCoeff (F : Type) [NormedField F] [IsUltrametricDist F] (n : ℕ) : ∃ R : Subring (MvPowerSeries (Fin n) F), (∀ f, f ∈ R ↔ HasPolynomialGrowthCoeff f) ∧
    (∀ c, C c ∈ R) ∧ ∀ i, X i ∈ R :=
  ⟨{ carrier := {f | HasPolynomialGrowthCoeff f}
     mul_mem' := fun ha hb => hasPolynomialGrowthCoeff_mul ha hb
     one_mem' := hasPolynomialGrowthCoeff_one
     add_mem' := fun ha hb => hasPolynomialGrowthCoeff_add ha hb
     zero_mem' := hasPolynomialGrowthCoeff_zero
     neg_mem' := fun ha => hasPolynomialGrowthCoeff_neg ha }, fun _ => Iff.rfl, hasPolynomialGrowthCoeff_C, hasPolynomialGrowthCoeff_X⟩

variable {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {n : ℕ} {x : Fin n → F} {f g : MvPowerSeries (Fin n) F}

section LGMSmSum
open Filter Topology

lemma exists_radius_lt_one_norm_le (hx : ∀ i, ‖x i‖ < 1) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i, ‖x i‖ ≤ r := by
  classical
  let s : Finset ℝ := insert 0 (Finset.univ.image fun i => ‖x i‖)
  have hs : s.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨s.max' hs, s.le_max' 0 (Finset.mem_insert_self _ _), ?_, fun i =>
    s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  rw [Finset.max'_lt_iff]
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · norm_num
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact hx i

lemma norm_prod_pow_le_pow_degree {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ i, ‖x i‖ ≤ r) (d : Fin n →₀ ℕ) :
    ‖∏ i, x i ^ d i‖ ≤ r ^ d.degree := by
  rw [norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
    (fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hr i) _)

lemma tendsto_add_two_pow_mul_pow_zero (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 2) ^ k * r ^ m) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := r)
    (by rw [abs_of_nonneg hr0]; exact hr)).const_mul ((3 : ℝ) ^ k)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun m => mul_nonneg (by positivity) (pow_nonneg hr0 m)) ?_ h
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc ((m : ℝ) + 2) ^ k * r ^ m ≤ (3 * (m : ℝ)) ^ k * r ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) k) (pow_nonneg hr0 m)
    _ = (3 : ℝ) ^ k * ((m : ℝ) ^ k * r ^ m) := by rw [mul_pow]; ring

lemma tendsto_finsupp_degree_cofinite_atTop₂ : Tendsto (fun d : Fin n →₀ ℕ => d.degree) cofinite atTop := by
  rw [tendsto_atTop]
  intro k
  rw [eventually_cofinite]
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin n => k)).subset fun d hd => ?_
  simp only [Set.mem_setOf_eq, not_le] at hd
  rw [Set.mem_Iic, Finsupp.le_def]
  intro i
  simpa using (Finsupp.le_degree i d).trans hd.le

end LGMSmSum

open Filter Topology in
theorem HasPolynomialGrowthCoeff.summable (hx : ∀ i, ‖x i‖ < 1) (hf : HasPolynomialGrowthCoeff f) : Summable fun d : Fin n →₀ ℕ => coeff d f * ∏ i, x i ^ d i := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_radius_lt_one_norm_le hx
  obtain ⟨B, k, h⟩ := hf
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  have ht : Tendsto (fun d : Fin n →₀ ℕ => B * ((d.degree : ℝ) + 2) ^ k * r ^ d.degree) cofinite (𝓝 0) := by
    have := ((tendsto_add_two_pow_mul_pow_zero k hr0 hr1).comp (tendsto_finsupp_degree_cofinite_atTop₂ (n := n))).const_mul B
    rw [mul_zero] at this
    refine this.congr fun d => ?_
    simp only [Function.comp_apply]
    ring
  refine squeeze_zero_norm (fun d => ?_) ht
  rw [norm_mul]
  exact mul_le_mul (h d) (norm_prod_pow_le_pow_degree hr0 hr d) (norm_nonneg _)
    (mul_nonneg (growth_const_nonneg_of_coeff_le h) (by positivity))

theorem sm_add (hx : ∀ i, ‖x i‖ < 1) (hf : HasPolynomialGrowthCoeff f) (hg : HasPolynomialGrowthCoeff g) : sm x (f + g) = sm x f + sm x g := by
  unfold sm
  rw [← (HasPolynomialGrowthCoeff.summable hx hf).tsum_add (HasPolynomialGrowthCoeff.summable hx hg)]
  congr 1
  ext d
  rw [map_add, add_mul]

lemma summable_prod_mul_of_summable {α β : Type} {u : α → F} {v : β → F} (hu : Summable u) (hv : Summable v) :
    Summable fun p : α × β => u p.1 * v p.2 := by
  letI : NonarchimedeanRing F :=
    { (inferInstance : IsTopologicalRing F) with
      is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  exact hu.mul_of_nonarchimedean hv

lemma coeff_mul_monomial_eq_sum_antidiagonal (d : Fin n →₀ ℕ) : coeff d (f * g) * ∏ i, x i ^ d i =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
      (coeff p.1 f * ∏ i, x i ^ p.1 i) * (coeff p.2 g * ∏ i, x i ^ p.2 i) := by
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

set_option maxHeartbeats 1000000 in
theorem sm_mul (hx : ∀ i, ‖x i‖ < 1) (hf : HasPolynomialGrowthCoeff f) (hg : HasPolynomialGrowthCoeff g) : sm x (f * g) = sm x f * sm x g := by
  have h1 := HasPolynomialGrowthCoeff.summable hx hf
  have h2 := HasPolynomialGrowthCoeff.summable hx hg
  have key := h1.tsum_mul_tsum_eq_tsum_sum_antidiagonal h2 (summable_prod_mul_of_summable h1 h2)
  have e : (∑' d : Fin n →₀ ℕ, coeff d (f * g) * ∏ i, x i ^ d i) =
      ∑' d : Fin n →₀ ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        (coeff p.1 f * ∏ i, x i ^ p.1 i) * (coeff p.2 g * ∏ i, x i ^ p.2 i) :=
    tsum_congr fun d => coeff_mul_monomial_eq_sum_antidiagonal d
  exact e.trans key.symm

theorem sm_const₂ (x : Fin n → F) (c : F) : sm x (C c) = c := by
  classical
  unfold sm
  rw [tsum_eq_single 0 (fun d hd => by rw [coeff_C, if_neg hd, zero_mul])]
  simp

theorem seriesSum_X (x : Fin n → F) (i : Fin n) : sm x (X i) = x i := by
  classical
  unfold sm
  rw [tsum_eq_single (Finsupp.single i 1) (fun d hd => by rw [coeff_X, if_neg hd, zero_mul])]
  rw [coeff_X, if_pos rfl, one_mul]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, Ne.symm hj]) (by simp)]
  simp

end MumfordTateTateForms.LG
