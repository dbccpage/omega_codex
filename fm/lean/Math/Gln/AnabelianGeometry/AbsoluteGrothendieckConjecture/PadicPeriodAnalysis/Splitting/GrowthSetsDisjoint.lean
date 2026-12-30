import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BoundedOperators

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries Filter Topology

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem norm_add_smul_one_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace C' E]
    [IsUltrametricDist E] (A : E →L[C'] E) (e : C') (m : ℕ) (V : E) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i l : ℕ, i + l = m → ‖e‖ ^ l * ‖(A ^ i) V‖ ≤ R) :
    ‖((A + e • (1 : E →L[C'] E)) ^ m) V‖ ≤ R := by
  have hc : Commute A (e • (1 : E →L[C'] E)) := (Commute.one_right A).smul_right e
  let ev : (E →L[C'] E) →+ E :=
    { toFun := fun T => T V, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hev : ∀ T, ev T = T V := fun _ => rfl
  rw [hc.add_pow', ← hev, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [map_nsmul]
  refine (IsUltrametricDist.norm_nsmul_le _ _).trans ?_
  rw [hev, smul_pow, one_pow, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, map_smul, norm_smul, norm_pow]
  exact h q.1 q.2 hq

theorem pow_mul_pow_le_of_add_eq_two_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {j m n : ℕ} (hj : n ≤ j)
    (h : j + m = 2 * n) : a ^ j * b ^ m ≤ a ^ n * b ^ n := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hum : u + m = n := by omega
  calc a ^ (n + u) * b ^ m = a ^ n * (a ^ u * b ^ m) := by rw [pow_add]; ring
    _ ≤ a ^ n * (b ^ u * b ^ m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab u)
          (pow_nonneg (ha.trans hab) m)) (pow_nonneg ha n)
    _ = a ^ n * b ^ n := by rw [← pow_add, hum]

variable {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem growth_disjoint (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r)
    (hrad : r ∈ admissibleNormRadii C' p) (hd : derivationBoundAtRadius d r) (x y : C') {t : ℝ} (ht : 0 ≤ t)
    (hxy : t < ‖x - y‖) {w : Fin B.n → MvPowerSeries (Fin g) C'}
    (hwx : w ∈ sectionsOfGrowthLe B x t r) (hwy : w ∈ sectionsOfGrowthLe B y t r) : w = 0 := by
  set W : bundleSectionSpace B hr := normedSections.mk hr w hwx.1 with hWdef
  have gx := (sectionsOfGrowthLe_iff B hr hrad hd x t W).1 hwx
  have gy := (sectionsOfGrowthLe_iff B hr hrad hd y t W).1 hwy
  set c : C' := y - x with hcdef
  have hc : t < ‖c‖ := by rw [hcdef, norm_sub_rev]; exact hxy
  obtain ⟨s, hts, hsc⟩ := exists_between hc
  have hs0 : 0 < s := lt_of_le_of_lt ht hts
  have hc0 : 0 < ‖c‖ := hs0.trans hsc
  obtain ⟨K, hK⟩ := gx s hts
  obtain ⟨K', hK'⟩ := gy s hts
  set M := max (max K K') 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  set T := shiftedConnectionOperator B hr hrad hd x with hT
  set S := shiftedConnectionOperator B hr hrad hd y with hS
  have hKT : ∀ k, ‖(T ^ k) W‖ ≤ M * s ^ k := fun k =>
    (hK k).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (pow_nonneg hs0.le _))
  have hKS : ∀ k, ‖(S ^ k) W‖ ≤ M * s ^ k := fun k =>
    (hK' k).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (pow_nonneg hs0.le _))
  have hTS : T = S + c • (1 : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) := by
    simp only [hT, hS, shiftedConnectionOperator, hcdef, sub_smul]
    abel
  have hST : S = T + (-c) • (1 : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) := by
    rw [hTS, neg_smul]
    abel
  have hcomm : Commute T S := by
    rw [hST]
    exact (Commute.refl T).add_right ((Commute.one_right T).smul_right _)
  have hmix : ∀ j m : ℕ, ‖(T ^ j * S ^ m) W‖ ≤ M * s ^ j * ‖c‖ ^ m ∧
      ‖(T ^ j * S ^ m) W‖ ≤ M * ‖c‖ ^ j * s ^ m := by
    intro j m
    constructor
    · have he : (T ^ j * S ^ m) W =
          ((T + (-c) • (1 : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr)) ^ m) ((T ^ j) W) := by
        rw [← hST, ← ContinuousLinearMap.mul_apply, (hcomm.pow_pow j m).eq]
      rw [he]
      refine norm_add_smul_one_pow_apply_le T (-c) m _ (by positivity) fun i l hil => ?_
      rw [← ContinuousLinearMap.mul_apply, ← pow_add, norm_neg]
      calc ‖c‖ ^ l * ‖(T ^ (i + j)) W‖ ≤ ‖c‖ ^ l * (M * s ^ (i + j)) :=
            mul_le_mul_of_nonneg_left (hKT _) (by positivity)
        _ = M * s ^ j * (s ^ i * ‖c‖ ^ l) := by ring
        _ ≤ M * s ^ j * (‖c‖ ^ i * ‖c‖ ^ l) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hs0.le hsc.le i) (by positivity)) (by positivity)
        _ = M * s ^ j * ‖c‖ ^ m := by rw [← pow_add, hil]
    · have he : (T ^ j * S ^ m) W =
          ((S + c • (1 : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr)) ^ j) ((S ^ m) W) := by
        rw [← hTS, ContinuousLinearMap.mul_apply]
      rw [he]
      refine norm_add_smul_one_pow_apply_le S c j _ (by positivity) fun i l hil => ?_
      rw [← ContinuousLinearMap.mul_apply, ← pow_add]
      calc ‖c‖ ^ l * ‖(S ^ (i + m)) W‖ ≤ ‖c‖ ^ l * (M * s ^ (i + m)) :=
            mul_le_mul_of_nonneg_left (hKS _) (by positivity)
        _ = M * s ^ m * (s ^ i * ‖c‖ ^ l) := by ring
        _ ≤ M * s ^ m * (‖c‖ ^ i * ‖c‖ ^ l) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hs0.le hsc.le i) (by positivity)) (by positivity)
        _ = M * ‖c‖ ^ j * s ^ m := by rw [← pow_add, hil]; ring
  have hcs : c • (1 : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) = T + -S := by
    rw [hTS]
    abel
  have hN : ∀ n : ℕ, ‖c‖ ^ (2 * n) * ‖W‖ ≤ M * (s ^ n * ‖c‖ ^ n) := by
    intro n
    have h1 : (c ^ (2 * n)) • W = ((T + -S) ^ (2 * n)) W := by
      rw [← hcs, smul_pow, one_pow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    have h2 := congrArg norm h1
    rw [norm_smul, norm_pow] at h2
    rw [h2]
    have hc' : Commute T (-S) := hcomm.neg_right
    let ev : (bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) →+ bundleSectionSpace B hr :=
      { toFun := fun U => U W, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hev : ∀ U, ev U = U W := fun _ => rfl
    rw [hc'.add_pow', ← hev, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [map_nsmul]
    refine (IsUltrametricDist.norm_nsmul_le _ _).trans ?_
    rw [hev]
    have hnorm : ‖(T ^ q.1 * (-S) ^ q.2) W‖ = ‖(T ^ q.1 * S ^ q.2) W‖ := by
      rw [neg_pow]
      rcases neg_one_pow_eq_or (bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) q.2 with h | h
      · rw [h, one_mul]
      · rw [h, neg_one_mul, mul_neg, ContinuousLinearMap.neg_apply, norm_neg]
    rw [hnorm]
    by_cases hjn : n ≤ q.1
    · calc _ ≤ M * s ^ q.1 * ‖c‖ ^ q.2 := (hmix q.1 q.2).1
        _ = M * (s ^ q.1 * ‖c‖ ^ q.2) := by ring
        _ ≤ M * (s ^ n * ‖c‖ ^ n) :=
            mul_le_mul_of_nonneg_left (pow_mul_pow_le_of_add_eq_two_mul hs0.le hsc.le hjn hq) hM0
    · have hmn : n ≤ q.2 := by omega
      calc _ ≤ M * ‖c‖ ^ q.1 * s ^ q.2 := (hmix q.1 q.2).2
        _ = M * (s ^ q.2 * ‖c‖ ^ q.1) := by ring
        _ ≤ M * (s ^ n * ‖c‖ ^ n) :=
            mul_le_mul_of_nonneg_left (pow_mul_pow_le_of_add_eq_two_mul hs0.le hsc.le hmn (by omega)) hM0
  have hbound : ∀ n : ℕ, ‖W‖ ≤ M * (s / ‖c‖) ^ n := by
    intro n
    have h := hN n
    have hcn : 0 < ‖c‖ ^ n := pow_pos hc0 n
    rw [div_pow, mul_div_assoc', le_div_iff₀ hcn]
    have : ‖c‖ ^ (2 * n) = ‖c‖ ^ n * ‖c‖ ^ n := by rw [two_mul, pow_add]
    rw [this] at h
    nlinarith [norm_nonneg W]
  have hlim : Tendsto (fun n : ℕ => M * (s / ‖c‖) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hc0).2 hsc)).const_mul M
  have hW0 : ‖W‖ ≤ 0 := ge_of_tendsto' hlim hbound
  have hW : W = 0 := norm_le_zero_iff.mp hW0
  calc w = W.vec := rfl
    _ = 0 := by rw [hW]; rfl

theorem growth_disjoint' (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r)
    (hrad : r ∈ admissibleNormRadii C' p) (hd : derivationBoundAtRadius d r) (x y : C') (hxy : (p : ℝ) < ‖x - y‖)
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hwx : w ∈ slowGrowthSections B x r)
    (hwy : w ∈ slowGrowthSections B y r) : w = 0 :=
  growth_disjoint B hr hrad hd x y (Nat.cast_nonneg p) hxy hwx hwy

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
