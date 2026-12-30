import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.Decomposition

open Polynomial

namespace AbsoluteGrothendieck

noncomputable section

variable {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]

theorem sum_mul_sum_orthogonal_idempotents {n : ℕ} {f : Fin n → B →L[K] B} (hi : ∀ i, IsIdempotentElem (f i))
    (ho : ∀ i j, i ≠ j → f i * f j = 0) (S T : Finset (Fin n)) :
    (∑ i ∈ S, f i) * (∑ j ∈ T, f j) = ∑ i ∈ S ∩ T, f i := by
  rw [Finset.sum_mul, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  by_cases hiT : i ∈ T
  · rw [if_pos hiT, Finset.sum_eq_single_of_mem i hiT (fun j _ hj => ho i j (Ne.symm hj)),
      (hi i).eq]
  · rw [if_neg hiT]
    exact Finset.sum_eq_zero fun j hj => ho i j (fun h => hiT (by rw [h]; exact hj))

theorem isClosed_range_of_isIdempotentElem {g : B →L[K] B} (hg : IsIdempotentElem g) :
    IsClosed (LinearMap.range (g : B →ₗ[K] B) : Set B) := by
  have key : (LinearMap.range (g : B →ₗ[K] B) : Set B) = {v | g v = v} := by
    ext v
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨w, rfl⟩
      change (g * g) w = g w
      rw [hg.eq]
    · intro hv
      exact ⟨v, hv⟩
  rw [key]
  exact isClosed_eq g.continuous continuous_id

theorem tame_of_gr {U f : B →L[K] B} {a : K} {r : ℝ} (hf : IsIdempotentElem f)
    (hUf : Commute U f) (hgr : hasPowerGrowthLe (subScalarContinuousLinearMap U a * f) r) (v : B) :
    f v ∈ geometricGrowthSubspace U a r := by
  obtain ⟨C, hC⟩ := hgr
  refine ⟨C * ‖f‖ * ‖v‖, fun n => ?_⟩
  have hsubaf : Commute (subScalarContinuousLinearMap U a) f := hUf.sub_left (Algebra.commutes a f)
  have hid : (subScalarContinuousLinearMap U a) ^ n * f = (subScalarContinuousLinearMap U a * f) ^ n * f := by
    rw [hsubaf.mul_pow, mul_assoc, ← pow_succ, hf.pow_succ_eq]
  calc ‖((subScalarContinuousLinearMap U a) ^ n) (f v)‖ = ‖((subScalarContinuousLinearMap U a * f) ^ n * f) v‖ := by
        rw [← hid]; rfl
    _ ≤ ‖(subScalarContinuousLinearMap U a * f) ^ n * f‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖(subScalarContinuousLinearMap U a * f) ^ n‖ * ‖f‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ((C * r ^ n) * ‖f‖) * ‖v‖ := by gcongr; exact hC n
    _ = C * ‖f‖ * ‖v‖ * r ^ n := by ring

theorem limsupGrowthLeSubspace_invariant {U V : B →L[K] B} {P : K[X]} {c : K} (h : approxPolynomialRelation U V P c) (a : K)
    (r : ℝ) (v : B) (hv : v ∈ limsupGrowthLeSubspace U a r) :
    U v ∈ limsupGrowthLeSubspace U a r ∧ V v ∈ limsupGrowthLeSubspace U a r := by
  obtain ⟨hU, hV, hUV, -⟩ := h
  have key : ∀ T : B →L[K] B, ‖T‖ ≤ 1 → Commute T U → T v ∈ limsupGrowthLeSubspace U a r := by
    intro T hT hTU s hs
    obtain ⟨C, hC⟩ := hv s hs
    refine ⟨C, fun n => ?_⟩
    have hc : Commute T (subScalarContinuousLinearMap U a ^ n) :=
      (hTU.sub_right (Algebra.commutes a T).symm).pow_right n
    have hcomm : (subScalarContinuousLinearMap U a ^ n) (T v) = T ((subScalarContinuousLinearMap U a ^ n) v) :=
      (ContinuousLinearMap.ext_iff.mp hc.eq v).symm
    rw [hcomm]
    calc ‖T ((subScalarContinuousLinearMap U a ^ n) v)‖ ≤ ‖T‖ * ‖(subScalarContinuousLinearMap U a ^ n) v‖ := T.le_opNorm _
      _ ≤ 1 * (C * s ^ n) := mul_le_mul hT (hC n) (norm_nonneg _) zero_le_one
      _ = C * s ^ n := one_mul _
  exact ⟨key U hU (Commute.refl U), key V hV hUV.symm⟩

section main

variable [IsUltrametricDist K] [IsAlgClosed K] [IsUltrametricDist B] [CompleteSpace B]

theorem exists_idempotentClusterDecomposition_one {U V : B →L[K] B} {P : K[X]} {c : K} (h : approxPolynomialRelation U V P c) :
    ∃ (n : ℕ) (f : Fin n → B →L[K] B) (b : Fin n → K),
      isIdempotentClusterDecomposition U 1 P ‖c‖ (normRootRadius c P.natDegree) n f b := by
  obtain ⟨hU, hV, -, hP, hroots, hc, hPU⟩ := h
  have hgr : hasPowerGrowthLe (aeval U P * 1) ‖c‖ := by
    rw [mul_one, hPU]
    simpa using hasPowerGrowthLe_smul c (hasPowerGrowthLe_of_norm_le hV)
  rcases Nat.eq_zero_or_pos P.natDegree with hm | hm
  · have h1 : aeval U P = 1 := by rw [eq_one_of_monic_natDegree_zero hP hm, map_one]
    have hn : ‖(1 : B →L[K] B)‖ < 1 := by
      rw [← h1, hPU, norm_smul]
      calc ‖c‖ * ‖V‖ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hV (norm_nonneg _)
        _ < 1 := by rwa [mul_one]
    have hB : ∀ x : B, x = 0 := by
      intro x
      have hx : ‖x‖ ≤ ‖(1 : B →L[K] B)‖ * ‖x‖ := by
        simpa using (1 : B →L[K] B).le_opNorm x
      have h0 : ‖x‖ ≤ 0 := by nlinarith [norm_nonneg x, norm_nonneg (1 : B →L[K] B)]
      exact norm_le_zero_iff.mp h0
    have h10 : (0 : B →L[K] B) = 1 :=
      ContinuousLinearMap.ext fun x => (hB _).trans (hB _).symm
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
    simpa using h10
  · exact exists_idempotentClusterDecomposition_piece P.natDegree U 1 P hU IsIdempotentElem.one (Commute.one_right U) hP rfl hm
      hroots ‖c‖ (norm_nonneg c) hgr

end main

def diagOperatorTwo (d : Fin 2 → K) : (Fin 2 → K) →L[K] (Fin 2 → K) :=
  ContinuousLinearMap.pi fun i => d i • ContinuousLinearMap.proj i

theorem diagOperatorTwo_apply (d x : Fin 2 → K) (i : Fin 2) : diagOperatorTwo d x i = d i * x i := by
  simp [diagOperatorTwo]

theorem diagOperatorTwo_mul (d d' : Fin 2 → K) :
    diagOperatorTwo d * diagOperatorTwo d' = diagOperatorTwo (d * d') := by
  refine ContinuousLinearMap.ext fun x => funext fun i => ?_
  rw [ContinuousLinearMap.mul_apply, diagOperatorTwo_apply, diagOperatorTwo_apply, diagOperatorTwo_apply,
    Pi.mul_apply, mul_assoc]

theorem diagOperatorTwo_norm_le (d : Fin 2 → K) (hd : ∀ i, ‖d i‖ ≤ 1) : ‖diagOperatorTwo d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
  rw [diagOperatorTwo_apply, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hd i)).trans (norm_le_pi_norm x i)

theorem sub_pow_apply (d : Fin 2 → K) (a : K) (n : ℕ) (x : Fin 2 → K) (i : Fin 2) :
    ((subScalarContinuousLinearMap (diagOperatorTwo d) a) ^ n) x i = (d i - a) ^ n * x i := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ih, pow_succ]
    simp only [subScalarContinuousLinearMap, ContinuousLinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, diagOperatorTwo_apply]
    ring

theorem mem_limsupGrowthLeSubspace_diagOperatorTwo (d : Fin 2 → K) (a : K) (x : Fin 2 → K) (r : ℝ) (hr : 0 ≤ r)
    (hx : ∀ i, x i = 0 ∨ ‖d i - a‖ ≤ r) (hx1 : ∀ i, ‖x i‖ ≤ 1) :
    x ∈ limsupGrowthLeSubspace (diagOperatorTwo d) a r := by
  intro s hs
  have hs0 : 0 ≤ s := hr.trans hs.le
  refine ⟨1, fun n => ?_⟩
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (pow_nonneg hs0 n)).mpr fun i => ?_
  rw [sub_pow_apply, norm_mul, norm_pow]
  rcases hx i with h | h
  · rw [h, norm_zero, mul_zero]; exact pow_nonneg hs0 n
  · calc ‖d i - a‖ ^ n * ‖x i‖ ≤ ‖d i - a‖ ^ n * 1 :=
          mul_le_mul_of_nonneg_left (hx1 i) (pow_nonneg (norm_nonneg _) n)
      _ ≤ s ^ n := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) (h.trans hs.le) n

theorem twoClusterExample_of_diagonal_operators : twoClusterExample := by
  intro K _ _ _ _
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one K
  have hcne : c ≠ 0 := norm_pos_iff.mp hc0
  have hc1ne : c - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, norm_one] at hc1
    exact lt_irrefl _ hc1
  have hcm1 : ‖c - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc1.le ?_)
    rw [norm_neg, norm_one]
  have hdeg : ((X - C 0) * (X - C 1) : K[X]).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero 0) (X_sub_C_ne_zero 1), natDegree_X_sub_C,
      natDegree_X_sub_C]
  have hroots : ((X - C 0) * (X - C 1) : K[X]).roots = {0} + {1} := by
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero 0) (X_sub_C_ne_zero 1)), roots_X_sub_C,
      roots_X_sub_C]
  have hrad : normRootRadius c ((X - C 0) * (X - C 1) : K[X]).natDegree = ‖c‖ ^ ((1 : ℝ) / 2) := by
    rw [hdeg, normRootRadius]; norm_num
  have hr0 : 0 ≤ ‖c‖ ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (norm_nonneg c) _
  have hr1 : ‖c‖ ^ ((1 : ℝ) / 2) < 1 := Real.rpow_lt_one (norm_nonneg c) hc1 (by norm_num)
  have hcr : ‖c‖ ≤ ‖c‖ ^ ((1 : ℝ) / 2) := by
    have := Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hPU : aeval (diagOperatorTwo ![c, 1]) ((X - C 0) * (X - C 1) : K[X]) =
      c • diagOperatorTwo ![c - 1, 0] := by
    refine ContinuousLinearMap.ext fun x => funext fun i => ?_
    rw [map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_C, ContinuousLinearMap.mul_apply]
    have e0 := sub_pow_apply ![c, 1] 0 1
    have e1 := sub_pow_apply ![c, 1] 1 1
    simp only [pow_one] at e0 e1
    change (subScalarContinuousLinearMap (diagOperatorTwo ![c, 1]) 0) (subScalarContinuousLinearMap (diagOperatorTwo ![c, 1]) 1 x) i = _
    rw [e0, e1, ContinuousLinearMap.smul_apply, Pi.smul_apply, diagOperatorTwo_apply, smul_eq_mul]
    fin_cases i <;> simp
  refine ⟨diagOperatorTwo ![c, 1], diagOperatorTwo ![c - 1, 0], (X - C 0) * (X - C 1), c, 0, 1,
    ⟨?_, ?_, ?_, ?_, ?_, hc1, hPU⟩, hcne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact diagOperatorTwo_norm_le _ fun i => by fin_cases i <;> simp [hc1.le]
  · exact diagOperatorTwo_norm_le _ fun i => by fin_cases i <;> simp [hcm1]
  · rw [diagOperatorTwo_mul, diagOperatorTwo_mul, mul_comm]
  · exact (monic_X_sub_C 0).mul (monic_X_sub_C 1)
  · intro a ha
    rw [hroots] at ha
    rcases Multiset.mem_add.mp ha with h | h <;> rw [Multiset.mem_singleton] at h <;> simp [h]
  · rw [hPU]
    intro h0
    have := congrArg (fun T : (Fin 2 → K) →L[K] (Fin 2 → K) => T ![1, 0] 0) h0
    simp only [ContinuousLinearMap.smul_apply, Pi.smul_apply, diagOperatorTwo_apply,
      ContinuousLinearMap.zero_apply, Pi.zero_apply, smul_eq_mul] at this
    simp [hcne, hc1ne] at this
  · rw [hroots]; simp
  · rw [hroots]; simp
  · rw [hrad]; simpa using hr1
  · rw [hrad, Submodule.ne_bot_iff]
    refine ⟨![1, 0], mem_limsupGrowthLeSubspace_diagOperatorTwo _ _ _ _ hr0 (fun i => ?_) (fun i => ?_), ?_⟩
    · fin_cases i
      · right; simpa using hcr
      · left; simp
    · fin_cases i <;> simp
    · intro h
      have := congrFun h 0
      simp at this
  · rw [hrad, Submodule.ne_bot_iff]
    refine ⟨![0, 1], mem_limsupGrowthLeSubspace_diagOperatorTwo _ _ _ _ hr0 (fun i => ?_) (fun i => ?_), ?_⟩
    · fin_cases i
      · left; simp
      · right; simpa using hr0
    · fin_cases i <;> simp
    · intro h
      have := congrFun h 1
      simp at this

end

end AbsoluteGrothendieck
