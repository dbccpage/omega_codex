import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.DiagonalOperators

open Polynomial

namespace AbsoluteGrothendieck

noncomputable section

variable {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]

open Classical in
theorem isInternal_range_orthogonal_idempotents {ι : Type*} [Fintype ι] (e : ι → B →L[K] B)
    (he : ∀ i, IsIdempotentElem (e i)) (horth : ∀ i j, i ≠ j → e i * e j = 0)
    (hsum : ∑ i, e i = 1) : DirectSum.IsInternal (fun i => LinearMap.range (e i : B →ₗ[K] B)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    have hker : (⨆ (j) (_ : j ≠ i), LinearMap.range (e j : B →ₗ[K] B)) ≤
        LinearMap.ker (e i : B →ₗ[K] B) := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      change (e i * e j) z = 0
      rw [horth i j (Ne.symm hj)]; rfl
    have h0 := LinearMap.mem_ker.mp (hker hx')
    change (e i * e i) y = 0 at h0
    rw [(he i).eq] at h0
    exact h0
  · refine eq_top_iff.mpr fun v _ => ?_
    have hv : v = ∑ i, e i v := by
      rw [← ContinuousLinearMap.sum_apply, hsum]; rfl
    rw [hv]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ _)

theorem hasPowerGrowthLe_idem {f : B →L[K] B} (hf : IsIdempotentElem f) : hasPowerGrowthLe f 1 := by
  refine ⟨max 1 ‖f‖, fun n => ?_⟩
  rw [one_pow, mul_one]
  cases n with
  | zero => rw [pow_zero]; exact opNorm_one_le_one.trans (le_max_left _ _)
  | succ n => rw [hf.pow_succ_eq]; exact le_max_right _ _

theorem subScalarContinuousLinearMap_eq (U : B →L[K] B) (a b : K) :
    subScalarContinuousLinearMap U a = subScalarContinuousLinearMap U b + (b - a) • (1 : B →L[K] B) := by
  simp only [subScalarContinuousLinearMap, sub_smul, Algebra.algebraMap_eq_smul_one]
  abel

theorem apply_eq_zero_of_mem_limsupGrowthLeSubspace [IsUltrametricDist B] [CompleteSpace B] {U f : B →L[K] B} {a b : K} {r : ℝ}
    (hf : IsIdempotentElem f) (hUf : Commute U f) (hr : 0 ≤ r) (hab : r < ‖a - b‖)
    (hgr : ∀ s : ℝ, r < s → hasPowerGrowthLe (subScalarContinuousLinearMap U b * f) s) {v : B}
    (hv : v ∈ limsupGrowthLeSubspace U a r) : f v = 0 := by
  set δ := ‖a - b‖ with hδ
  have hδ0 : 0 < δ := hr.trans_lt hab
  have hba : b - a ≠ 0 := by
    intro h; rw [hδ, ← norm_neg, neg_sub, h, norm_zero] at hδ0; exact lt_irrefl 0 hδ0
  have hnba : ‖b - a‖ = δ := by rw [hδ, ← norm_neg, neg_sub]
  set s := (r + δ) / 2 with hs
  have hrs : r < s := by rw [hs]; linarith
  have hsδ : s < δ := by rw [hs]; linarith
  have hs0 : 0 < s := hr.trans_lt hrs
  set Z := -(b - a)⁻¹ • subScalarContinuousLinearMap U b with hZ
  have hsubf : Commute (subScalarContinuousLinearMap U b) f := hUf.sub_left (Algebra.commutes b f)
  have hZf : Commute Z f := (hsubf.smul_left _)
  have hZgr : hasPowerGrowthLe (Z * f) (s / δ) := by
    have := hasPowerGrowthLe_smul (-(b - a)⁻¹) (hgr s hrs)
    rw [norm_neg, norm_inv, hnba, ← smul_mul_assoc] at this
    rwa [div_eq_inv_mul]
  obtain ⟨Y, hYc, hY, hYgr⟩ := exists_neumann_series_on_idempotent hf hZf ((div_lt_one hδ0).mpr hsδ) hZgr
  have hsubaZ : subScalarContinuousLinearMap U a = (b - a) • (1 - Z) := by
    rw [hZ, subScalarContinuousLinearMap_eq U a b, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hba, neg_smul,
      one_smul, sub_neg_eq_add, add_comm]
  set W := (b - a)⁻¹ • Y with hW
  have hUZ : Commute U Z :=
    ((Commute.refl U).sub_right (Algebra.commutes b U).symm).smul_right _
  have hYU : Commute Y U := (hYc U hUZ hUf).symm
  have hYf : Commute Y f := (hYc f hZf.symm (Commute.refl f)).symm
  have hsubaf : Commute (subScalarContinuousLinearMap U a) f := hUf.sub_left (Algebra.commutes a f)
  have hWsub : Commute W (subScalarContinuousLinearMap U a) :=
    (hYU.sub_right (Algebra.commutes a Y).symm).smul_left _
  have hWf : Commute W f := hYf.smul_left _
  have hstep : W * subScalarContinuousLinearMap U a * f = f := by
    rw [hW, hsubaZ]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hba, one_smul]
    exact hY
  have hiter : ∀ n : ℕ, W ^ n * subScalarContinuousLinearMap U a ^ n * f = f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc W ^ (n + 1) * subScalarContinuousLinearMap U a ^ (n + 1) * f
          = W ^ n * subScalarContinuousLinearMap U a ^ n * (W * subScalarContinuousLinearMap U a * f) := by
            have h1 : Commute W (subScalarContinuousLinearMap U a ^ n) := hWsub.pow_right n
            rw [pow_succ, pow_succ]
            simp only [mul_assoc]
            rw [← mul_assoc W (subScalarContinuousLinearMap U a ^ n), h1.eq, mul_assoc]
        _ = f := by rw [hstep, ih]
  have hid2 : ∀ n : ℕ, (W * f) ^ n * f * subScalarContinuousLinearMap U a ^ n = W ^ n * subScalarContinuousLinearMap U a ^ n * f := by
    intro n
    rw [hWf.mul_pow, mul_assoc (W ^ n) (f ^ n) f, ← pow_succ, hf.pow_succ_eq, mul_assoc,
      ← (hsubaf.pow_left n).eq, ← mul_assoc]
  have hWf' : W * f = (b - a)⁻¹ • (Y * f) := by rw [hW, smul_mul_assoc]
  obtain ⟨CY, hCY⟩ := hasPowerGrowthLe_smul ((b - a)⁻¹) hYgr
  obtain ⟨Cv, hCv⟩ := hv s hrs
  have hCY0 := const_nonneg_of_norm_pow_le hCY
  rw [← hWf', norm_inv, hnba, mul_one] at hCY
  have hq0 : 0 ≤ s / δ := div_nonneg hs0.le hδ0.le
  have hq1 : s / δ < 1 := (div_lt_one hδ0).mpr hsδ
  clear_value s
  have hbound : ∀ n : ℕ, ‖f v‖ ≤ (CY * ‖f‖ * Cv) * (s / δ) ^ n := by
    intro n
    have hfv : f v = ((W * f) ^ n) (f ((subScalarContinuousLinearMap U a ^ n) v)) := by
      have := congrArg (fun T : B →L[K] B => T v) ((hid2 n).trans (hiter n))
      simp only [ContinuousLinearMap.mul_apply] at this
      exact this.symm
    rw [hfv]
    calc ‖((W * f) ^ n) (f ((subScalarContinuousLinearMap U a ^ n) v))‖
        ≤ ‖(W * f) ^ n‖ * (‖f‖ * ‖(subScalarContinuousLinearMap U a ^ n) v‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ (CY * δ⁻¹ ^ n) * (‖f‖ * (Cv * s ^ n)) := by
          gcongr
          · exact hCY n
          · exact hCv n
      _ = (CY * ‖f‖ * Cv) * (s / δ) ^ n := by rw [div_pow, inv_pow]; ring
  have hlim : Filter.Tendsto (fun n : ℕ => (CY * ‖f‖ * Cv) * (s / δ) ^ n) Filter.atTop
      (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (CY * ‖f‖ * Cv)
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim hbound)

theorem operatorGrowth_mem_slow [IsUltrametricDist B] {U f : B →L[K] B} {a b : K} {r : ℝ}
    (hf : IsIdempotentElem f) (hUf : Commute U f) (hab : ‖a - b‖ ≤ r)
    (hgr : ∀ s : ℝ, r < s → hasPowerGrowthLe (subScalarContinuousLinearMap U b * f) s) (v : B) : f v ∈ limsupGrowthLeSubspace U a r := by
  intro s hs
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hab
  have hs0 : 0 ≤ s := hr0.trans hs.le
  have hsubf : Commute (subScalarContinuousLinearMap U b) f := hUf.sub_left (Algebra.commutes b f)
  have h2 : hasPowerGrowthLe ((b - a) • f) (‖b - a‖ * 1) := hasPowerGrowthLe_smul _ (hasPowerGrowthLe_idem hf)
  have hc : Commute (subScalarContinuousLinearMap U b * f) ((b - a) • f) :=
    (hsubf.mul_left (Commute.refl f)).smul_right _
  have hsum := hasPowerGrowthLe_add hc (hgr s hs) h2 hs0 (by positivity)
  have hmax : max s (‖b - a‖ * 1) = s := by
    rw [mul_one, ← norm_neg, neg_sub]; exact max_eq_left (hab.trans hs.le)
  rw [hmax] at hsum
  have heq : subScalarContinuousLinearMap U b * f + (b - a) • f = subScalarContinuousLinearMap U a * f := by
    rw [subScalarContinuousLinearMap_eq U a b, add_mul, smul_one_mul]
  rw [heq] at hsum
  obtain ⟨C, hC⟩ := hsum
  refine ⟨C * ‖f‖ * ‖v‖, fun n => ?_⟩
  have hsubaf : Commute (subScalarContinuousLinearMap U a) f := hUf.sub_left (Algebra.commutes a f)
  have hid : (subScalarContinuousLinearMap U a) ^ n * f = (subScalarContinuousLinearMap U a * f) ^ n * f := by
    rw [hsubaf.mul_pow, mul_assoc, ← pow_succ, hf.pow_succ_eq]
  calc ‖((subScalarContinuousLinearMap U a) ^ n) (f v)‖ = ‖((subScalarContinuousLinearMap U a * f) ^ n * f) v‖ := by
        rw [← hid]; rfl
    _ ≤ ‖(subScalarContinuousLinearMap U a * f) ^ n * f‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖(subScalarContinuousLinearMap U a * f) ^ n‖ * ‖f‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ((C * s ^ n) * ‖f‖) * ‖v‖ := by gcongr; exact hC n
    _ = C * ‖f‖ * ‖v‖ * s ^ n := by ring

section main

variable [IsUltrametricDist K] [IsAlgClosed K] [IsUltrametricDist B] [CompleteSpace B]

theorem range_sum_eq_limsupGrowthLeSubspace {U V : B →L[K] B} {P : K[X]} {c : K} (h : approxPolynomialRelation U V P c)
    {n : ℕ} {f : Fin n → B →L[K] B} {b : Fin n → K}
    (hp : isIdempotentClusterDecomposition U 1 P ‖c‖ (normRootRadius c P.natDegree) n f b) (a : K) :
    LinearMap.range ((∑ i ∈ Finset.univ.filter (fun i => ‖b i - a‖ ≤ normRootRadius c P.natDegree), f i :
      B →L[K] B) : B →ₗ[K] B) = limsupGrowthLeSubspace U a (normRootRadius c P.natDegree) := by
  obtain ⟨hi, -, hs, hcomm, -, hgr, -⟩ := hp
  have hr0 : 0 ≤ normRootRadius c P.natDegree := Real.rpow_nonneg (norm_nonneg c) _
  have hUf : ∀ i, Commute U (f i) := fun i => hcomm i U (Commute.refl U) (Commute.one_right U)
  ext v
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i hi' => operatorGrowth_mem_slow (hi i) (hUf i)
      (by rw [norm_sub_rev]; exact (Finset.mem_filter.mp hi').2) (hgr i) w
  · intro hv
    refine ⟨v, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.sum_apply]
    have hv1 : v = ∑ i, f i v := by rw [← ContinuousLinearMap.sum_apply, hs]; rfl
    rw [Finset.sum_filter_of_ne]
    · exact hv1.symm
    · intro i _ hne
      by_contra hfar
      exact hne (apply_eq_zero_of_mem_limsupGrowthLeSubspace (hi i) (hUf i) hr0 (by rw [norm_sub_rev]; exact not_le.mp hfar)
        (hgr i) hv)

open Classical in
theorem root_cluster_splitting {U V : B →L[K] B} {P : K[X]} {c : K} (h : approxPolynomialRelation U V P c)
    (R : Finset K) (hR : isRootClusterRepresentatives P (normRootRadius c P.natDegree) R) :
    DirectSum.IsInternal (fun b : R => limsupGrowthLeSubspace U (b : K) (normRootRadius c P.natDegree)) ∧
      ∀ b ∈ R, IsClosed (limsupGrowthLeSubspace U b (normRootRadius c P.natDegree) : Set B) := by
  obtain ⟨n, f, b, hp⟩ := exists_idempotentClusterDecomposition_one h
  obtain ⟨hi, ho, hs, -, hb, -, -⟩ := id hp
  obtain ⟨-, hRex, hRuniq⟩ := hR
  have huniq : ∀ i, ∀ a ∈ R, ∀ a' ∈ R, ‖b i - a‖ ≤ normRootRadius c P.natDegree →
      ‖b i - a'‖ ≤ normRootRadius c P.natDegree → a = a' := by
    intro i a ha a' ha' h1 h2
    refine hRuniq a ha a' ha' ?_
    calc ‖a - a'‖ = ‖-(b i - a) + (b i - a')‖ := by congr 1; abel
      _ ≤ max ‖-(b i - a)‖ ‖b i - a'‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ normRootRadius c P.natDegree := by rw [norm_neg]; exact max_le h1 h2
  have hmul : ∀ a a' : K,
      (∑ i ∈ Finset.univ.filter (fun i => ‖b i - a‖ ≤ normRootRadius c P.natDegree), f i) *
        (∑ i ∈ Finset.univ.filter (fun i => ‖b i - a'‖ ≤ normRootRadius c P.natDegree), f i) =
      ∑ i ∈ Finset.univ.filter (fun i => ‖b i - a‖ ≤ normRootRadius c P.natDegree) ∩
        Finset.univ.filter (fun i => ‖b i - a'‖ ≤ normRootRadius c P.natDegree), f i :=
    fun a a' => sum_mul_sum_orthogonal_idempotents hi ho _ _
  have hidem : ∀ a : K, IsIdempotentElem
      (∑ i ∈ Finset.univ.filter (fun i => ‖b i - a‖ ≤ normRootRadius c P.natDegree), f i) := by
    intro a
    unfold IsIdempotentElem
    rw [hmul, Finset.inter_self]
  have hint := isInternal_range_orthogonal_idempotents
    (fun a : R => ∑ i ∈ Finset.univ.filter (fun i => ‖b i - (a : K)‖ ≤ normRootRadius c P.natDegree), f i)
    (fun a => hidem a)
    (fun a a' hne => by
      rw [hmul]
      refine Finset.sum_eq_zero fun i hi' => ?_
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi'
      exact (hne (Subtype.ext (huniq i a a.2 a' a'.2 hi'.1.2 hi'.2.2))).elim)
    (by
      rw [Finset.sum_coe_sort R
        (fun a => ∑ i ∈ Finset.univ.filter (fun i => ‖b i - a‖ ≤ normRootRadius c P.natDegree), f i)]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, ← hs]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨a0, ha0, hia0⟩ := hRex (b i) (hb i)
      rw [Finset.sum_eq_single_of_mem a0 ha0
        (fun a ha hne => if_neg fun hia => hne (huniq i a ha a0 ha0 hia hia0)), if_pos hia0])
  have key : (fun a : R => limsupGrowthLeSubspace U (a : K) (normRootRadius c P.natDegree)) =
      fun a : R => LinearMap.range ((∑ i ∈ Finset.univ.filter
        (fun i => ‖b i - (a : K)‖ ≤ normRootRadius c P.natDegree), f i : B →L[K] B) : B →ₗ[K] B) :=
    funext fun a => (range_sum_eq_limsupGrowthLeSubspace h hp a).symm
  refine ⟨?_, fun a _ => ?_⟩
  · rw [key]
    convert hint
  · rw [← range_sum_eq_limsupGrowthLeSubspace h hp a]
    exact isClosed_range_of_isIdempotentElem (hidem a)

theorem limsupGrowthLeSubspace_eq_geometricGrowthSubspace {U V : B →L[K] B} {P : K[X]} {c : K} (h : approxPolynomialRelation U V P c) (hc : c ≠ 0)
    (a : K) (ha : a ∈ P.roots) :
    limsupGrowthLeSubspace U a (normRootRadius c P.natDegree) = geometricGrowthSubspace U a (normRootRadius c P.natDegree) := by
  obtain ⟨n, f, b, hp⟩ := exists_idempotentClusterDecomposition_one h
  obtain ⟨hi, -, hs, hcomm, -, hgr, hlow⟩ := hp
  obtain ⟨-, hV, -, hP, -, -, hPU⟩ := h
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hm : 0 < P.natDegree := by
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
    · exfalso
      rw [eq_one_of_monic_natDegree_zero hP h0, roots_one] at ha
      exact Multiset.notMem_zero a ha
    · exact h0
  have hr0 : 0 < normRootRadius c P.natDegree := Real.rpow_pos_of_pos hc0 _
  have hrm : normRootRadius c P.natDegree ^ P.natDegree = ‖c‖ := by
    rw [normRootRadius, one_div, Real.rpow_inv_natCast_pow (norm_nonneg c) hm.ne']
  have hUf : ∀ i, Commute U (f i) := fun i => hcomm i U (Commute.refl U) (Commute.one_right U)
  apply le_antisymm
  · intro v hv
    have hv1 : v = ∑ i, f i v := by rw [← ContinuousLinearMap.sum_apply, hs]; rfl
    rw [hv1]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hfar : normRootRadius c P.natDegree < ‖a - b i‖
    · rw [apply_eq_zero_of_mem_limsupGrowthLeSubspace (hi i) (hUf i) hr0.le hfar (hgr i) hv]
      exact Submodule.zero_mem _
    · have hnear : ‖a - b i‖ ≤ normRootRadius c P.natDegree := not_lt.mp hfar
      rcases hlow hc0 i with ⟨ρ, hρ, hρgr⟩ | ⟨hfi, hall⟩
      · apply tame_of_gr (hi i) (hUf i)
        have hsubf : Commute (subScalarContinuousLinearMap U (b i)) (f i) :=
          (hUf i).sub_left (Algebra.commutes (b i) (f i))
        have h2 : hasPowerGrowthLe ((b i - a) • f i) (‖b i - a‖ * 1) :=
          hasPowerGrowthLe_smul _ (hasPowerGrowthLe_idem (hi i))
        have hc' : Commute (subScalarContinuousLinearMap U (b i) * f i) ((b i - a) • f i) :=
          ((hsubf.symm.mul_right (Commute.refl (f i))).smul_left _).symm
        have hsum := hasPowerGrowthLe_add hc' (hρgr _ hρ) h2 hr0.le (by positivity)
        have hmax : max (normRootRadius c P.natDegree) (‖b i - a‖ * 1) = normRootRadius c P.natDegree := by
          rw [mul_one, norm_sub_rev]; exact max_eq_left hnear
        rw [hmax] at hsum
        have heq : subScalarContinuousLinearMap U (b i) * f i + (b i - a) • f i = subScalarContinuousLinearMap U a * f i := by
          rw [subScalarContinuousLinearMap_eq U a (b i), add_mul, smul_one_mul]
        rwa [heq] at hsum
      · rw [hfi]
        apply tame_of_gr IsIdempotentElem.one (Commute.one_right U)
        rw [mul_one]
        refine hasPowerGrowthLe_sub_of_roots_near hP hm a (fun x hx => ?_) hr0 ?_
        · calc ‖x - a‖ = ‖(x - b i) + (b i - a)‖ := by rw [sub_add_sub_cancel]
            _ ≤ max ‖x - b i‖ ‖b i - a‖ := IsUltrametricDist.norm_add_le_max _ _
            _ ≤ normRootRadius c P.natDegree :=
              max_le (hall x hx) (by rw [norm_sub_rev]; exact hnear)
        · rw [hPU, norm_smul, hrm]
          calc ‖c‖ * ‖V‖ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hV (norm_nonneg _)
            _ = ‖c‖ := mul_one _
  · intro v hv s hs
    obtain ⟨C, hC⟩ := hv
    have hC0 : 0 ≤ C := by
      have h0 := hC 0
      rw [pow_zero, pow_zero, mul_one] at h0
      exact (norm_nonneg _).trans h0
    exact ⟨C, fun n => (hC n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hs.le n) hC0)⟩

end main

theorem rootClusterSplitting_holds : rootClusterSplitting := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h R hR => root_cluster_splitting h R hR

theorem main_inv : rootClusterSummandsStable := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ v hv =>
  limsupGrowthLeSubspace_invariant h _ _ v hv

theorem main_tame : rootClusterSummandsPowerGrowth := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hc a ha =>
  limsupGrowthLeSubspace_eq_geometricGrowthSubspace h hc a ha

theorem main_reps : rootClusterRepresentativesExist := by
  intro K _ _ P r hr
  classical
  suffices H : ∀ S : Finset K, ∃ R : Finset K, R ⊆ S ∧ (∀ a ∈ S, ∃ b ∈ R, ‖a - b‖ ≤ r) ∧
      (∀ b ∈ R, ∀ b' ∈ R, ‖b - b'‖ ≤ r → b = b') by
    obtain ⟨R, hRS, hcov, huniq⟩ := H P.roots.toFinset
    exact ⟨R, fun b hb => Multiset.mem_toFinset.mp (hRS hb),
      fun a ha => hcov a (Multiset.mem_toFinset.mpr ha), huniq⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, fun a ha => by simp at ha, fun b hb => by simp at hb⟩
  | insert x S hx ih =>
    obtain ⟨R, hRS, hcov, huniq⟩ := ih
    by_cases hnear : ∃ b ∈ R, ‖x - b‖ ≤ r
    · refine ⟨R, hRS.trans (Finset.subset_insert _ _), fun a ha => ?_, huniq⟩
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]; exact hnear
      · exact hcov a h
    · push_neg at hnear
      refine ⟨insert x R, Finset.insert_subset_insert _ hRS, fun a ha => ?_,
        fun b hb b' hb' hbb => ?_⟩
      · rcases Finset.mem_insert.mp ha with h | h
        · refine ⟨x, Finset.mem_insert_self _ _, ?_⟩
          rw [h, sub_self, norm_zero]; exact hr
        · obtain ⟨b, hb, hab⟩ := hcov a h
          exact ⟨b, Finset.mem_insert_of_mem hb, hab⟩
      · rcases Finset.mem_insert.mp hb with h1 | h1 <;>
          rcases Finset.mem_insert.mp hb' with h2 | h2
        · rw [h1, h2]
        · rw [h1] at hbb; exact absurd hbb (not_le.mpr (hnear b' h2))
        · rw [h2, norm_sub_rev] at hbb; exact absurd hbb (not_le.mpr (hnear b h1))
        · exact huniq b h1 b' h2 hbb

theorem twoClusterExample_holds : twoClusterExample := twoClusterExample_of_diagonal_operators

end

end AbsoluteGrothendieck
