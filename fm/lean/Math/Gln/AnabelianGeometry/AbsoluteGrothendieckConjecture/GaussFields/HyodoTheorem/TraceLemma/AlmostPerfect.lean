import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.TwistingRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.GaussProperty
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.NewtonMethod

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.KummerTowerAverages AbsoluteGrothendieck.GaussFields.AlmostPurity₂

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]
  [IsUltrametricDist CC]

def constantsAdjoinRoots (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) : Subfield CC :=
  Subfield.closure ((S.C' : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2))

theorem exists_mvPolynomial_eval_roots_of_mem_closure (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (hr : isGaussVariableRootSystem S r)
    {z : CC}
    (hz : z ∈ Subring.closure ((S.C' : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2))) :
    ∃ (M : ℕ) (Q : MvPolynomial (Fin S.g) S.C'),
      z = MvPolynomial.eval₂ S.C'.subtype (fun i => r i M) Q := by
  have hle : Subring.closure ((S.C' : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2)) ≤
      (Algebra.adjoin S.C' (Set.range (fun q : Fin S.g × ℕ => r q.1 q.2))).toSubring := by
    rw [Subring.closure_le]
    refine Set.union_subset (fun c hc => ?_) (fun z hz => Algebra.subset_adjoin hz)
    exact (Algebra.adjoin S.C' _).algebraMap_mem ⟨c, hc⟩
  have hz' := hle hz
  rw [Subalgebra.mem_toSubring, Algebra.adjoin_range_eq_range_aeval] at hz'
  obtain ⟨Q, hQ⟩ := hz'
  obtain ⟨M, Q', h⟩ := gauss_fam S Q
  refine ⟨M, Q', ?_⟩
  rw [← hQ]
  exact h r hr

theorem norm_coeff_le_mvPolynomialGaussNorm (S : gaussFieldSetting p CC) (Q : MvPolynomial (Fin S.g) S.C')
    (m : Fin S.g →₀ ℕ) : ‖((Q.coeff m : S.C') : CC)‖ ≤ mvPolynomialGaussNorm Q := by
  classical
  by_cases h : m ∈ Q.support
  · unfold mvPolynomialGaussNorm
    have := Finset.le_sup (f := fun e => ‖((Q.coeff e : S.C') : CC)‖₊) h
    exact_mod_cast this
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 h]
    simp only [ZeroMemClass.coe_zero, norm_zero]
    unfold mvPolynomialGaussNorm; exact NNReal.coe_nonneg _

theorem exists_constant_mvPolynomialGaussNorm_eq (S : gaussFieldSetting p CC) (Q : MvPolynomial (Fin S.g) S.C') :
    ∃ c ∈ S.C', mvPolynomialGaussNorm Q = ‖c‖ := by
  classical
  unfold mvPolynomialGaussNorm
  rcases Q.support.eq_empty_or_nonempty with h | h
  · exact ⟨0, S.C'.zero_mem, by simp [h]⟩
  · obtain ⟨m, -, hmax⟩ := Finset.exists_mem_eq_sup Q.support h
      (fun m => ‖((Q.coeff m : S.C') : CC)‖₊)
    exact ⟨((Q.coeff m : S.C') : CC), (Q.coeff m).2, by rw [hmax]; rfl⟩

theorem exists_constant_norm_eq_of_mem_closure_roots (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (hr : isGaussVariableRootSystem S r)
    {z : CC}
    (hz : z ∈ Subring.closure ((S.C' : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2))) :
    ∃ c ∈ S.C', ‖z‖ = ‖c‖ := by
  obtain ⟨M, Q, rfl⟩ := exists_mvPolynomial_eval_roots_of_mem_closure S r hr hz
  rw [gaussPropertyAllLevelsAt_thm S r hr M Q]
  exact exists_constant_mvPolynomialGaussNorm_eq S Q

theorem constantsAdjoinRoots_val (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (hr : isGaussVariableRootSystem S r)
    {x : CC} (hx : x ∈ constantsAdjoinRoots S r) : ∃ c ∈ S.C', ‖x‖ = ‖c‖ := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  obtain ⟨c1, hc1, h1⟩ := exists_constant_norm_eq_of_mem_closure_roots S r hr hy
  obtain ⟨c2, hc2, h2⟩ := exists_constant_norm_eq_of_mem_closure_roots S r hr hz
  exact ⟨c1 / c2, S.C'.div_mem hc1 hc2, by rw [norm_div, norm_div, h1, h2]⟩

theorem constantsAdjoinRoots_le_K (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) :
    constantsAdjoinRoots S r ≤ baseAdjoinAllRoots S r := by
  apply Subfield.closure_le.2
  refine Set.union_subset (fun c hc => ?_) (fun z hz => Subfield.subset_closure (Or.inr hz))
  apply Subfield.subset_closure
  left
  rw [S.FF0_eq]
  exact subset_closure (Subfield.subset_closure (Or.inl hc))

theorem baseAdjoinAllRoots_subset_closure (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC)
    (hr : isGaussVariableRootSystem S r) :
    (baseAdjoinAllRoots S r : Set CC) ⊆ closure (constantsAdjoinRoots S r : Set CC) := by
  have hle : baseAdjoinAllRoots S r ≤ (constantsAdjoinRoots S r).topologicalClosure := by
    apply Subfield.closure_le.2
    refine Set.union_subset ?_ (fun z hz => (constantsAdjoinRoots S r).le_topologicalClosure
      (Subfield.subset_closure (Or.inr hz)))
    rw [S.FF0_eq]
    apply closure_mono
    apply Subfield.closure_le.2
    refine Set.union_subset (fun c hc => Subfield.subset_closure (Or.inl hc)) ?_
    rintro _ ⟨i, rfl⟩
    apply Subfield.subset_closure
    right
    exact ⟨(i, 0), (hr i).1⟩
  exact hle

theorem norm_add_pow_prime_sub_le {A B : CC} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖(A + B) ^ p - A ^ p - B ^ p‖ ≤ ‖(p : CC)‖ := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.one_lt; omega⟩
  have e : (A + B) ^ p - A ^ p - B ^ p =
      ∑ i ∈ Finset.range q, A ^ (i + 1) * B ^ (p - (i + 1)) * (p.choose (i + 1) : CC) := by
    rw [add_pow, hq, Finset.sum_range_succ, Finset.sum_range_succ']
    simp
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  obtain ⟨m, hm⟩ := hp.out.dvd_choose_self (Nat.succ_ne_zero i) (by omega)
  rw [hm, Nat.cast_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 : ‖A‖ ^ (i + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hA
  have h2 : ‖B‖ ^ (p - (i + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg _) hB
  have h3 : ‖(m : CC)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one CC m
  calc ‖A‖ ^ (i + 1) * ‖B‖ ^ (p - (i + 1)) * (‖(p : CC)‖ * ‖(m : CC)‖)
      ≤ 1 * 1 * (‖(p : CC)‖ * 1) := by gcongr
    _ = ‖(p : CC)‖ := by ring

theorem norm_sum_pow_prime_sub_le {ι : Type*} (s : Finset ι) (u : ι → CC) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) :
    ‖(∑ i ∈ s, u i) ^ p - ∑ i ∈ s, u i ^ p‖ ≤ ‖(p : CC)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.out.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : ‖∑ i ∈ s, u i‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      zero_le_one (fun i hi => hu i (Finset.mem_insert_of_mem hi))
    have h1 := norm_add_pow_prime_sub_le (p := p) (hu a (Finset.mem_insert_self a s)) hs
    have h2 := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
    have e : (u a + ∑ i ∈ s, u i) ^ p - (u a ^ p + ∑ i ∈ s, u i ^ p) =
        ((u a + ∑ i ∈ s, u i) ^ p - u a ^ p - (∑ i ∈ s, u i) ^ p) +
          ((∑ i ∈ s, u i) ^ p - ∑ i ∈ s, u i ^ p) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem isGaussVariableRootSystem_norm_le_one (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC)
    (hr : isGaussVariableRootSystem S r) (i : Fin S.g) (n : ℕ) : ‖r i n‖ ≤ 1 := by
  classical
  have h := gaussPropertyAllLevelsAt_thm S r hr n (MvPolynomial.X i)
  rw [MvPolynomial.eval₂_X] at h
  rw [h]
  unfold mvPolynomialGaussNorm
  rw [MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X]
  simp

theorem frobenius_exists_norm_sub_pow_prime_le (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC)
    (hr : isGaussVariableRootSystem S r) {w : CC}
    (hw : w ∈ Subring.closure ((S.C' : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2)))
    (hw1 : ‖w‖ ≤ 1) :
    ∃ W ∈ constantsAdjoinRoots S r, ‖W‖ ≤ 1 ∧ ‖w - W ^ p‖ ≤ ‖(p : CC)‖ := by
  classical
  obtain ⟨M, Q, rfl⟩ := exists_mvPolynomial_eval_roots_of_mem_closure S r hr hw
  have hgn : mvPolynomialGaussNorm Q ≤ 1 := by rw [← gaussPropertyAllLevelsAt_thm S r hr M Q]; exact hw1
  have hc : ∀ m, ‖((Q.coeff m : S.C') : CC)‖ ≤ 1 := fun m => (norm_coeff_le_mvPolynomialGaussNorm S Q m).trans hgn
  haveI := S.C'_algClosed
  have hroot : ∀ m : Fin S.g →₀ ℕ, ∃ d : S.C', d ^ p = Q.coeff m :=
    fun m => IsAlgClosed.exists_pow_nat_eq (Q.coeff m) hp.out.pos
  choose d hdp using hroot
  have hd1 : ∀ m, ‖((d m : S.C') : CC)‖ ≤ 1 := by
    intro m
    have h1 : ‖((d m : S.C') : CC)‖ ^ p ≤ 1 := by
      rw [← norm_pow, ← SubmonoidClass.coe_pow, hdp m]; exact hc m
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h1
  have hrn := isGaussVariableRootSystem_norm_le_one S r hr
  set u : (Fin S.g →₀ ℕ) → CC := fun m => ((d m : S.C') : CC) * ∏ i, r i (M + 1) ^ m i
  have hu1 : ∀ m, ‖u m‖ ≤ 1 := by
    intro m
    rw [norm_mul, norm_prod]
    exact mul_le_one₀ (hd1 m) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hrn i (M + 1))))
  have hup : ∀ m, u m ^ p = ((Q.coeff m : S.C') : CC) * ∏ i, r i M ^ m i := by
    intro m
    simp only [u]
    rw [mul_pow, ← Finset.prod_pow, ← SubmonoidClass.coe_pow, hdp m]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← pow_mul, mul_comm, pow_mul, (hr i).2 M]
  refine ⟨∑ m ∈ Q.support, u m, ?_, ?_, ?_⟩
  · refine (constantsAdjoinRoots S r).sum_mem (fun m _ => (constantsAdjoinRoots S r).mul_mem
      (Subfield.subset_closure (Or.inl (d m).2)) ((constantsAdjoinRoots S r).prod_mem (fun i _ =>
        (constantsAdjoinRoots S r).pow_mem (Subfield.subset_closure (Or.inr ⟨(i, M + 1), rfl⟩)) _)))
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun m _ => hu1 m)
  · have hsum : MvPolynomial.eval₂ S.C'.subtype (fun i => r i M) Q = ∑ m ∈ Q.support, u m ^ p := by
      rw [CompatibilityTheory.MvPolynomial.eval₂_eq']
      exact Finset.sum_congr rfl (fun m _ => (hup m).symm)
    rw [hsum, norm_sub_rev]
    exact norm_sum_pow_prime_sub_le Q.support u (fun m _ => hu1 m)

theorem ratFuncPullbackAbsValue_of_ne {z : CC} (hz : z ≠ 0) :
    negLogNormValuation p CC z = ((-Real.logb p ‖z‖ : ℝ) : WithTop ℝ) := by
  simp [negLogNormValuation, hz]

theorem ratFuncPullbackAbsValue_nonneg_iff (z : CC) : 0 ≤ negLogNormValuation p CC z ↔ ‖z‖ ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  by_cases hz : z = 0
  · simp [hz]
  rw [ratFuncPullbackAbsValue_of_ne hz, show (0 : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ) from rfl, WithTop.coe_le_coe,
    neg_nonneg, Real.logb_nonpos_iff hp1 (norm_pos_iff.2 hz)]

theorem ratFuncPullbackAbsValue_ge_one {z : CC} (h : ‖z‖ ≤ (p : ℝ)⁻¹) :
    ((1 : ℝ) : WithTop ℝ) ≤ negLogNormValuation p CC z := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  by_cases hz : z = 0
  · simp [hz]
  rw [ratFuncPullbackAbsValue_of_ne hz, WithTop.coe_le_coe, le_neg,
    Real.logb_le_iff_le_rpow hp1 (norm_pos_iff.2 hz), Real.rpow_neg_one]
  exact h

theorem rootFieldPthPowerProperty_holds : rootFieldPthPowerProperty := by
  intro p hpf CC _ _ _ _ _ S ε r κ hK
  have hr : isGaussVariableRootSystem S r := fun i => (hK.2 i).1
  have hpn : ‖(p : CC)‖ = (p : ℝ)⁻¹ := S.norm_p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpf.out.one_lt
  have hpinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  have hpinv0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  refine ⟨?_, 1, one_pos, ?_⟩
  · intro x hx hx0
    obtain ⟨x', hx'L, hd⟩ :=
      Metric.mem_closure_iff.1 (baseAdjoinAllRoots_subset_closure S r hr hx) ‖x‖ (norm_pos_iff.2 hx0)
    rw [dist_eq_norm] at hd
    have hnx' : ‖x'‖ = ‖x‖ := by
      have := norm_add_eq_left_of_norm_lt (x := x) (y := -(x - x')) (by rw [norm_neg]; exact hd)
      rwa [neg_sub, add_sub_cancel] at this
    obtain ⟨c, hc, hcn⟩ := constantsAdjoinRoots_val S r hr hx'L
    have hc0 : c ≠ 0 := by
      intro h; rw [h, norm_zero, hnx'] at hcn; exact hx0 (norm_eq_zero.1 hcn)
    exact ⟨c, hc, by rw [ratFuncPullbackAbsValue_of_ne hc0, ratFuncPullbackAbsValue_of_ne hx0, ← hcn, hnx']⟩
  · intro a haK hva
    have ha1 : ‖a‖ ≤ 1 := (ratFuncPullbackAbsValue_nonneg_iff a).1 hva
    suffices H : ∃ y ∈ constantsAdjoinRoots S r, ‖y‖ ≤ 1 ∧ ‖a - y ^ p‖ ≤ (p : ℝ)⁻¹ by
      obtain ⟨y, hyL, hy1, hyd⟩ := H
      exact ⟨y, constantsAdjoinRoots_le_K S r hyL, (ratFuncPullbackAbsValue_nonneg_iff y).2 hy1, ratFuncPullbackAbsValue_ge_one hyd⟩
    obtain ⟨x', hx'L, hd⟩ :=
      Metric.mem_closure_iff.1 (baseAdjoinAllRoots_subset_closure S r hr haK) _ hpinv0
    rw [dist_eq_norm] at hd
    by_cases hx0 : x' = 0
    · refine ⟨0, (constantsAdjoinRoots S r).zero_mem, by simp, ?_⟩
      rw [zero_pow hpf.out.ne_zero, sub_zero]
      rw [hx0, sub_zero] at hd
      exact hd.le
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 hx'L
    have hz0 : z ≠ 0 := by rintro rfl; rw [div_zero] at hyz; exact hx0 hyz.symm
    obtain ⟨c2, hc2, hzc⟩ := exists_constant_norm_eq_of_mem_closure_roots S r hr hz
    have hc20 : c2 ≠ 0 := by
      intro h; rw [h, norm_zero] at hzc; exact hz0 (norm_eq_zero.1 hzc)
    have hc2i : c2⁻¹ ∈ Subring.closure ((S.C' : Set CC) ∪
        Set.range (fun q : Fin S.g × ℕ => r q.1 q.2)) :=
      Subring.subset_closure (Or.inl (S.C'.inv_mem hc2))
    have hy' := Subring.mul_mem _ hy hc2i
    have hz' := Subring.mul_mem _ hz hc2i
    have hz'1 : ‖z * c2⁻¹‖ = 1 := by
      rw [norm_mul, norm_inv, hzc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hc20)]
    have hz'0 : z * c2⁻¹ ≠ 0 := norm_ne_zero_iff.1 (by rw [hz'1]; exact one_ne_zero)
    have hx'eq : x' = (y * c2⁻¹) / (z * c2⁻¹) := by
      rw [← hyz, mul_div_mul_right _ _ (inv_ne_zero hc20)]
    have hx'1 : ‖x'‖ ≤ 1 := by
      have e : x' = a + -(a - x') := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ha1 (by rw [norm_neg]; exact hd.le.trans hpinv))
    have hy'1 : ‖y * c2⁻¹‖ ≤ 1 := by
      have e : y * c2⁻¹ = x' * (z * c2⁻¹) := by rw [hx'eq, div_mul_cancel₀ _ hz'0]
      rw [e, norm_mul, hz'1, mul_one]; exact hx'1
    obtain ⟨Y, hYL, hY1, hYd⟩ := frobenius_exists_norm_sub_pow_prime_le S r hr hy' hy'1
    obtain ⟨Z, hZL, hZ1, hZd⟩ := frobenius_exists_norm_sub_pow_prime_le S r hr hz' hz'1.le
    rw [hpn] at hYd hZd
    have hZp : ‖Z ^ p‖ = 1 := by
      have := norm_add_eq_left_of_norm_lt (x := z * c2⁻¹) (y := -(z * c2⁻¹ - Z ^ p))
        (by rw [norm_neg, hz'1]; exact hZd.trans_lt (inv_lt_one_of_one_lt₀ hp1))
      rwa [neg_sub, add_sub_cancel, hz'1] at this
    have hZ0 : Z ≠ 0 := by
      rintro rfl; rw [zero_pow hpf.out.ne_zero, norm_zero] at hZp; exact zero_ne_one hZp
    have hZn : ‖Z‖ = 1 := by
      rw [norm_pow] at hZp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpf.out.ne_zero).1 hZp
    refine ⟨Y / Z, (constantsAdjoinRoots S r).div_mem hYL hZL, by rw [norm_div, hZn, div_one]; exact hY1, ?_⟩
    have hZp0 : Z ^ p ≠ 0 := pow_ne_zero _ hZ0
    have e : a - (Y / Z) ^ p = (a - x') + ((y * c2⁻¹ - Y ^ p) * Z ^ p +
        Y ^ p * (Z ^ p - z * c2⁻¹)) / (z * c2⁻¹ * Z ^ p) := by
      rw [hx'eq, div_pow]
      field_simp
      ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd.le ?_)
    rw [norm_div, norm_mul, hz'1, hZp, one_mul, div_one]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, hZp, mul_one]; exact hYd
    · rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hY1)).trans ?_
      rw [norm_sub_rev]; exact hZd

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
