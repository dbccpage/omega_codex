import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.SeriesBounds

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries Series

variable {σ τ K B B' : Type} [Fintype σ] [Fintype τ] [NormedField K] [IsUltrametricDist K]
  [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [NormOneClass B] [CompleteSpace B]
  [NormedCommRing B'] [NormedAlgebra K B'] {f h : MvPowerSeries σ K} {F : σ → MvPowerSeries τ K}
  {a b : σ → B} {M N r : ℝ}

open WithPiTopology in
omit [Fintype τ] in
theorem pderiv_subst {Q : Type} [CommRing Q] {F : σ → MvPowerSeries τ Q}
    (hF : ∀ i, constantCoeff (F i) = 0) (f : MvPowerSeries σ Q) (j : τ) :
    pderiv j (subst F f) = ∑ i, subst F (pderiv i f) * pderiv j (F i) := by
  classical
  let : UniformSpace Q := ⊥
  have hs := hasSubst_of_constantCoeff_zero hF
  have hc {ι : Type} (i : ι) : Continuous fun f : MvPowerSeries ι Q => pderiv i f :=
    continuous_pi fun d =>
      ((continuous_coeff Q _).mul continuous_const).congr fun f => (coeff_pderiv f d).symm
  refine denseRange_toMvPowerSeries.induction_on f (isClosed_eq ((hc j).comp (continuous_subst hs))
    (continuous_finsetSum _ fun i _ => ((continuous_subst hs).comp (hc i)).mul continuous_const))
    fun q => ?_
  simp only [pderiv_coe, subst_coe]
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q q' hq hq' => simp only [map_add, hq, hq', add_mul, Finset.sum_add_distrib]
  | mul_X q i hq =>
    simp [hq, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, Pi.single_apply,
      apply_ite (MvPolynomial.aeval F)]

omit [Fintype σ] in
theorem BoundedBy.add (hf : BoundedBy M f) (hh : BoundedBy M h) : BoundedBy M (f + h) :=
  isBound_boundedBy.add hf hh

omit [Fintype σ] in
theorem BoundedBy.sub (hf : BoundedBy M f) (hh : BoundedBy M h) : BoundedBy M (f - h) :=
  isBound_boundedBy.sub hf hh

omit [Fintype σ] in
theorem BoundedBy.mul (hf : BoundedBy M f) (hh : BoundedBy N h) : BoundedBy (M * N) (f * h) :=
  isBound_boundedBy.mul hf hh

omit [Fintype τ] in
theorem BoundedBy.subst (hf : BoundedBy M f) (h0 : ∀ i, constantCoeff (F i) = 0)
    (hF : ∀ i, BoundedBy 1 (F i)) : BoundedBy M (subst F f) := by
  intro e
  rw [coeff_subst_eq_sum h0, ← mul_one M]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty (exponents_nonempty _)
    fun d _ => norm_mul_le_of_le (hf d) (isBound_boundedBy.monomial_of_one hF d e)

omit [Fintype σ] [IsUltrametricDist K] in
theorem BoundedBy.isConvergent (hf : BoundedBy M f) : IsConvergent f := fun _ h0 hr =>
  ⟨M, fun d => (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h0 hr.le)).trans (hf d)⟩

omit [Fintype σ] [IsUltrametricDist K] in
theorem IsConvergent.add (hf : IsConvergent f) (hh : IsConvergent h) : IsConvergent (f + h) := by
  intro r h0 hr
  obtain ⟨M, hM⟩ := hf r h0 hr
  obtain ⟨N, hN⟩ := hh r h0 hr
  exact ⟨M + N, fun d => by grw [map_add, norm_add_le, add_mul, hM d, hN d]⟩

omit [Fintype σ] [IsUltrametricDist K] in
theorem IsConvergent.sub (hf : IsConvergent f) (hh : IsConvergent h) : IsConvergent (f - h) := by
  rw [sub_eq_add_neg]
  exact hf.add (by simpa only [IsConvergent, map_neg, norm_neg] using hh)

omit [Fintype σ] in
theorem IsConvergent.mul (hf : IsConvergent f) (hh : IsConvergent h) : IsConvergent (f * h) := by
  classical
  intro r h0 hr
  obtain ⟨M, hM⟩ := hf r h0 hr
  obtain ⟨N, hN⟩ := hh r h0 hr
  refine ⟨M * N, fun d => ?_⟩
  rw [coeff_mul]
  refine norm_sum_mul_le ⟨(0, d), by simp⟩ (by positivity) fun e he => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 he, map_add, pow_add, norm_mul, mul_mul_mul_comm]
  exact mul_le_mul (hM _) (hN _) (by positivity) (le_trans (by positivity) (hM 0))

omit [Fintype σ] [IsUltrametricDist K] in
theorem IsConvergent.smul (hf : IsConvergent f) (c : K) : IsConvergent (c • f) := by
  intro r h0 hr
  obtain ⟨M, hM⟩ := hf r h0 hr
  exact ⟨‖c‖ * M, fun d => by grw [coeff_smul, norm_mul, mul_assoc, hM d]⟩

omit [Fintype σ] [IsUltrametricDist K] in
theorem IsConvergent.sum {J : Type} (s : Finset J) {f : J → MvPowerSeries σ K}
    (hf : ∀ j, IsConvergent (f j)) : IsConvergent (∑ j ∈ s, f j) :=
  Finset.sum_induction _ _ (fun _ _ => IsConvergent.add) (fun _ _ _ => ⟨0, by simp⟩)
    fun j _ => hf j

omit [Fintype τ] in
theorem IsConvergent.subst (hf : IsConvergent f) (h0 : ∀ i, constantCoeff (F i) = 0)
    (hF : ∀ i, BoundedBy 1 (F i)) : IsConvergent (subst F f) := by
  intro r hr0 hr
  obtain ⟨M, hM⟩ := hf r hr0 hr
  refine ⟨M, fun e => ?_⟩
  rw [coeff_subst_eq_sum h0]
  refine norm_sum_mul_le (exponents_nonempty _) (by positivity) fun d hd => ?_
  grw [norm_mul, isBound_boundedBy.monomial_of_one hF d e, mul_one,
    pow_le_pow_of_le_one hr0 hr.le (mem_exponents.1 hd), hM d]

omit [IsUltrametricDist K] in
theorem IsConvergent.hasSum (hf : IsConvergent f) (ha : ‖a‖ < 1) :
    HasSum (fun d : σ →₀ ℕ => coeff d f • ∏ i, a i ^ d i) (evalAt a f) :=
  (summable_norm_term hf ha).of_norm.hasSum

omit [IsUltrametricDist K] [IsUltrametricDist B] [NormOneClass B] [CompleteSpace B] in
theorem Series.evalAt_monomial (d : σ →₀ ℕ) (c : K) :
    evalAt a (monomial d c) = c • ∏ i, a i ^ d i := by
  rw [evalAt, tsum_eq_single d fun e he => by rw [coeff_monomial_ne he, zero_smul],
    coeff_monomial_same]

omit [IsUltrametricDist K] [IsUltrametricDist B] [NormOneClass B] [CompleteSpace B] in
theorem evalAt_C (c : K) : evalAt a (C c : MvPowerSeries σ K) = algebraMap K B c := by
  simpa [Algebra.smul_def] using evalAt_monomial (a := a) 0 c

omit [IsUltrametricDist K] [IsUltrametricDist B] [NormOneClass B] [CompleteSpace B] in
theorem evalAt_X (i : σ) : evalAt a (X i : MvPowerSeries σ K) = a i := by
  classical
  simp [X_def, evalAt_monomial, Finsupp.single_apply]

omit [IsUltrametricDist K] [IsUltrametricDist B] [NormOneClass B] [CompleteSpace B] in
theorem evalAt_origin : evalAt (0 : σ → B) f = algebraMap K B (constantCoeff f) := by
  rw [evalAt, tsum_eq_single 0]
  · simp [Algebra.smul_def]
  · intro d hd
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), smul_zero]

omit [IsUltrametricDist K] [IsUltrametricDist B] [NormOneClass B] [CompleteSpace B] in
theorem evalAt_smul (c : K) : evalAt a (c • f) = c • evalAt a f := by
  simp only [evalAt, coeff_smul, mul_smul, tsum_const_smul'']

omit [IsUltrametricDist K] in
theorem evalAt_add (hf : IsConvergent f) (hh : IsConvergent h) (ha : ‖a‖ < 1) :
    evalAt a (f + h) = evalAt a f + evalAt a h := by
  simpa only [evalAt, map_add, add_smul] using ((hf.hasSum ha).add (hh.hasSum ha)).tsum_eq

omit [IsUltrametricDist K] in
theorem evalAt_sub (hf : IsConvergent f) (hh : IsConvergent h) (ha : ‖a‖ < 1) :
    evalAt a (f - h) = evalAt a f - evalAt a h := by
  simpa only [evalAt, map_sub, sub_smul] using ((hf.hasSum ha).sub (hh.hasSum ha)).tsum_eq

omit [IsUltrametricDist K] in
theorem evalAt_mul (hf : IsConvergent f) (hh : IsConvergent h) (ha : ‖a‖ < 1) :
    evalAt a (f * h) = evalAt a f * evalAt a h := by
  classical
  have sf := summable_norm_term hf ha
  have sh := summable_norm_term hh ha
  have sfh := summable_mul_of_summable_norm sf sh
  simp only [evalAt]
  rw [sf.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal sh.of_norm sfh]
  refine tsum_congr fun d => ?_
  rw [coeff_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [← Finset.HasAntidiagonal.mem_antidiagonal.1 he, Finsupp.add_apply, pow_add,
    Finset.prod_mul_distrib, smul_mul_smul_comm]

omit [IsUltrametricDist K] in
theorem evalAt_sum {J : Type} (s : Finset J) {f : J → MvPowerSeries σ K}
    (hf : ∀ j, IsConvergent (f j)) (ha : ‖a‖ < 1) :
    evalAt a (∑ j ∈ s, f j) = ∑ j ∈ s, evalAt a (f j) := by
  simpa only [evalAt, map_sum, Finset.sum_smul] using
    (hasSum_sum (s := s) fun j _ => (hf j).hasSum ha).tsum_eq

theorem Series.evalAt_prod {J : Type} (s : Finset J) {f : J → MvPowerSeries σ K}
    (hf : ∀ j, BoundedBy 1 (f j)) (ha : ‖a‖ < 1) :
    evalAt a (∏ j ∈ s, f j) = ∏ j ∈ s, evalAt a (f j) := by
  induction s using Finset.cons_induction with
  | empty => simpa using evalAt_C (a := a) (1 : K)
  | cons j s hj ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      evalAt_mul (hf j).isConvergent (isBound_boundedBy.prod s hf).isConvergent ha, ih]

theorem Series.evalAt_pow (hf : BoundedBy 1 f) (ha : ‖a‖ < 1) (n : ℕ) :
    evalAt a (f ^ n) = evalAt a f ^ n := by
  simpa using evalAt_prod (Finset.range n) (fun _ => hf) ha

theorem evalAt_subst (hf : IsConvergent f) (h0 : ∀ i, constantCoeff (F i) = 0)
    (hF : ∀ i, BoundedBy 1 (F i)) {a : τ → B} (ha : ‖a‖ < 1) :
    evalAt a (subst F f) = evalAt (fun i => evalAt a (F i)) f := by
  obtain ⟨s, hs0, hs, has⟩ := exists_eq_mul_self (norm_nonneg a) ha
  have hm := isBound_boundedBy.monomial_of_one hF
  let G (d : σ →₀ ℕ) (e : τ →₀ ℕ) : B := (coeff d f * coeff e (∏ i, F i ^ d i)) • ∏ j, a j ^ e j
  have hG : Summable (Function.uncurry G) := by
    refine .of_norm_bounded ((summable_norm_coeff_mul_pow hf hs0 hs).mul_of_nonneg
      (summable_pow_degree τ hs0 hs) (fun _ => by positivity) fun _ => by positivity) ?_
    rintro ⟨d, e⟩
    refine (norm_term_le has.le _ e).trans ?_
    dsimp only
    obtain hde | hde := lt_or_ge e.degree d.degree
    · rw [coeff_prod_pow_eq_zero h0 hde, mul_zero, norm_zero, zero_mul]
      positivity
    · grw [norm_mul, hm d e, mul_one, mul_pow, mul_assoc, ← pow_le_pow_of_le_one hs0 hs.le hde]
  calc evalAt a (subst F f) = ∑' e, ∑' d, G d e :=
        tsum_congr fun e => ((hasSum_coeff_subst h0 f e).smul_const _).tsum_eq.symm
    _ = ∑' d, ∑' e, G d e := hG.tsum_comm
    _ = ∑' d : σ →₀ ℕ, evalAt a (coeff d f • ∏ i, F i ^ d i) := rfl
    _ = _ := tsum_congr fun d => by
        rw [evalAt_smul, evalAt_prod _ (fun i => isBound_boundedBy.pow_of_one (hF i) _) ha]
        simp only [evalAt_pow (hF _) ha]

omit [IsUltrametricDist K] in
theorem map_evalAt (φ : B →ₐ[K] B') (hφ : Continuous φ) (hf : IsConvergent f) (ha : ‖a‖ < 1) :
    φ (evalAt a f) = evalAt (φ ∘ a) f :=
  ((hf.hasSum ha).map φ hφ).tsum_eq.symm.trans (tsum_congr fun d => by simp)

omit [IsUltrametricDist K] [IsUltrametricDist B] [NormOneClass B] [CompleteSpace B] in
theorem evalAt_mem (A : Subring B) (hA : IsClosed (A : Set B))
    (hf : ∀ d, algebraMap K B (coeff d f) ∈ A) (ha : ∀ i, a i ∈ A) : evalAt a f ∈ A :=
  tsum_mem hA fun d => by
    rw [Algebra.smul_def]
    exact mul_mem (hf d) (prod_mem fun i _ => pow_mem (ha i) _)

omit [IsUltrametricDist K] [CompleteSpace B] in
theorem BoundedBy.norm_evalAt_le (hf : BoundedBy M f) (ha : ‖a‖ < 1) : ‖evalAt a f‖ ≤ M :=
  IsUltrametricDist.norm_tsum_le_of_forall_le fun d =>
    (norm_term_le ha.le _ d).trans (by simpa using hf d)

omit [IsUltrametricDist K] in
theorem Series.norm_evalAt_sub_le_of_terms (hf : IsConvergent f) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hM : ∀ d, ‖coeff d f • (∏ i, a i ^ d i - ∏ i, b i ^ d i)‖ ≤ M) :
    ‖evalAt a f - evalAt b f‖ ≤ M := by
  rw [← ((hf.hasSum ha).sub (hf.hasSum hb)).tsum_eq]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le (by simpa only [smul_sub] using hM)

omit [IsUltrametricDist K] in
theorem BoundedBy.norm_evalAt_sub_le (hf : BoundedBy M f) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ‖evalAt a f - evalAt b f‖ ≤ M * ‖a - b‖ := by
  have hP := isBound_norm K B
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf 0)
  have ha' (i : σ) : ‖a i‖ ≤ 1 := (norm_le_pi_norm a i).trans ha.le
  have hb' (i : σ) : ‖b i‖ ≤ 1 := (norm_le_pi_norm b i).trans hb.le
  refine norm_evalAt_sub_le_of_terms hf.isConvergent ha hb fun d =>
    hP.smul_prod_sub_prod (by positivity) (fun i => hP.pow_of_one (ha' i) _)
      (fun i => hP.pow_of_one (hb' i) _) _ (fun i => ?_) _
  grw [← hf d]
  exact hP.smul _ (hP.pow_sub_pow (ha' i) (hb' i) (norm_le_pi_norm (a - b) i) _)

omit [IsUltrametricDist K] [CompleteSpace B] in
theorem IsConvergent.exists_norm_evalAt_le (hf : IsConvergent f) (hr : r < 1) :
    ∃ M, ∀ a : σ → B, ‖a‖ ≤ r → ‖evalAt a f‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf _ (le_max_right r 0) (max_lt hr one_pos)
  exact ⟨M, fun a ha => IsUltrametricDist.norm_tsum_le_of_forall_le fun d =>
    (norm_term_le (le_max_of_le_left ha) _ d).trans (hM d)⟩

omit [IsUltrametricDist K] in
theorem Series.pderiv_log [CharZero K] (i : Unit) :
    pderiv i (PowerSeries.log K) = PowerSeries.mk fun n => (-1 : K) ^ n :=
  PowerSeries.derivative_log

omit [IsUltrametricDist K] in
theorem Series.isBounded_pderiv_log [CharZero K] (i : Unit) :
    IsBounded (pderiv i (PowerSeries.log K)) := by
  refine ⟨1, fun d => ?_⟩
  rw [pderiv_log, ← PowerSeries.coeff_def rfl]
  simp

omit [Fintype σ] [IsUltrametricDist K] in
theorem Series.subst_log_mul [CharZero K] (hf : constantCoeff f = 0) (hh : constantCoeff h = 0) :
    subst (fun _ => f + h + f * h) (PowerSeries.log K) =
      subst (fun _ => f) (PowerSeries.log K) + subst (fun _ => h) (PowerSeries.log K) := by
  have hfh : constantCoeff (f + h + f * h) = 0 := by simp [hf, hh]
  have const {u : MvPowerSeries σ K} (hu : constantCoeff u = 0) :
      constantCoeff (subst (fun _ => u) (PowerSeries.log K)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hu _ PowerSeries.constantCoeff_log
  have deriv {u : MvPowerSeries σ K} (hu : constantCoeff u = 0) (j : σ) :
      pderiv j (subst (fun _ => u) (PowerSeries.log K)) * (1 + u) = pderiv j u := by
    have hs := hasSubst_of_constantCoeff_zero fun _ : Unit => hu
    have e : pderiv () (PowerSeries.log K) * (1 + X ()) = 1 :=
      PowerSeries.derivative_log_mul_one_add_X
    apply_fun substAlgHom (R := K) hs at e
    rw [map_mul, map_add, map_one, substAlgHom_X, substAlgHom_apply] at e
    rw [pderiv_subst fun _ => hu, Fintype.sum_unique, mul_right_comm, e, one_mul]
  have unit : IsUnit (1 + (f + h + f * h)) := isUnit_iff_constantCoeff.2 (by simp [hf, hh])
  refine pderiv.ext (fun j => unit.mul_left_injective ?_) (by simp [const hf, const hh, const hfh])
  simp only [deriv hfh, map_add, Derivation.leibniz, smul_eq_mul]
  linear_combination -(1 + h) * deriv hf j - (1 + f) * deriv hh j

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
include p

omit [IsUltrametricDist K] in
theorem isConvergent_of_pderiv (hf : ∀ i, IsConvergent (pderiv i f)) : IsConvergent f := by
  intro r h0 hr
  obtain ⟨s, hs0, hs, rfl⟩ := exists_eq_mul_self h0 hr
  obtain ⟨N, hN, hk⟩ := exists_pow_le_mul_norm K p hs0 hs
  choose M hM using fun i => hf i s hs0 hs
  obtain ⟨L, hL, hML⟩ := (Set.finite_range fun i => N * M i).bddAbove.exists_ge ‖coeff 0 f‖
  refine ⟨L, fun d => ?_⟩
  obtain rfl | hd := eq_or_ne d 0
  · simpa using hL
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  obtain ⟨e, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
  have he : (s * s) ^ (e + Finsupp.single i 1).degree ≤ s ^ (e i + 1) * s ^ e.degree := by
    rw [mul_pow, ← pow_add, ← pow_add, map_add, Finsupp.degree_single]
    exact pow_le_pow_of_le_one hs0 hs.le (by have := Finsupp.le_degree i e; omega)
  refine le_trans ?_ (hML (N * M i) ⟨i, rfl⟩)
  grw [he, hk, ← hM i e, coeff_pderiv, norm_mul]
  exact le_of_eq (by ring)

omit [IsUltrametricDist K] in
theorem Series.isConvergent_of_isBounded_pderiv (hf : ∀ i, IsBounded (pderiv i f)) :
    IsConvergent f :=
  isConvergent_of_pderiv p fun i => (hf i).choose_spec.isConvergent

theorem exists_norm_evalAt_sub_le (hf : ∀ i, IsBounded (pderiv i f)) (hr : r < 1) :
    ∃ M, ∀ a b : σ → B, ‖a‖ < 1 → ‖a - b‖ ≤ r → ‖evalAt a f - evalAt b f‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isBound_norm K B).exists_term_sub_term p hf hr
  refine ⟨M, fun a b ha hab => ?_⟩
  have ha' (i : σ) : ‖a i‖ < 1 := (norm_le_pi_norm a i).trans_lt ha
  have hab' (i : σ) : ‖a i - b i‖ ≤ r := (norm_le_pi_norm (a - b) i).trans hab
  have hb : ‖b‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => by
    simpa using ((isBound_norm K B).sub (le_max_left ‖a i‖ r)
      (le_max_of_le_right (hab' i))).trans_lt (max_lt (ha' i) hr)
  exact norm_evalAt_sub_le_of_terms (isConvergent_of_isBounded_pderiv p hf) ha hb
    (hM a b (fun i => (ha' i).le) hab')

omit [Fintype τ] in
theorem isBounded_subst_sub_subst (hf : ∀ i, IsBounded (pderiv i f)) (hr : r < 1)
    {F' : σ → MvPowerSeries τ K} (h0 : ∀ i, constantCoeff (F i) = 0)
    (h0' : ∀ i, constantCoeff (F' i) = 0) (hF : ∀ i, BoundedBy 1 (F i))
    (hF' : ∀ i, BoundedBy r (F i - F' i)) : IsBounded (subst F f - subst F' f) := by
  obtain ⟨M, hM⟩ := (isBound_boundedBy (σ := τ)).exists_term_sub_term p hf hr
  refine ⟨M, fun e => ?_⟩
  rw [map_sub, coeff_subst_eq_sum h0, coeff_subst_eq_sum h0', ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty (exponents_nonempty _)
    fun d _ => by simpa only [coeff_smul, map_sub, mul_sub] using hM F F' hF hF' d e

omit [IsUltrametricDist K] in
theorem isConvergent_log [CharZero K] : IsConvergent (σ := Unit) (PowerSeries.log K) :=
  isConvergent_of_isBounded_pderiv p isBounded_pderiv_log

theorem logAt_mul [CharZero K] {x y : B} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) :
    logAt K (x * y) = logAt K x + logAt K y := by
  have ha : ‖![x - 1, y - 1]‖ < 1 := (pi_norm_lt_iff one_pos).2 (Fin.forall_fin_two.2 ⟨hx, hy⟩)
  have hL := isConvergent_log (K := K) p
  have hX (i : Fin 2) : BoundedBy 1 (X i : MvPowerSeries (Fin 2) K) := fun d => by
    rw [coeff_X]
    split_ifs <;> simp
  have hc (i : Fin 2) := (hX i).isConvergent
  have h0 (i : Fin 2) := constantCoeff_X (R := K) i
  have hs (i : Fin 2) := hL.subst (fun _ => h0 i) fun _ => hX i
  have he (i : Fin 2) := evalAt_subst hL (fun _ => h0 i) (fun _ => hX i) ha
  have hXX := (hX 0).mul (hX 1)
  rw [one_mul] at hXX
  have e := congrArg (evalAt ![x - 1, y - 1]) (subst_log_mul (h0 0) (h0 1))
  rw [evalAt_add (hs 0) (hs 1) ha, he, he,
    evalAt_subst hL (by simp) (fun _ => ((hX 0).add (hX 1)).add hXX) ha,
    evalAt_add ((hc 0).add (hc 1)) hXX.isConvergent ha, evalAt_add (hc 0) (hc 1) ha,
    evalAt_mul (hc 0) (hc 1) ha, evalAt_X, evalAt_X] at e
  rw [logAt, show x * y - 1 = x - 1 + (y - 1) + (x - 1) * (y - 1) by ring]
  exact e

theorem exists_norm_logAt_sub_le [CharZero K] (hr : r < 1) :
    ∃ M, ∀ x y : B, ‖x - 1‖ < 1 → ‖x - y‖ ≤ r → ‖logAt K x - logAt K y‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_evalAt_sub_le (K := K) (B := B) p isBounded_pderiv_log hr
  exact ⟨M, fun x y hx hxy => hM _ _ (by simpa using hx) (by simpa [Pi.sub_def] using hxy)⟩

end MainClauses.AnabelianReciprocity.ProP.Comparison
