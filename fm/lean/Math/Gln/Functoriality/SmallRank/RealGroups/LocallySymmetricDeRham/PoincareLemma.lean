import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.KoszulComplex
section
open Matrix Filter Topology MeasureTheory Set
open UnitaryBaseChange UnitaryBaseChange.EulerPoincareKernelHomotopy
open scoped ContDiff Matrix.Norms.Operator Manifold
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.StarPoincareLemma
variable {ι : Type} [Fintype ι] [LinearOrder ι]
def kI (s : ℝ) (α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι) (y : ι → ℝ) : ExteriorAlgebraEndMatrix ι := ∫ t in Icc (1 : ℝ) s, Th α (y, t)
theorem contDiff_kI {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : ContDiff ℝ ∞ α) (s : ℝ) : ContDiff ℝ ∞ (kI s α) :=
  UnitaryBaseChange.contDiff_infty_parametric_setIntegral (z := id) volume isCompact_Icc continuous_id (contDiff_poincareHomotopyIntegrand h)
theorem kI_eq_zero {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} {s : ℝ} {y} (h : ∀ t ∈ Icc (1 : ℝ) s, α (t • y) = 0) : kI s α y = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun t ht => by simp [Th, h t ht]
theorem dd_fderiv_kI_of_closed {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : ContDiff ℝ ∞ α) (hc : ∀ z, dd (fderiv ℝ α z) = 0) {s : ℝ} (hs : 1 ≤ s) (y) :
    dd (fderiv ℝ (kI s α) y) = Lam (s • (1 : Matrix ι ι ℝ)) * α (s • y) - α y := by
  have c := contDiff_poincareHomotopyIntegrand h
  have c' := c.continuous_fderiv (by simp)
  have h1 := (UnitaryBaseChange.par_fd (K := Icc (1 : ℝ) s) (z := id) volume isCompact_Icc continuous_id c'
    (fun z => (c.differentiable (by simp) z).hasFDerivAt) y).fderiv
  have cW : ContDiff ℝ ∞ fun t : ℝ => Lam (t • (1 : Matrix ι ι ℝ)) * α (t • y) :=
    (contDiff_Lam₂.comp (f := fun t : ℝ => t • (1 : Matrix ι ι ℝ)) (contDiff_id.smul contDiff_const)).mul
      (h.comp (f := fun t : ℝ => t • y) (contDiff_id.smul contDiff_const))
  have h2 := intervalIntegral.integral_deriv_eq_sub (a := 1) (b := s) (fun t _ => cW.differentiable (by simp) t)
    ((cW.continuous_deriv (by simp)).intervalIntegrable _ _)
  simp only [one_smul, Lam_one, one_mul] at h2
  have i : IntegrableOn (fun t : ℝ => (fderiv ℝ (Th α) (y, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ)) (Icc 1 s) :=
    ((c'.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const).continuousOn.integrableOn_compact
      isCompact_Icc
  have ek : kI s α = fun a => ∫ t in Icc (1 : ℝ) s, Th α (a, id t) := rfl
  simp only [id] at h1 ek
  rw [ek, h1, ← dd.integral_comp_comm i, ← h2,
    intervalIntegral.integral_of_le hs, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht => exteriorDeriv_homotopyIntegrand_eq_deriv h y t (hc _)
theorem star_poinc {U : Set (ι → ℝ)} (hU : IsOpen U) (hs : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ U)
    {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : ∀ y ∈ U, ContDiffAt ℝ ∞ α y) (hd : ∀ y ∈ U, dd (fderiv ℝ α y) = 0) (y) (hy : y ∈ U) :
    ContDiffAt ℝ ∞ (kap α) y ∧ dd (fderiv ℝ (kap α) y) = α y - Lam 0 * α 0 := by
  set C : Set (ι → ℝ) := (fun t : ℝ => t • y) '' Icc 0 1 with hC
  have cC : IsCompact C := isCompact_Icc.image (by fun_prop)
  have sC : C ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hs y hy t ht
  obtain ⟨L, cL, h1, h2⟩ := exists_compact_between cC hU sC
  obtain ⟨f, f1, f0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ι → ℝ) cC.isClosed h1
  have fd : ContDiff ℝ ∞ (f : (ι → ℝ) → ℝ) := f.contMDiff.contDiff
  have fc : ∀ z, z ∉ U → ∀ᶠ w in 𝓝 z, f w = 0 := fun z hz => by
    filter_upwards [cL.isClosed.isOpen_compl.mem_nhds (fun e => hz (h2 e))] with w hw using f0 w hw
  set β : (ι → ℝ) → ExteriorAlgebraEndMatrix ι := fun z => f z • α z with hβ
  have cβ : ContDiff ℝ ∞ β := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ U
    · exact fd.contDiffAt.smul (h z hz)
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((fc z hz).mono fun w hw => by simp [hβ, hw])
  have eC : ∀ z ∈ C, β =ᶠ[𝓝 z] α := fun z hz => by
    filter_upwards [(eventually_nhdsSet_iff_forall.1 f1) z hz] with w hw using by simp [hβ, hw]
  have tube : ∀ᶠ z in 𝓝 y, ∀ t ∈ Icc (0 : ℝ) 1, β (t • z) = α (t • z) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => by
      have c : ContinuousAt (fun p : (ι → ℝ) × ℝ => p.2 • p.1) (y, t) := by fun_prop
      exact c.eventually (eC (t • y) ⟨t, ht, rfl⟩)
  have ek : kap α =ᶠ[𝓝 y] kap β := tube.mono fun z hz =>
    setIntegral_congr_fun measurableSet_Icc fun t ht => by simp only [hz t ht]
  obtain ⟨k1, k2⟩ := kap_glob cβ
  have y1 : y ∈ C := ⟨1, by simp, by simp⟩
  have y0 : (0 : ι → ℝ) ∈ C := ⟨0, by simp, by simp⟩
  refine ⟨k1.contDiffAt.congr_of_eventuallyEq ek, ?_⟩
  rw [ek.fderiv_eq, k2 y fun t ht => ?_, (eC y y1).self_of_nhds, (eC 0 y0).self_of_nhds]
  rw [(eC _ ⟨t, ht, rfl⟩).fderiv_eq, hd _ (hs y hy t ht)]
end LocallySymmetricDeRham.StarPoincareLemma
end
end
section
open Matrix Filter Topology MeasureTheory Set
open UnitaryBaseChange UnitaryBaseChange.EulerPoincareKernelHomotopy
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.StarPoincareLemma
variable {ι : Type} [Fintype ι] [LinearOrder ι]
def IsSmoothCompactSupportIn (U : Set (ι → ℝ)) (α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι) : Prop := ContDiff ℝ ∞ α ∧ ∃ Q, IsCompact Q ∧ Q ⊆ U ∧ ∀ y ∉ Q, α y = 0
def IsCompactlyExactIn (U : Set (ι → ℝ)) (α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι) : Prop := ∃ κ, IsSmoothCompactSupportIn U κ ∧ ∀ y, dd (fderiv ℝ κ y) = α y
def ScalingPullback (s : ℝ) (α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι) (y : ι → ℝ) : ExteriorAlgebraEndMatrix ι := Lam (s • (1 : Matrix ι ι ℝ)) * α (s • y)
theorem IsSmoothCompactSupportIn.sub {U : Set (ι → ℝ)} {α β : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : IsSmoothCompactSupportIn U α) (h' : IsSmoothCompactSupportIn U β) : IsSmoothCompactSupportIn U fun y => α y - β y := by
  obtain ⟨c, Q, q1, q2, q3⟩ := h
  obtain ⟨c', Q', r1, r2, r3⟩ := h'
  exact ⟨c.sub c', Q ∪ Q', q1.union r1, union_subset q2 r2, fun y hy => by
    show α y - β y = 0
    rw [q3 y fun e => hy (.inl e), r3 y fun e => hy (.inr e), sub_zero]⟩
theorem contDiff_scalingPullback {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : ContDiff ℝ ∞ α) (s : ℝ) : ContDiff ℝ ∞ (ScalingPullback s α) :=
  contDiff_const.mul (h.comp (f := fun y => s • y) (by fun_prop))
theorem Lam_s_eps (s : ℝ) (l : ι) : Lam (s • (1 : Matrix ι ι ℝ)) * eps ℝ l = s • (eps ℝ l * Lam (s • (1 : Matrix ι ι ℝ))) := by
  rw [Lam_eps, ← smul_mul_assoc]
  congr 1
  simp [Matrix.smul_apply, one_apply, ite_smul]
theorem Sc_fd {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : ContDiff ℝ ∞ α) (s : ℝ) (y v) :
    fderiv ℝ (ScalingPullback s α) y v = Lam (s • (1 : Matrix ι ι ℝ)) * (s • fderiv ℝ α (s • y) v) := by
  have l : HasFDerivAt (fun y : ι → ℝ => s • y) (s • ContinuousLinearMap.id ℝ (ι → ℝ)) y :=
    (hasFDerivAt_id y).const_smul s
  have d := ((h.differentiable (by simp) (s • y)).hasFDerivAt.comp y l).const_mul (Lam (s • (1 : Matrix ι ι ℝ)))
  have e := congrArg (fun T : (ι → ℝ) →L[ℝ] ExteriorAlgebraEndMatrix ι => T v) d.fderiv
  have ek : ScalingPullback s α = fun y => Lam (s • (1 : Matrix ι ι ℝ)) * α (s • y) := rfl
  rw [ek]
  simpa [Function.comp_def] using e
theorem Sc_closed {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : ContDiff ℝ ∞ α) (s : ℝ) (y) :
    dd (fderiv ℝ (ScalingPullback s α) y) = Lam (s • (1 : Matrix ι ι ℝ)) * dd (fderiv ℝ α (s • y)) := by
  rw [exteriorDerivSymbol_apply, exteriorDerivSymbol_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Sc_fd h, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, Lam_s_eps, smul_mul_assoc]
theorem CS_kI_of_starShaped {U : Set (ι → ℝ)} (hs : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ U) {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : IsSmoothCompactSupportIn U α)
    {s : ℝ} (h1 : 1 ≤ s) : IsSmoothCompactSupportIn U (kI s α) := by
  obtain ⟨c, Q, q1, q2, q3⟩ := h
  have s0 : 0 < s := by linarith
  refine ⟨contDiff_kI c s, (fun p : ℝ × (ι → ℝ) => p.1 • p.2) '' (Icc s⁻¹ 1 ×ˢ Q),
    (isCompact_Icc.prod q1).image (by fun_prop), ?_, fun y hy => kI_eq_zero fun t ht => ?_⟩
  · rintro _ ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩
    exact hs q (q2 hq) t ⟨(inv_pos.2 s0).le.trans ht.1, ht.2⟩
  · refine q3 _ fun e => hy ⟨(t⁻¹, t • y), ⟨⟨?_, ?_⟩, e⟩, ?_⟩
    · exact inv_anti₀ (by linarith [ht.1]) ht.2
    · exact inv_le_one_of_one_le₀ ht.1
    · have : t ≠ 0 := by linarith [ht.1]
      simp [smul_smul, this]
theorem Ex_of_Sc {U : Set (ι → ℝ)} (hs : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ U) {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : IsSmoothCompactSupportIn U α)
    (hc : ∀ z, dd (fderiv ℝ α z) = 0) {s : ℝ} (h1 : 1 ≤ s) (hx : IsCompactlyExactIn U (ScalingPullback s α)) : IsCompactlyExactIn U α := by
  obtain ⟨κ, k1, k2⟩ := hx
  have c := CS_kI_of_starShaped hs h h1
  refine ⟨_, k1.sub c, fun y => ?_⟩
  have d1 := (k1.1.differentiable (by simp) y)
  have d2 := (c.1.differentiable (by simp) y)
  rw [fderiv_fun_sub d1 d2, map_sub, k2, dd_fderiv_kI_of_closed h.1 hc h1]
  simp [ScalingPullback]
theorem box_sub {U : Set (ι → ℝ)} (hU : IsOpen U) (h0 : (0 : ι → ℝ) ∈ U) : ∃ ε > 0, ∀ y : ι → ℝ, (∀ j, |y j| ≤ ε) → y ∈ U := by
  obtain ⟨ε, e0, he⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds h0)
  exact ⟨ε, e0, fun y hy => he (by simpa using (pi_norm_le_iff_of_nonneg e0.le).2 hy)⟩
theorem box_cpt (ε : ℝ) : IsCompact {y : ι → ℝ | ∀ j, |y j| ≤ ε} := by
  have : {y : ι → ℝ | ∀ j, |y j| ≤ ε} = Set.pi univ fun _ => Icc (-ε) ε := by
    ext y; simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, true_imp_iff, mem_Icc, abs_le]
  rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc
theorem Sc_box {Q : Set (ι → ℝ)} (hQ : IsCompact Q) {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : ∀ y ∉ Q, α y = 0) {ε : ℝ} (e0 : 0 < ε) :
    ∃ s : ℝ, 1 ≤ s ∧ ∀ y j, ε < |y j| → s • y ∉ Q := by
  obtain ⟨R, hR⟩ := hQ.isBounded.exists_norm_le
  refine ⟨max (1 : ℝ) (R / ε), le_max_left _ _, fun y j e q => ?_⟩
  have b := hR _ q
  have p : 0 < max (1 : ℝ) (R / ε) := by positivity
  have : |(max (1 : ℝ) (R / ε) • y) j| ≤ R := (norm_le_pi_norm _ j).trans b
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos p] at this
  have q1 : R / ε * ε ≤ max (1 : ℝ) (R / ε) * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) e0.le
  have q2 : max (1 : ℝ) (R / ε) * ε < max (1 : ℝ) (R / ε) * |y j| := mul_lt_mul_of_pos_left e p
  rw [div_mul_cancel₀ _ e0.ne'] at q1
  linarith
def trL : ExteriorAlgebraEndMatrix ι →L[ℝ] ExteriorAlgebraEndMatrix ι := LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Finset ι) (Finset ι) ℝ ℝ).toLinearMap
theorem fd_tr {f : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} {y} (h : DifferentiableAt ℝ f y) (v) : fderiv ℝ (fun y => (f y)ᵀ) y v = (fderiv ℝ f y v)ᵀ :=
  congrArg (fun T : (ι → ℝ) →L[ℝ] ExteriorAlgebraEndMatrix ι => T v) (trL.hasFDerivAt.comp y h.hasFDerivAt).fderiv
theorem contDiff_transpose {f : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun y => (f y)ᵀ :=
  (trL (ι := ι)).contDiff.comp h
def uT : ExteriorAlgebraEndMatrix ι := Matrix.single Finset.univ Finset.univ 1
theorem eps_row {M : ExteriorAlgebraEndMatrix ι} (i : ι) (h : ∀ P Q, P ≠ Finset.univ → M P Q = 0) : eps ℝ i * M = 0 := by
  ext P Q
  rw [mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases e : eps ℝ i P T = 0
  · simp [e]
  · have := eps_deg i P T e
    rw [h T Q fun t => ?_, mul_zero]
    have := Finset.card_le_univ P
    simp_all
theorem eps_tt (i j : ι) (h : i ≠ j) : (eps ℝ j)ᵀ * eps ℝ j * eps ℝ i = eps ℝ i * ((eps ℝ j)ᵀ * eps ℝ j) := by
  have a := eps_ac i j
  have b : (eps ℝ j)ᵀ * eps ℝ i = -(eps ℝ i * (eps ℝ j)ᵀ) := by
    have := eps_iota (R := ℝ) i j; rw [if_neg h] at this; exact eq_neg_of_add_eq_zero_right this
  rw [mul_assoc, eps_ac j i, mul_neg, ← mul_assoc, b]; simp [mul_assoc]
theorem eps_not {i : ι} {Q : Finset ι} (h : i ∉ Q) (R) : eps ℝ i Q R = 0 := by
  rw [ExteriorMultiplicationMatrices.eps_apply, if_neg]
  rintro ⟨-, rfl⟩
  exact h (Finset.mem_insert_self _ _)
theorem eps_mul_topProjection (i : ι) : eps ℝ i * (uT : ExteriorAlgebraEndMatrix ι) = 0 := eps_row i fun P Q h => by simp [uT, Matrix.single_apply, h.symm]
theorem eps_one (i : ι) : eps ℝ i * (eps ℝ i)ᵀ = 1 - (eps ℝ i)ᵀ * eps ℝ i := by
  have := eps_iota (R := ℝ) i i
  rw [if_pos rfl] at this
  exact eq_sub_of_add_eq this
theorem eps_mul_eps_transpose_mul_uT (i : ι) : eps ℝ i * (eps ℝ i)ᵀ * (uT : ExteriorAlgebraEndMatrix ι) = uT := by
  rw [eps_one, sub_mul, one_mul, mul_assoc, eps_mul_topProjection, mul_zero, sub_zero]
theorem eq_zero_of_mul_topProjection_eq_zero (m : ExteriorAlgebraEndMatrix ι) (h : m * uT = 0) (h' : ∀ i, m * ((eps ℝ i)ᵀ * eps ℝ i) = 0) : m = 0 := by
  ext P Q
  by_cases e : Q = Finset.univ
  · subst e
    have := congrFun (congrFun h P) Finset.univ
    simpa [uT, Matrix.mul_apply, Matrix.single_apply] using this
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ Q := by
      by_contra n; push Not at n; exact e (Finset.eq_univ_iff_forall.2 n)
    have a : (eps ℝ i)ᵀ * eps ℝ i = 1 - eps ℝ i * (eps ℝ i)ᵀ := by rw [eps_one]; abel
    have := congrFun (congrFun (h' i) P) Q
    rw [a, mul_sub, mul_one, Matrix.sub_apply] at this
    have z : (m * (eps ℝ i * (eps ℝ i)ᵀ)) P Q = 0 := by
      rw [← mul_assoc, mul_apply]
      refine Finset.sum_eq_zero fun T _ => ?_
      simp [eps_not hi]
    simpa [z] using this
theorem transpose_mul_topProjection_eq_zero (M : ExteriorAlgebraEndMatrix ι) (h : ∀ P, M Finset.univ P = 0) : Mᵀ * uT = 0 := by
  ext P Q
  rw [mul_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases e : T = Finset.univ
  · subst e; simp [h P]
  · simp [uT, Matrix.single_apply, Ne.symm e]
theorem Lam_row (a : Matrix ι ι ℝ) (M : ExteriorAlgebraEndMatrix ι) (h : ∀ Q, M Finset.univ Q = 0) (Q) : (Lam a * M) Finset.univ Q = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases e : T = Finset.univ
  · subst e; simp [h Q]
  · rw [Lam_deg a _ _ fun c => e (Finset.eq_univ_of_card _ (by simpa using c.symm)), zero_mul]
theorem cpt_low {U : Set (ι → ℝ)} (hU : IsOpen U) (h0 : (0 : ι → ℝ) ∈ U) (hs : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ U)
    {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (h : IsSmoothCompactSupportIn U α) (hc : ∀ z, dd (fderiv ℝ α z) = 0) (hr : ∀ y Q, α y Finset.univ Q = 0) : IsCompactlyExactIn U α := by
  obtain ⟨ε, e0, he⟩ := box_sub hU h0
  obtain ⟨c, Q, q1, q2, q3⟩ := id h
  obtain ⟨s, s1, hb⟩ := Sc_box q1 q3 e0
  refine Ex_of_Sc hs h hc s1 ?_
  have cS := contDiff_scalingPullback c s
  let β : SmoothBoxSupported ι (ExteriorAlgebraEndMatrix ι) ε := ⟨fun y => (ScalingPullback s α y)ᵀ, contDiff_transpose cS, fun y j e => by simp [ScalingPullback, q3 _ (hb y j e)]⟩
  obtain ⟨κ, hκ⟩ := kos e0 (fun i => (eps ℝ i)ᵀ) (fun i => eps ℝ i) (uT : ExteriorAlgebraEndMatrix ι)
    (fun i j => by rw [← transpose_mul, ← transpose_mul, ← transpose_add, add_comm, eps_eps]; simp)
    (fun i => by rw [← transpose_mul, eps_sq]; simp)
    (fun i j => by
      have := eps_iota (R := ℝ) j i
      rw [add_comm]; simpa [eq_comm] using this)
    (fun i j hij => by
      have a := eps_tt i j hij
      have b2 := congrArg transpose a
      simp only [transpose_mul, transpose_transpose] at b2
      rw [mul_assoc (eps ℝ i), b2, ← mul_assoc, ← a, mul_assoc])
    eps_mul_eps_transpose_mul_uT eq_zero_of_mul_topProjection_eq_zero β (fun y => transpose_mul_topProjection_eq_zero _ fun P => Lam_row _ _ (fun Q => hr _ Q) P)
    (fun y => by
      have := Sc_closed c s y
      rw [hc, mul_zero, exteriorDerivSymbol_apply] at this
      have := congrArg transpose this
      simp only [transpose_sum, transpose_mul, transpose_zero] at this
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
      rw [fd_tr (cS.differentiable (by simp) y)])
  have dκ := fun y => κ.2.1.differentiable (by simp) y
  refine ⟨fun y => (κ.1 y)ᵀ, ⟨contDiff_transpose κ.2.1, _, box_cpt ε, fun y hy => he y hy, fun y hy => ?_⟩, fun y => ?_⟩
  · simp only [mem_ofPred_eq, not_forall, not_le] at hy
    obtain ⟨j, hj⟩ := hy
    simp [κ.2.2 y j hj]
  · have := congrArg transpose (hκ y)
    simp only [transpose_sum, transpose_mul, transpose_transpose] at this
    rw [exteriorDerivSymbol_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    rw [fd_tr (dκ y)]
end LocallySymmetricDeRham.StarPoincareLemma
end
end
section
open Matrix Filter Topology MeasureTheory Set
open UnitaryBaseChange UnitaryBaseChange.EulerPoincareKernelHomotopy
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.StarPoincareLemma
variable {ι : Type} [Fintype ι] [LinearOrder ι] {ε : ℝ}
def tau (ε r : ℝ) : ℝ := Real.smoothTransition ((r + ε) / (2 * ε))
def pp (ε r : ℝ) : ℝ := deriv (tau ε) r
theorem contDiff_tau (ε : ℝ) : ContDiff ℝ ∞ (tau ε) := Real.smoothTransition.contDiff.comp (by fun_prop)
theorem bump_eq_zero_of_lt_abs (h : 0 < ε) {r : ℝ} (e : ε < |r|) : pp ε r = 0 := by
  rcases lt_abs.1 e with e | e
  · have : tau ε =ᶠ[𝓝 r] fun _ => 1 := by
      filter_upwards [lt_mem_nhds e] with z hz
      exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
    simp [pp, this.deriv_eq]
  · have : tau ε =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (show r < -ε by linarith)] with z hz
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp [pp, this.deriv_eq]
def LineIntegralAlongCoordinate (i : ι) (f : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ := ∫ r : ℝ, f (Function.update y i r)
theorem hasFDerivAt_ct (i : ι) (y : ι → ℝ) : HasFDerivAt (ct ε i) (pp ε (y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) y := by
  have d : HasDerivAt (tau ε) (pp ε (y i)) (y i) := ((contDiff_tau ε).differentiable (by simp) (y i)).hasDerivAt
  have : HasFDerivAt (tau ε ∘ fun z : ι → ℝ => z i) (pp ε (y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) y := HasDerivAt.comp_hasFDerivAt y d (hasFDerivAt_apply i y)
  exact this
theorem add_smul_single_eq_update (y : ι → ℝ) (i : ι) (s : ℝ) : y + s • Pi.single i (1 : ℝ) = Function.update y i (y i + s) := by
  ext j; by_cases e : j = i
  · subst e; simp
  · simp [e]
theorem add_smul_neg_single_eq_update (y : ι → ℝ) (i : ι) (s : ℝ) : y + s • (-Pi.single i (1 : ℝ)) = Function.update y i (y i - s) := by
  ext j; by_cases e : j = i
  · subst e; simp [sub_eq_add_neg]
  · simp [e]
theorem line_sum (h : 0 < ε) (i : ι) (f : SmoothBoxSupported ι ℝ ε) (y : ι → ℝ) (e : |y i| ≤ ε) :
    sg (-Pi.single i 1) (2 * ε) f.1 y + sg (Pi.single i 1) (2 * ε) f.1 y = LineIntegralAlongCoordinate i f.1 y := by
  set a := y i with ha
  set g : ℝ → ℝ := fun r => f.1 (Function.update y i r) with hg
  have cg : Continuous g := f.2.1.continuous.comp (by fun_prop)
  have e0 : (0 : ℝ) ≤ 2 * ε := by linarith
  have q : sg (Pi.single i 1) (2 * ε) f.1 y = ∫ r in a..a + 2 * ε, g r := by
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := 2 * ε) g a
    rw [add_zero] at this
    rw [← this, intervalIntegral.integral_of_le e0, ← integral_Icc_eq_integral_Ioc, sg]
    exact setIntegral_congr_fun measurableSet_Icc fun s _ => by simp only [add_smul_single_eq_update, hg, ha]
  have p : sg (-Pi.single i 1) (2 * ε) f.1 y = ∫ r in a - 2 * ε..a, g r := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * ε) g a
    rw [sub_zero] at this
    rw [← this, intervalIntegral.integral_of_le e0, ← integral_Icc_eq_integral_Ioc, sg]
    exact setIntegral_congr_fun measurableSet_Icc fun s _ => by simp only [add_smul_neg_single_eq_update, hg, ha]
  have ab := abs_le.1 e
  rw [p, q, intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, LineIntegralAlongCoordinate]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => f.2.2 _ i ?_
  simp only [Function.update_self]
  by_contra n
  have := abs_le.1 (not_lt.1 n)
  exact hr ⟨by linarith, by linarith⟩
theorem A_form (h : 0 < ε) (i : ι) (f : SmoothBoxSupported ι ℝ ε) (y : ι → ℝ) :
    f.1 y - (pd i (PartialIntegrationOperator h i f)).1 y = pp ε (y i) * LineIntegralAlongCoordinate i f.1 y := by
  set e : ι → ℝ := Pi.single i 1 with he
  have c := hasFDerivAt_ct (ε := ε) i y
  have s := fun v => ((contDiff_sg f.2.1 v (2 * ε)).differentiable (by simp) y).hasFDerivAt
  have := congrArg (fun T : (ι → ℝ) →L[ℝ] ℝ => T e) (((c.const_sub 1).smul (s (-e))).sub (c.smul (s e))).fderiv
  have E : (pd i (PartialIntegrationOperator h i f)).1 y = _ := this
  have e1 := sg_fderiv_eq_sub f.2.1 e y (ρ := 2 * ε) (by linarith)
  have e2 := sg_fderiv_eq_sub f.2.1 (-e) y (ρ := 2 * ε) (by linarith)
  simp only [map_neg, sg, integral_neg] at e2
  have p1 : (1 - ct ε i y) * f.1 (y + (2 * ε) • -e) = 0 := by
    rcases le_or_gt ε (y i) with q | q
    · simp [ct1 h q]
    · rw [f.2.2 _ i (lt_abs.2 (.inr (by simp [he]; linarith))), mul_zero]
  have p2 : ct ε i y * f.1 (y + (2 * ε) • e) = 0 := by
    rcases le_or_gt (y i) (-ε) with q | q
    · simp [ct0 h q]
    · rw [f.2.2 _ i (lt_abs.2 (.inl (by simp [he]; linarith))), mul_zero]
  have ee : e i = 1 := by simp [he]
  simp [fderiv_sg f.2.1, ee] at E
  have e3 : sg (-e) (2 * ε) (fun y => fderiv ℝ f.1 y e) y = f.1 y - f.1 (y + (2 * ε) • -e) := by
    simp only [sg]; linarith
  have key : f.1 y - (pd i (PartialIntegrationOperator h i f)).1 y = pp ε (y i) * (sg (-e) (2 * ε) f.1 y + sg e (2 * ε) f.1 y) := by
    rw [E, e1, e3]; linear_combination p1 + p2
  rw [key]
  by_cases q : |y i| ≤ ε
  · rw [line_sum h i f y q]
  · simp [bump_eq_zero_of_lt_abs h (not_le.1 q)]
theorem top_step (h : 0 < ε) (s : Finset ι) (f : SmoothBoxSupported ι ℝ ε) : ∃ (hh : ι → SmoothBoxSupported ι ℝ ε) (g : SmoothBoxSupported ι ℝ ε) (w : (ι → ℝ) → ℝ),
    (∀ y, f.1 y = ∑ i, (pd i (hh i)).1 y + g.1 y) ∧ (∀ y, g.1 y = (∏ i ∈ s, pp ε (y i)) * w y) ∧
    ∀ i ∈ s, ∀ y r, w (Function.update y i r) = w y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, f, f.1, fun y => by simp, fun y => by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨hh, g, w, a1, a2, a3⟩ := ih
    refine ⟨fun i => hh i + (if i = j then PartialIntegrationOperator h j g else 0), g - pd j (PartialIntegrationOperator h j g), fun y => ∫ r, w (Function.update y j r),
      fun y => ?_, fun y => ?_, fun i hi y r => ?_⟩
    · have e : ∀ i, (pd i (hh i + (if i = j then PartialIntegrationOperator h j g else 0))).1 y =
          (pd i (hh i)).1 y + (if i = j then (pd j (PartialIntegrationOperator h j g)).1 y else 0) := fun i => by
        rw [map_add]; split_ifs with c
        · subst c; rfl
        · simp
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [a1 y]; show _ = _ + _ + (g.1 y - (pd j (PartialIntegrationOperator h j g)).1 y); ring
    · show g.1 y - (pd j (PartialIntegrationOperator h j g)).1 y = _
      rw [A_form h j g y, LineIntegralAlongCoordinate, Finset.prod_insert hj, mul_assoc]
      congr 1
      simp only [a2]
      have : ∀ r, ∏ i ∈ s, pp ε (Function.update y j r i) = ∏ i ∈ s, pp ε (y i) := fun r =>
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (fun c : i = j => hj (c ▸ hi))]
      simp only [this, integral_const_mul]
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · simp
      · have n : i ≠ j := fun c => hj (c ▸ hi)
        show ∫ r', w (Function.update (Function.update y i r) j r') = ∫ r', w (Function.update y j r')
        refine integral_congr_ae (.of_forall fun r' => ?_)
        show w _ = w _
        rw [Function.update_comm n, a3 i hi]
theorem w_const {w : (ι → ℝ) → ℝ} (h : ∀ i y r, w (Function.update y i r) = w y) (y y') : w y = w y' := by
  have : ∀ s : Finset ι, w (s.piecewise y y') = w y' := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.piecewise_insert, h, ih]
  simpa using this Finset.univ
theorem top_box (h : 0 < ε) (f : SmoothBoxSupported ι ℝ ε) : ∃ (hh : ι → SmoothBoxSupported ι ℝ ε) (l : ℝ),
    ∀ y, f.1 y = ∑ i, (pd i (hh i)).1 y + l * ∏ i, pp ε (y i) := by
  obtain ⟨hh, g, w, a1, a2, a3⟩ := top_step h Finset.univ f
  refine ⟨hh, w 0, fun y => ?_⟩
  rw [a1, a2, w_const (fun i => a3 i (Finset.mem_univ i)) y 0, mul_comm (w 0)]
theorem divergence_or_exists_combination_eq_divergence (h : 0 < ε) (f om : SmoothBoxSupported ι ℝ ε) : (∃ hh : ι → SmoothBoxSupported ι ℝ ε, ∀ y, om.1 y = ∑ i, (pd i (hh i)).1 y) ∨
    ∃ (a b : ℝ) (hh : ι → SmoothBoxSupported ι ℝ ε), a ≠ 0 ∧ ∀ y, a * f.1 y + b * om.1 y = ∑ i, (pd i (hh i)).1 y := by
  obtain ⟨h1, l, e1⟩ := top_box h f
  obtain ⟨h2, l', e2⟩ := top_box h om
  by_cases c : l' = 0
  · exact .inl ⟨h2, fun y => by simpa [c] using e2 y⟩
  · refine .inr ⟨l', -l, fun i => l' • h1 i - l • h2 i, c, fun y => ?_⟩
    have : ∀ i, (pd i (l' • h1 i - l • h2 i)).1 y = l' * (pd i (h1 i)).1 y - l * (pd i (h2 i)).1 y := fun i => by
      rw [map_sub, map_smul, map_smul]; rfl
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e1, e2]; ring
def Wt : ExteriorAlgebraEndMatrix ι := Matrix.single Finset.univ ∅ 1
theorem eps_Wt (i : ι) : eps ℝ i * (Wt : ExteriorAlgebraEndMatrix ι) = 0 := eps_row i fun P Q h => by simp [Wt, Matrix.single_apply, h.symm]
theorem eps_mul_eps_transpose_mul_topForm (l i : ι) : eps ℝ l * ((eps ℝ i)ᵀ * (Wt : ExteriorAlgebraEndMatrix ι)) = if l = i then Wt else 0 := by
  have := congrArg (· * (Wt : ExteriorAlgebraEndMatrix ι)) (eps_iota (R := ℝ) l i)
  simp only [add_mul, mul_assoc, eps_Wt, mul_zero, add_zero] at this
  rw [this]; split_ifs <;> simp
theorem Lam_Wt (s : ℝ) : Lam (s • (1 : Matrix ι ι ℝ)) * (Wt : ExteriorAlgebraEndMatrix ι) = (s ^ Fintype.card ι) • Wt := by
  ext P Q
  rw [Lam_smul_one, diagonal_mul, Matrix.smul_apply]
  by_cases e : P = Finset.univ
  · subst e; simp
  · simp [Wt, Matrix.single_apply, Ne.symm e]
theorem box_Ex {U : Set (ι → ℝ)} (hb : ∀ y : ι → ℝ, (∀ j, |y j| ≤ ε) → y ∈ U) (hh : ι → SmoothBoxSupported ι ℝ ε) :
    IsCompactlyExactIn U fun y => (∑ i, (pd i (hh i)).1 y) • (Wt : ExteriorAlgebraEndMatrix ι) := by
  refine ⟨fun y => ∑ i, (hh i).1 y • ((eps ℝ i)ᵀ * Wt), ⟨ContDiff.sum fun i _ => (hh i).2.1.smul contDiff_const,
    _, box_cpt ε, fun y hy => hb y hy, fun y hy => ?_⟩, fun y => ?_⟩
  · simp only [mem_ofPred_eq, not_forall, not_le] at hy
    obtain ⟨j, hj⟩ := hy
    exact Finset.sum_eq_zero fun i _ => by rw [(hh i).2.2 y j hj, zero_smul]
  · have d : HasFDerivAt (fun y => ∑ i, (hh i).1 y • ((eps ℝ i)ᵀ * (Wt : ExteriorAlgebraEndMatrix ι)))
        (∑ i, (fderiv ℝ (hh i).1 y).smulRight ((eps ℝ i)ᵀ * (Wt : ExteriorAlgebraEndMatrix ι))) y :=
      HasFDerivAt.fun_sum fun i _ => (SmoothBoxSupported.df (hh i) y).smul_const _
    show _ = (∑ i, (pd i (hh i)).1 y) • (Wt : ExteriorAlgebraEndMatrix ι)
    rw [d.fderiv, exteriorDerivSymbol_apply, Finset.sum_smul]
    simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply, Finset.mul_sum, mul_smul_comm, eps_mul_eps_transpose_mul_topForm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_smul]; rfl
theorem isSmoothCompactSupportIn_smul_topForm {U : Set (ι → ℝ)} (hb : ∀ y : ι → ℝ, (∀ j, |y j| ≤ ε) → y ∈ U) (g : SmoothBoxSupported ι ℝ ε) :
    IsSmoothCompactSupportIn U fun y => g.1 y • (Wt : ExteriorAlgebraEndMatrix ι) := by
  refine ⟨g.2.1.smul contDiff_const, _, box_cpt ε, fun y hy => hb y hy, fun y hy => ?_⟩
  simp only [mem_ofPred_eq, not_forall, not_le] at hy
  obtain ⟨j, hj⟩ := hy
  show g.1 y • (Wt : ExteriorAlgebraEndMatrix ι) = 0
  rw [g.2.2 y j hj, zero_smul]
theorem top_closed {f : (ι → ℝ) → ℝ} (h : ContDiff ℝ ∞ f) (z) : dd (fderiv ℝ (fun y => f y • (Wt : ExteriorAlgebraEndMatrix ι)) z) = 0 := by
  have d := ((h.differentiable (by simp) z).hasFDerivAt).smul_const (Wt : ExteriorAlgebraEndMatrix ι)
  rw [d.fderiv, exteriorDerivSymbol_apply]
  exact Finset.sum_eq_zero fun l _ => by simp [eps_Wt]
theorem cpt_top {U : Set (ι → ℝ)} (hU : IsOpen U) (h0 : (0 : ι → ℝ) ∈ U) (hs : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ U)
    (J : ((ι → ℝ) → ExteriorAlgebraEndMatrix ι) → ℝ) (Jl : ∀ α β (a b : ℝ), IsSmoothCompactSupportIn U α → IsSmoothCompactSupportIn U β → J (fun y => a • α y + b • β y) = a * J α + b * J β)
    (Jx : ∀ α, IsCompactlyExactIn U α → J α = 0) (Jo : ∀ ε > 0, (∀ y : ι → ℝ, (∀ j, |y j| ≤ ε) → y ∈ U) → ∃ g : SmoothBoxSupported ι ℝ ε, J (fun y => g.1 y • (Wt : ExteriorAlgebraEndMatrix ι)) ≠ 0)
    {f : (ι → ℝ) → ℝ} (cf : ContDiff ℝ ∞ f) (hc : IsSmoothCompactSupportIn U fun y => f y • (Wt : ExteriorAlgebraEndMatrix ι)) (hJ : J (fun y => f y • (Wt : ExteriorAlgebraEndMatrix ι)) = 0) :
    IsCompactlyExactIn U fun y => f y • (Wt : ExteriorAlgebraEndMatrix ι) := by
  obtain ⟨ε, e0, he⟩ := box_sub hU h0
  obtain ⟨c, Q, q1, q2, q3⟩ := id hc
  obtain ⟨s, s1, hb⟩ := Sc_box q1 q3 e0
  have tc := top_closed cf
  refine Ex_of_Sc hs hc tc s1 ?_
  set α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι := fun y => f y • (Wt : ExteriorAlgebraEndMatrix ι) with hα
  have fz : ∀ y, α y = 0 → f y = 0 := fun y e => by
    have := congrFun (congrFun e Finset.univ) ∅
    simpa [hα, Wt] using this
  let F : SmoothBoxSupported ι ℝ ε := ⟨fun y => s ^ Fintype.card ι * f (s • y), contDiff_const.mul (cf.comp (f := fun y => s • y) (by fun_prop)),
    fun y j e => by simp [fz _ (q3 _ (hb y j e))]⟩
  have eF : ScalingPullback s α = fun y => F.1 y • (Wt : ExteriorAlgebraEndMatrix ι) := funext fun y => by
    simp only [ScalingPullback, hα, mul_smul_comm, Lam_Wt, smul_smul, F]; rw [mul_comm]
  have cS : IsSmoothCompactSupportIn U (ScalingPullback s α) := eF ▸ isSmoothCompactSupportIn_smul_topForm he F
  have JS : J (ScalingPullback s α) = 0 := by
    have e1 := Jx (fun y => (1 : ℝ) • ScalingPullback s α y + (-1 : ℝ) • α y) ⟨_, CS_kI_of_starShaped hs hc s1, fun y => by
      rw [dd_fderiv_kI_of_closed c tc s1]; simp [ScalingPullback, sub_eq_add_neg]⟩
    rw [Jl _ _ _ _ cS hc, hJ] at e1
    simpa using e1
  obtain ⟨g, hg⟩ := Jo ε e0 he
  rw [eF] at JS ⊢
  rcases divergence_or_exists_combination_eq_divergence e0 F g with ⟨hh, a⟩ | ⟨a, b, hh, a0, e⟩
  · have x := box_Ex he hh
    have e3 : (fun y => (∑ i, (pd i (hh i)).1 y) • (Wt : ExteriorAlgebraEndMatrix ι)) = fun y => g.1 y • (Wt : ExteriorAlgebraEndMatrix ι) :=
      funext fun y => by rw [← a y]
    rw [e3] at x
    exact absurd (Jx _ x) hg
  · have x := box_Ex he hh
    have e2 : (fun y => (∑ i, (pd i (hh i)).1 y) • (Wt : ExteriorAlgebraEndMatrix ι)) = fun y => a • (F.1 y • (Wt : ExteriorAlgebraEndMatrix ι)) + b • (g.1 y • (Wt : ExteriorAlgebraEndMatrix ι)) :=
      funext fun y => by rw [← e y, add_smul, mul_smul a, mul_smul b]
    have j := Jx _ x
    rw [e2, Jl _ _ _ _ (isSmoothCompactSupportIn_smul_topForm he F) (isSmoothCompactSupportIn_smul_topForm he g), JS, mul_zero, zero_add] at j
    have b0 : b = 0 := (mul_eq_zero.1 j).resolve_right hg
    have x2 := box_Ex he fun i => a⁻¹ • hh i
    have e4 : (fun y => (∑ i, (pd i (a⁻¹ • hh i)).1 y) • (Wt : ExteriorAlgebraEndMatrix ι)) = fun y => F.1 y • (Wt : ExteriorAlgebraEndMatrix ι) := funext fun y => by
      have : ∀ i, (pd i (a⁻¹ • hh i)).1 y = a⁻¹ * (pd i (hh i)).1 y := fun i => by rw [map_smul]; rfl
      simp only [this, ← Finset.mul_sum, ← e y, b0, zero_mul, add_zero, inv_mul_cancel_left₀ a0]
    rw [e4] at x2
    exact x2
end LocallySymmetricDeRham.StarPoincareLemma
end
end
section
open Matrix Filter Topology MeasureTheory Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryBaseChange UnitaryBaseChange.EulerPoincareKernelHomotopy
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.StarPoincareLemma
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)
structure IsEquivariantMatrixForm (φ : G → ExteriorAlgebraEndMatrix ι) : Prop where
  sm : IsLocallySmoothRestriction S.toLG φ
  eq : ∀ k ∈ S.K, ∀ x, Lam (S.adp k) * φ (x * k) = φ x
def dX (φ : G → ExteriorAlgebraEndMatrix ι) (x : G) : ExteriorAlgebraEndMatrix ι := ∑ i, eps ℝ i * rightLieDerivative₂ S.toLG (S.Y i) φ x
open Classical in
def fl (φ : G → ExteriorAlgebraEndMatrix ι) (y : ι → ℝ) : ExteriorAlgebraEndMatrix ι := if h : y ∈ S.U then S.InverseExteriorFrameMatrix (S.trans y h).choose * φ (S.trans y h).choose else 0
def lf (α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι) (x : G) : ExteriorAlgebraEndMatrix ι := S.N x * α (S.pt x)
variable {S} {φ : G → ExteriorAlgebraEndMatrix ι} {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι}
theorem chartForm_pt (h : IsEquivariantMatrixForm S φ) (x) : fl S φ (S.pt x) = S.InverseExteriorFrameMatrix x * φ x := by
  have m := S.pt_mem x
  rw [fl, dif_pos m]
  set x' := (S.trans _ m).choose with hx
  have e : S.pt x' = S.pt x := (S.trans _ m).choose_spec
  have k := S.pt_eq e.symm
  have e2 : x' = x * (x⁻¹ * x') := by group
  rw [e2, S.Ni_mul_right_of_mem_K k, mul_assoc, h.eq _ k]
theorem chartForm_eq_zero_of_notMem {y} (h : y ∉ S.U) : fl S φ y = 0 := by rw [fl, dif_neg h]
theorem contDiffAt_chartForm (h : IsEquivariantMatrixForm S φ) {y} (hy : y ∈ S.U) : ContDiffAt ℝ ∞ (fl S φ) y := by
  obtain ⟨x, rfl⟩ := S.trans y hy
  exact S.descent (S.smooth_Ni.mul h.sm) (chartForm_pt h) x
theorem lift_chartForm (h : IsEquivariantMatrixForm S φ) : lf S (fl S φ) = φ := funext fun x => by
  rw [lf, chartForm_pt h, ← mul_assoc, S.N_mul_inverseExteriorFrameMatrix, one_mul]
theorem smooth_comp_pt (h : ∀ y ∈ S.U, ContDiffAt ℝ ∞ α y) : IsLocallySmoothRestriction S.toLG fun x => α (S.pt x) :=
  S.smooth_pt₂.comp_at fun x => by
    filter_upwards [S.U_open.mem_nhds (S.pt_mem x)] with v hv using h v hv
theorem MF_lf_of_contDiffAt (h : ∀ y ∈ S.U, ContDiffAt ℝ ∞ α y) : IsEquivariantMatrixForm S (lf S α) :=
  ⟨S.smooth_N.mul (smooth_comp_pt h), fun k hk x => by
    rw [lf, lf, S.N_R hk, S.pt_R hk, ← mul_assoc, ← mul_assoc, ← Lam_mul, S.adjointP_orthogonal' hk, Lam_one, one_mul]⟩
theorem N_eps (x : G) (j : ι) : S.N x * eps ℝ j = ∑ i, S.D x j i • (eps ℝ i * S.N x) := by
  rw [Sym.N, Lam_eps, Finset.sum_mul]; simp
theorem dX_lf (h : ∀ y ∈ S.U, ContDiffAt ℝ ∞ α y) (x : G) : dX S (lf S α) x = S.N x * dd (fderiv ℝ α (S.pt x)) := by
  have cp := smooth_comp_pt h
  have e : ∀ i, rightLieDerivative₂ S.toLG (S.Y i) (fun x => α (S.pt x)) x = ∑ j, S.D x j i • fderiv ℝ α (S.pt x) (Pi.single j 1) := fun i => by
    have := (((h _ (S.pt_mem x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (S.smooth_pt₂.hR (S.Y i) x)
      (by simp [LG.ex_zero])).deriv
    refine Eq.trans this ?_
    simp only [← map_smul, ← map_sum]; congr 1; ext j; simp [Sym.D, Pi.single_apply]
  have e1 : ∀ i, rightLieDerivative₂ S.toLG (S.Y i) (lf S α) x = rightLieDerivative₂ S.toLG (S.Y i) S.N x * α (S.pt x) + S.N x * ∑ j, S.D x j i • fderiv ℝ α (S.pt x) (Pi.single j 1) :=
    fun i => by rw [← e]; exact rightDeriv_fun_mul S.smooth_N cp (S.Y i) x
  simp only [dX, e1, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, S.sum_eps_N, zero_mul, zero_add]
  rw [exteriorDerivSymbol_apply, Finset.mul_sum]
  simp only [Finset.mul_sum, ← mul_assoc, mul_smul_comm, N_eps, Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
theorem chartForm_closed (h : IsEquivariantMatrixForm S φ) (hc : ∀ x, dX S φ x = 0) {y} (hy : y ∈ S.U) : dd (fderiv ℝ (fl S φ) y) = 0 := by
  obtain ⟨x, rfl⟩ := S.trans y hy
  have := dX_lf (α := fl S φ) (fun y hy => contDiffAt_chartForm h hy) x
  rw [lift_chartForm h, hc] at this
  have e := congrArg (S.InverseExteriorFrameMatrix x * ·) this
  simp only [mul_zero, ← mul_assoc, S.Ni_mul_N, one_mul] at e
  exact e.symm
theorem auxMatrixFunction_one : S.InverseExteriorFrameMatrix 1 = 1 := by simp [Sym.InverseExteriorFrameMatrix, S.D_one, Lam_one]
theorem chartForm_zero (h : IsEquivariantMatrixForm S φ) : fl S φ 0 = φ 1 := by
  have := chartForm_pt h 1
  rwa [S.pt_one, auxMatrixFunction_one, one_mul] at this
theorem poincare_lemma_closed (hs : ∀ y ∈ S.U, ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ S.U) (h : IsEquivariantMatrixForm S φ) (hc : ∀ x, dX S φ x = 0) :
    ∃ b, IsEquivariantMatrixForm S b ∧ ∀ x, dX S b x = φ x - S.N x * (Lam 0 * φ 1) := by
  have p := fun y hy => star_poinc S.U_open hs (fun y hy => contDiffAt_chartForm h hy) (fun y hy => chartForm_closed h hc hy) y hy
  refine ⟨_, MF_lf_of_contDiffAt fun y hy => (p y hy).1, fun x => ?_⟩
  rw [dX_lf (fun y hy => (p y hy).1), (p _ (S.pt_mem x)).2, chartForm_pt h, chartForm_zero h, mul_sub, ← mul_assoc, S.N_mul_inverseExteriorFrameMatrix, one_mul]
theorem exteriorPower_zero_mul_apply (M : ExteriorAlgebraEndMatrix ι) (P Q) : ((Lam 0 : ExteriorAlgebraEndMatrix ι) * M) P Q = (0 : ℝ) ^ P.card * M P Q := by
  have : Lam (0 : Matrix ι ι ℝ) = diagonal fun P => (0 : ℝ) ^ P.card := by simpa using Lam_smul_one (ι := ι) (0 : ℝ)
  rw [this, diagonal_mul]
theorem exteriorPower_zero_mul_eq_zero {M : ExteriorAlgebraEndMatrix ι} (h : ∀ Q, M ∅ Q = 0) : (Lam 0 : ExteriorAlgebraEndMatrix ι) * M = 0 := by
  ext P Q
  rw [exteriorPower_zero_mul_apply]
  by_cases e : P = ∅
  · subst e; simp [h Q]
  · simp [Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 e)]
theorem io_mul_eq_zero (q : ι → ℝ) {M : ExteriorAlgebraEndMatrix ι} (h : ∀ P Q, P ≠ ∅ → M P Q = 0) : io q * M = 0 := by
  ext P Q
  rw [mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases e : T = ∅
  · subst e
    simp only [io, Matrix.sum_apply, Matrix.smul_apply, transpose_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases c : eps ℝ l ∅ P = 0
    · simp [c]
    · have := eps_deg l ∅ P c; simp at this
  · simp [h T Q e]
theorem exteriorPower_mul_apply_eq_zero (a : Matrix ι ι ℝ) {M : ExteriorAlgebraEndMatrix ι} (h : ∀ P Q, P ≠ ∅ → M P Q = 0) {P Q} (e : P ≠ ∅) : (Lam a * M) P Q = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases c : T = ∅
  · subst c; simp [ExteriorMultiplicationMatrices.Lam_col, e]
  · simp [h T Q c]
theorem Lam_fix (a : Matrix ι ι ℝ) {M : ExteriorAlgebraEndMatrix ι} (h : ∀ P Q, P ≠ ∅ → M P Q = 0) : Lam a * M = M := by
  ext P Q
  by_cases e : P = ∅
  · subst e
    rw [mul_apply, Finset.sum_eq_single ∅ (fun T _ c => by simp [h T Q c]) (by simp)]
    simp [ExteriorMultiplicationMatrices.Lam_col]
  · rw [exteriorPower_mul_apply_eq_zero a h e, h P Q e]
theorem eq_apply_one_of_closed_degree_zero (hs : ∀ y ∈ S.U, ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ S.U) (h : IsEquivariantMatrixForm S φ) (hc : ∀ x, dX S φ x = 0)
    (hr : ∀ x P Q, P ≠ ∅ → φ x P Q = 0) (x) : φ x = φ 1 := by
  have r0 : ∀ y P Q, P ≠ ∅ → fl S φ y P Q = 0 := fun y P Q e => by
    by_cases hy : y ∈ S.U
    · obtain ⟨x, rfl⟩ := S.trans y hy
      rw [show S.act (S.r x) 0 = S.pt x from rfl, chartForm_pt h]
      exact exteriorPower_mul_apply_eq_zero _ (hr x) e
    · simp [chartForm_eq_zero_of_notMem hy]
  have k0 : kap (fl S φ) = fun _ => 0 := funext fun y =>
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => by rw [mul_assoc, io_mul_eq_zero y (r0 _), mul_zero]
  have p := (star_poinc S.U_open hs (fun y hy => contDiffAt_chartForm h hy) (fun y hy => chartForm_closed h hc hy) _ (S.pt_mem x)).2
  rw [k0, chartForm_pt h, chartForm_zero h] at p
  have z : dd (fderiv ℝ (fun _ : ι → ℝ => (0 : ExteriorAlgebraEndMatrix ι)) (S.pt x)) = 0 := by simp
  have e1 : S.InverseExteriorFrameMatrix x * φ x = φ x := Lam_fix _ (hr x)
  rw [z, e1, Lam_fix _ (hr 1)] at p
  exact sub_eq_zero.1 p.symm
end LocallySymmetricDeRham.StarPoincareLemma
end
end
section
open Matrix Filter Topology MeasureTheory Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryBaseChange UnitaryBaseChange.EulerPoincareKernelHomotopy
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.StarPoincareLemma
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ}
  {φ : G → ExteriorAlgebraEndMatrix ι} {α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι}
def IsSupportedInCompact (φ : G → ExteriorAlgebraEndMatrix ι) : Prop := ∃ Q, IsCompact Q ∧ ∀ x, φ x ≠ 0 → x ∈ Q
theorem chartForm_eq_zero_of_notMem_image (h : IsEquivariantMatrixForm S φ) {Q : Set G} (hQ : ∀ x, φ x ≠ 0 → x ∈ Q) {y} (hy : y ∉ S.pt '' Q) : fl S φ y = 0 := by
  by_cases m : y ∈ S.U
  · obtain ⟨x, rfl⟩ := S.trans y m
    rw [show S.act (S.r x) 0 = S.pt x from rfl, chartForm_pt h]
    by_cases e : φ x = 0
    · simp [e]
    · exact absurd ⟨x, hQ x e, rfl⟩ hy
  · exact chartForm_eq_zero_of_notMem m
theorem CS_fl_of_cptG (h : IsEquivariantMatrixForm S φ) (c : IsSupportedInCompact φ) : IsSmoothCompactSupportIn S.U (fl S φ) := by
  obtain ⟨Q, q1, q2⟩ := c
  have cQ : IsCompact (S.pt '' Q) := q1.image S.smooth_pt₂.cont
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, _, cQ, ?_, fun y hy => chartForm_eq_zero_of_notMem_image h q2 hy⟩
  · by_cases m : y ∈ S.U
    · exact contDiffAt_chartForm h m
    · have : y ∉ S.pt '' Q := by rintro ⟨x, -, rfl⟩; exact m (S.pt_mem x)
      exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (cQ.isClosed.isOpen_compl.mem_nhds this) fun z hz => chartForm_eq_zero_of_notMem_image h q2 hz)
  · rintro _ ⟨x, -, rfl⟩; exact S.pt_mem x
theorem dd_fderiv_fl_eq_zero (h : IsEquivariantMatrixForm S φ) (c : IsSupportedInCompact φ) (hc : ∀ x, dX S φ x = 0) (z) : dd (fderiv ℝ (fl S φ) z) = 0 := by
  by_cases m : z ∈ S.U
  · exact chartForm_closed h hc m
  · obtain ⟨Q, q1, q2⟩ := c
    have cQ : IsCompact (S.pt '' Q) := q1.image S.smooth_pt₂.cont
    have : z ∉ S.pt '' Q := by rintro ⟨x, -, rfl⟩; exact m (S.pt_mem x)
    have e : fl S φ =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem (cQ.isClosed.isOpen_compl.mem_nhds this) fun z hz => chartForm_eq_zero_of_notMem_image h q2 hz
    simp [e.fderiv_eq]
theorem cptG_lf (h : IsSmoothCompactSupportIn S.U α) : IsSupportedInCompact (lf S α) := by
  obtain ⟨c, Q, q1, q2, q3⟩ := h
  refine ⟨_, S.proper Q q2 q1, fun x e => ?_⟩
  by_contra n
  exact e (by rw [lf, show α (S.pt x) = 0 from q3 _ n, mul_zero])
theorem IsSmoothCompactSupportIn.at {U : Set (ι → ℝ)} (h : IsSmoothCompactSupportIn U α) : ∀ y ∈ U, ContDiffAt ℝ ∞ α y := fun y _ => h.1.contDiffAt
theorem cpt_low_G (hs : ∀ y ∈ S.U, ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ S.U) (h : IsEquivariantMatrixForm S φ) (c : IsSupportedInCompact φ) (hc : ∀ x, dX S φ x = 0)
    (hr : ∀ x Q, φ x Finset.univ Q = 0) : ∃ b, IsEquivariantMatrixForm S b ∧ IsSupportedInCompact b ∧ ∀ x, dX S b x = φ x := by
  obtain ⟨κ, k1, k2⟩ := cpt_low S.U_open S.U_zero hs (CS_fl_of_cptG h c) (dd_fderiv_fl_eq_zero h c hc) fun y Q => by
    by_cases m : y ∈ S.U
    · obtain ⟨x, rfl⟩ := S.trans y m
      rw [show S.act (S.r x) 0 = S.pt x from rfl, chartForm_pt h]
      exact Lam_row _ _ (hr x) Q
    · simp [chartForm_eq_zero_of_notMem m]
  refine ⟨_, MF_lf_of_contDiffAt k1.at, cptG_lf k1, fun x => ?_⟩
  rw [dX_lf k1.at, k2, chartForm_pt h, ← mul_assoc, S.N_mul_inverseExteriorFrameMatrix, one_mul]
section int
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem cut {f : G → ℝ} (c : HasCompactSupport f) (Z : S.g) : ∃ ρ : C(G, ℝ), HasCompactSupport ρ ∧
    ∀ z t, t ∈ Icc (-1 : ℝ) 1 → f (z * S.ex Z t) ≠ 0 → ρ z = 1 := by
  have cT : IsCompact ((fun t => (S.ex Z t)⁻¹) '' Icc (-1 : ℝ) 1) :=
    isCompact_Icc.image ((S.ex_cont Z).inv)
  have cs := c.isCompact.mul cT
  obtain ⟨ρ, r1, -, r2, r3⟩ := exists_continuous_one_zero_of_isCompact cs isClosed_empty (by simp)
  exact ⟨ρ, r2, fun z t ht e => r1 ⟨z * S.ex Z t, subset_tsupport _ e, _, ⟨t, ht, rfl⟩, by simp⟩⟩
theorem cut_d {f : G → ℝ} {Z : S.g} {ρ : G → ℝ} (sup : ∀ z t, t ∈ Icc (-1 : ℝ) 1 → f (z * S.ex Z t) ≠ 0 → ρ z = 1) (z) :
    ρ z * rightLieDerivative₂ S.toLG Z f z = rightLieDerivative₂ S.toLG Z f z := by
  by_cases e : ρ z = 1
  · simp [e]
  · have : (fun t => f (z * S.ex Z t)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by simp) (show (0 : ℝ) < 1 by simp)] with t ht
      by_contra n; exact e (sup z t ht n)
    simp [rightLieDerivative₂, this.deriv_eq]
theorem integrable_rightDeriv {f : G → ℝ} (h : IsLocallySmoothRestriction S.toLG f) (c : HasCompactSupport f) (Z : S.g) : Integrable (rightLieDerivative₂ S.toLG Z f) μ := by
  obtain ⟨ρ, r2, sup⟩ := cut c Z
  have := Continuous.integrable_of_hasCompactSupport (μ := μ) (ρ.continuous.mul (h.smooth_rightLieDerivative Z).cont) r2.mul_right
  exact this.congr (.of_forall fun z => cut_d sup z)
theorem integral_dR_eq_zero₂ {f : G → ℝ} (h : IsLocallySmoothRestriction S.toLG f) (c : HasCompactSupport f) (Z : S.g) : ∫ x, rightLieDerivative₂ S.toLG Z f x ∂μ = 0 := by
  obtain ⟨ρ, r2, sup⟩ := cut c Z
  have a := h.par_R μ (B := fun z => ρ z • ContinuousLinearMap.id ℝ ℝ) (g := id) (g' := fun _ => 1)
    (by fun_prop) (r2.smul_right) continuous_id continuous_const Z 1
  have L : rightLieDerivative₂ S.toLG Z (fun x => ∫ z, (ρ z • ContinuousLinearMap.id ℝ ℝ) (f (id z * x * 1)) ∂μ) 1 = 0 := by
    have : (fun t => ∫ z, (ρ z • ContinuousLinearMap.id ℝ ℝ) (f (id z * (1 * S.ex Z t) * 1)) ∂μ) =ᶠ[𝓝 0] fun _ => ∫ z, f z ∂μ := by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by simp) (show (0 : ℝ) < 1 by simp)] with t ht
      have e : ∀ z, (ρ z • ContinuousLinearMap.id ℝ ℝ) (f (id z * (1 * S.ex Z t) * 1)) = f (z * S.ex Z t) := fun z => by
        by_cases q : f (z * S.ex Z t) = 0
        · simp [q]
        · simp [sup z t ht q]
      simp only [e]; exact integral_mul_right_eq_self f (S.ex Z t)
    simp only [rightLieDerivative₂]; simpa using this.deriv_eq
  have R : ∀ z, (ρ z • ContinuousLinearMap.id ℝ ℝ) (rightLieDerivative₂ S.toLG Z (fun x => f (id z * x * 1)) 1) = rightLieDerivative₂ S.toLG Z f z := fun z => by
    have e : rightLieDerivative₂ S.toLG Z (fun x => f (id z * x * 1)) 1 = rightLieDerivative₂ S.toLG Z f z := by simp [rightLieDerivative₂]
    rw [e]; simpa using cut_d sup z
  rw [L] at a
  simp only [R] at a
  exact a.symm
def TopCoefficientIntegral (S : Sym G A ι κ) (α : (ι → ℝ) → ExteriorAlgebraEndMatrix ι) : ℝ := ∫ x, lf S α x Finset.univ ∅ ∂μ
theorem ent_cpt {b : G → ExteriorAlgebraEndMatrix ι} (h : IsSupportedInCompact b) (P Q) : HasCompactSupport fun x => b x P Q := by
  obtain ⟨C, c1, c2⟩ := h
  refine HasCompactSupport.intro c1 fun x hx => ?_
  by_contra n
  exact hx (c2 x fun e => n (by simp [e]))
theorem integrable_lf_entry (h : IsSmoothCompactSupportIn S.U α) (P Q) : Integrable (fun x => lf S α x P Q) μ :=
  Continuous.integrable_of_hasCompactSupport ((MF_lf_of_contDiffAt h.at).sm.ent P Q).cont (ent_cpt (cptG_lf h) P Q)
theorem Jm_smul_add_smul {α β : (ι → ℝ) → ExteriorAlgebraEndMatrix ι} (a b : ℝ) (h : IsSmoothCompactSupportIn S.U α) (h' : IsSmoothCompactSupportIn S.U β) :
    TopCoefficientIntegral μ S (fun y => a • α y + b • β y) = a * TopCoefficientIntegral μ S α + b * TopCoefficientIntegral μ S β := by
  have e : ∀ x, lf S (fun y => a • α y + b • β y) x Finset.univ ∅ = a * lf S α x Finset.univ ∅ + b * lf S β x Finset.univ ∅ := fun x => by
    simp [lf, mul_add, mul_smul_comm]
  simp only [TopCoefficientIntegral, e]
  rw [integral_add ((integrable_lf_entry μ h _ _).const_mul a) ((integrable_lf_entry μ h' _ _).const_mul b), integral_const_mul, integral_const_mul]
theorem rightDeriv_entry {b : G → ExteriorAlgebraEndMatrix ι} (h : IsLocallySmoothRestriction S.toLG b) (Z x P Q) : rightLieDerivative₂ S.toLG Z b x P Q = rightLieDerivative₂ S.toLG Z (fun x => b x P Q) x :=
  (UnitaryBaseChange.hasDerivAt_ent (h.hR Z x) P Q).deriv.symm
theorem Jm_eq_zero_of_exact (h : IsCompactlyExactIn S.U α) : TopCoefficientIntegral μ S α = 0 := by
  obtain ⟨κ', k1, k2⟩ := h
  obtain rfl : (fun y => dd (fderiv ℝ κ' y)) = α := funext k2
  have sm := (MF_lf_of_contDiffAt (S := S) k1.at).sm
  have cp := cptG_lf (S := S) k1
  have e : ∀ x, lf S (fun y => dd (fderiv ℝ κ' y)) x Finset.univ ∅ =
      ∑ i, ∑ T, eps ℝ i Finset.univ T * rightLieDerivative₂ S.toLG (S.Y i) (fun x => lf S κ' x T ∅) x := fun x => by
    rw [lf, ← dX_lf k1.at, dX, Matrix.sum_apply]
    simp only [mul_apply, rightDeriv_entry sm]
  simp only [TopCoefficientIntegral, e]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun T _ => (integrable_rightDeriv μ (sm.ent T ∅) (ent_cpt cp T ∅) _).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finset_sum _ fun T _ => (integrable_rightDeriv μ (sm.ent T ∅) (ent_cpt cp T ∅) _).const_mul _]
  refine Finset.sum_eq_zero fun T _ => ?_
  rw [integral_const_mul, integral_dR_eq_zero₂ μ (sm.ent T ∅) (ent_cpt cp T ∅), mul_zero]
theorem N_Wt (x : G) : (S.N x * (Wt : ExteriorAlgebraEndMatrix ι)) Finset.univ ∅ = (S.D x).det := by
  rw [mul_apply, Finset.sum_eq_single Finset.univ (fun T _ c => by simp [Wt, Matrix.single_apply, Ne.symm c]) (by simp)]
  simp [Wt, Sym.N, Lam_univ]
theorem exists_Jm_ne_zero {ε : ℝ} (e0 : 0 < ε) (hb : ∀ y : ι → ℝ, (∀ j, |y j| ≤ ε) → y ∈ S.U) :
    ∃ g : SmoothBoxSupported ι ℝ ε, TopCoefficientIntegral μ S (fun y => g.1 y • (Wt : ExteriorAlgebraEndMatrix ι)) ≠ 0 := by
  obtain ⟨χ, c1, c2, c3, c4⟩ := bump (ι := ι) (b := 0) (m := ε ^ 2) (by positivity)
  let g : SmoothBoxSupported ι ℝ ε := ⟨χ, c1, fun y j e => c4 y (by
    have := Finset.single_le_sum (f := fun i => y i * y i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
    have q : ε ^ 2 ≤ y j * y j := by rw [← abs_mul_abs_self, sq]; exact mul_self_le_mul_self e0.le e.le
    exact q.trans this)⟩
  have cs := isSmoothCompactSupportIn_smul_topForm hb g
  refine ⟨g, ne_of_gt ?_⟩
  have e : ∀ x, lf S (fun y => g.1 y • (Wt : ExteriorAlgebraEndMatrix ι)) x Finset.univ ∅ = χ (S.pt x) * (S.D x).det := fun x => by
    rw [lf, mul_smul_comm, Matrix.smul_apply, N_Wt]; rfl
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) ((MF_lf_of_contDiffAt cs.at).sm.ent _ _).cont
    (ent_cpt (cptG_lf cs) _ _) (fun x => ?_) ?_
  · simp only [Pi.zero_apply, e]; exact mul_nonneg (c2 _).1 (S.D_pos x).le
  · rw [e, S.pt_one, c3 0 (by simp [dotProduct]), S.D_one]; simp
theorem cpt_top_G (hs : ∀ y ∈ S.U, ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ S.U) (h : IsEquivariantMatrixForm S φ) (c : IsSupportedInCompact φ) (hc : ∀ x, dX S φ x = 0)
    (hr : ∀ x P Q, (P ≠ Finset.univ ∨ Q ≠ ∅) → φ x P Q = 0) (hJ : ∫ x, φ x Finset.univ ∅ ∂μ = 0) :
    ∃ b, IsEquivariantMatrixForm S b ∧ IsSupportedInCompact b ∧ ∀ x, dX S b x = φ x := by
  have cs := CS_fl_of_cptG h c
  have ent : ∀ y P Q, (P ≠ Finset.univ ∨ Q ≠ ∅) → fl S φ y P Q = 0 := fun y P Q e => by
    by_cases m : y ∈ S.U
    · obtain ⟨x, rfl⟩ := S.trans y m
      rw [show S.act (S.r x) 0 = S.pt x from rfl, chartForm_pt h, mul_apply]
      refine Finset.sum_eq_zero fun T _ => ?_
      by_cases q : T = Finset.univ ∧ Q = ∅
      · obtain ⟨rfl, rfl⟩ := q
        have : P ≠ Finset.univ := by simpa using e
        have : S.InverseExteriorFrameMatrix x P Finset.univ = 0 := Lam_deg _ _ _ fun c => this (Finset.eq_univ_of_card _ (by simpa using c))
        simp [this]
      · rw [hr x T Q (by tauto), mul_zero]
    · simp [chartForm_eq_zero_of_notMem m]
  set f : (ι → ℝ) → ℝ := fun y => fl S φ y Finset.univ ∅ with hf
  have ef : fl S φ = fun y => f y • (Wt : ExteriorAlgebraEndMatrix ι) := funext fun y => by
    ext P Q
    by_cases q : P = Finset.univ ∧ Q = ∅
    · obtain ⟨rfl, rfl⟩ := q; simp [hf, Wt]
    · rw [ent y P Q (by tauto), Matrix.smul_apply]
      have : (Wt : ExteriorAlgebraEndMatrix ι) P Q = 0 := by
        simp only [Wt, Matrix.single_apply]; rw [if_neg]; tauto
      simp [this]
  have cf : ContDiff ℝ ∞ f := (UnitaryBaseChange.ent (Finset.univ : Finset ι) (∅ : Finset ι)).contDiff.comp cs.1
  have x := cpt_top S.U_open S.U_zero hs (TopCoefficientIntegral μ S) (fun α β a b h1 h2 => Jm_smul_add_smul μ a b h1 h2) (fun α => Jm_eq_zero_of_exact μ)
    (fun ε e0 hb => exists_Jm_ne_zero μ e0 hb) cf (ef ▸ cs) (by rw [← ef, TopCoefficientIntegral, lift_chartForm h]; exact hJ)
  rw [← ef] at x
  obtain ⟨κ', k1, k2⟩ := x
  refine ⟨_, MF_lf_of_contDiffAt k1.at, cptG_lf k1, fun x => ?_⟩
  rw [dX_lf k1.at, k2, chartForm_pt h, ← mul_assoc, S.N_mul_inverseExteriorFrameMatrix, one_mul]
end int
end LocallySymmetricDeRham.StarPoincareLemma
end
end
