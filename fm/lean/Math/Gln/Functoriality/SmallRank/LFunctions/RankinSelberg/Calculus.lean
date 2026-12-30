import Mathlib
section
open MeasureTheory Filter Topology Set
open scoped ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
variable {A E W Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace Y] {ν : Measure Y} {s : Set A}
theorem at_of {f : A → E} (hs : IsOpen s) (h : ContDiffOn ℝ ∞ f s) {x} (hx : x ∈ s) : ContDiffAt ℝ ∞ f x :=
  h.contDiffAt (hs.mem_nhds hx)
theorem le_inf (i : ℕ) : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
theorem contDiffAt_iteratedFDeriv_smooth {f : A → E} {x} (h : ContDiffAt ℝ ∞ f x) (i : ℕ) : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ i f) x :=
  h.iteratedFDeriv_right (by exact_mod_cast le_top)
theorem hasFDerivAt_iteratedFDeriv_curryLeft {f : A → E} {x} (h : ContDiffAt ℝ ∞ f x) (i : ℕ) :
    HasFDerivAt (iteratedFDeriv ℝ i f) (iteratedFDeriv ℝ (i + 1) f x).curryLeft x := by
  have := ((contDiffAt_iteratedFDeriv_smooth h i).differentiableAt (by simp)).hasFDerivAt
  rwa [fderiv_iteratedFDeriv] at this
theorem meas_fd [FiniteDimensional ℝ A] {F : Y → A → E} (hs : IsOpen s) {x} (hx : x ∈ s)
    (d : ∀ y, DifferentiableAt ℝ (F y) x) (m : ∀ M ∈ s, AEStronglyMeasurable (F · M) ν) :
    AEStronglyMeasurable (fun y => fderiv ℝ (F y) x) ν := by
  let b := Module.finBasis ℝ A
  have e : ∀ L : A →L[ℝ] E, L = ∑ i, ContinuousLinearMap.smulRightL ℝ A E (LinearMap.toContinuousLinearMap (b.coord i)) (L (b i)) :=
    fun L => ContinuousLinearMap.ext fun v => by
      conv_lhs => rw [← b.sum_repr v, map_sum]
      simp
  have k : ∀ v, AEStronglyMeasurable (fun y => fderiv ℝ (F y) x v) ν := fun v => by
    have t : Tendsto (fun n : ℕ => x + ((n : ℝ))⁻¹ • v) atTop (𝓝 x) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ).smul_const v).const_add x
    obtain ⟨N, hN⟩ := eventually_atTop.1 (t.eventually (hs.mem_nhds hx))
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) y => ((n + N : ℕ) : ℝ) • (F y (x + (((n + N : ℕ) : ℝ))⁻¹ • v) - F y x))
      (fun n => ((m _ (hN _ (by omega))).sub (m _ hx)).const_smul _) (.of_forall fun y => ?_)
    refine ((d y).hasFDerivAt.lim v (c := fun n : ℕ => (n : ℝ)) (l := atTop) ?_).comp (tendsto_add_atTop_nat N)
    simpa using tendsto_natCast_atTop_atTop (R := ℝ)
  rw [funext fun y => e (fderiv ℝ (F y) x)]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (ContinuousLinearMap.continuous _).comp_aestronglyMeasurable (k _)
theorem aestronglyMeasurable_iteratedFDeriv [FiniteDimensional ℝ A] {F : Y → A → E} (hs : IsOpen s) (d : ∀ y, ContDiffOn ℝ ∞ (F y) s)
    (m : ∀ M ∈ s, AEStronglyMeasurable (F · M) ν) (i : ℕ) :
    ∀ M ∈ s, AEStronglyMeasurable (fun y => iteratedFDeriv ℝ i (F y) M) ν := by
  induction i with
  | zero => exact fun M h => (continuousMultilinearCurryFin0 ℝ A E).symm.continuous.comp_aestronglyMeasurable (m M h)
  | succ i ih =>
    intro M h
    have := meas_fd hs h (fun y => (contDiffAt_iteratedFDeriv_smooth (at_of hs (d y) h) i).differentiableAt (by simp)) ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => A) E).symm.continuous.comp_aestronglyMeasurable this
theorem smooth_int [FiniteDimensional ℝ A] [CompleteSpace E] {F : Y → A → E} (hs : IsOpen s) (d : ∀ y, ContDiffOn ℝ ∞ (F y) s)
    (m : ∀ M ∈ s, AEStronglyMeasurable (F · M) ν)
    (b : ∀ i, ∃ b, Integrable b ν ∧ ∀ y, ∀ M ∈ s, ‖iteratedFDeriv ℝ i (F y) M‖ ≤ b y) :
    ContDiffOn ℝ ∞ (fun M => ∫ y, F y M ∂ν) s ∧ ∀ i, ∀ M ∈ s, Integrable (fun y => iteratedFDeriv ℝ i (F y) M) ν ∧
      iteratedFDeriv ℝ i (fun M => ∫ y, F y M ∂ν) M = ∫ y, iteratedFDeriv ℝ i (F y) M ∂ν := by
  have it : ∀ i, ∀ M ∈ s, Integrable (fun y => iteratedFDeriv ℝ i (F y) M) ν := fun i M h =>
    let ⟨b, b1, b2⟩ := b i; b1.mono' (aestronglyMeasurable_iteratedFDeriv hs d m i M h) (.of_forall fun y => b2 y M h)
  have fd : ∀ i, ∀ M ∈ s, HasFDerivAt (fun M => ∫ y, iteratedFDeriv ℝ i (F y) M ∂ν)
      (∫ y, iteratedFDeriv ℝ (i + 1) (F y) M ∂ν).curryLeft M := fun i M h => by
    obtain ⟨b, b1, b2⟩ := b (i + 1)
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => A) E
    have := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun M y => iteratedFDeriv ℝ i (F y) M)
      (F' := fun M y => e (iteratedFDeriv ℝ (i + 1) (F y) M)) (hs.mem_nhds h)
      (mem_of_superset (hs.mem_nhds h) fun M h => aestronglyMeasurable_iteratedFDeriv hs d m i M h) (it i M h)
      (e.continuous.comp_aestronglyMeasurable (it _ M h).1)
      (.of_forall fun y M h => by rw [e.norm_map]; exact b2 y M h) b1 (.of_forall fun y M h => hasFDerivAt_iteratedFDeriv_curryLeft (at_of hs (d y) h) i)
    let e' : (A [×(i + 1)]→L[ℝ] E) ≃L[ℝ] (A →L[ℝ] A [×i]→L[ℝ] E) := e.toContinuousLinearEquiv
    have e2 := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (E := A [×(i + 1)]→L[ℝ] E) (F := A →L[ℝ] A [×i]→L[ℝ] E)
      (μ := ν) e' fun y => iteratedFDeriv ℝ (i + 1) (F y) M
    exact this.congr_fderiv e2
  have T : HasFTaylorSeriesUpToOn ∞ (fun M => ∫ y, F y M ∂ν) (fun M i => ∫ y, iteratedFDeriv ℝ i (F y) M ∂ν) s :=
    ⟨fun M h => ((continuousMultilinearCurryFin0 ℝ A E).toContinuousLinearEquiv.integral_comp_comm (μ := ν)
      fun y => iteratedFDeriv ℝ 0 (F y) M).symm,
      fun i _ M h => (fd i M h).hasFDerivWithinAt, fun i _ M h => (fd i M h).continuousAt.continuousWithinAt⟩
  refine ⟨T.contDiffOn, fun i M h => ⟨it i M h, ?_⟩⟩
  rw [← iteratedFDerivWithin_of_isOpen i hs h]
  exact (T.eq_iteratedFDerivWithin_of_uniqueDiffOn (le_inf i) hs.uniqueDiffOn h).symm
theorem iso_aux {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃ₗᵢ[ℝ] G) (f : A → F) (g : A → G) (h : ∀ x, g x = e (f x)) (x j) :
    ‖iteratedFDeriv ℝ j g x‖ = ‖iteratedFDeriv ℝ j f x‖ := by
  rw [show g = e ∘ f from funext h]; exact e.norm_iteratedFDeriv_comp_left f x j
theorem norm_iteratedFDeriv_iteratedFDeriv (i : ℕ) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : A → E) (j : ℕ) (x : A),
    ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ i f) x‖ = ‖iteratedFDeriv ℝ (j + i) f x‖ := by
  induction i with
  | zero =>
    intro E _ _ f j x
    rw [iteratedFDeriv_zero_eq_comp]
    exact LinearIsometryEquiv.norm_iteratedFDeriv_comp_left _ _ x j
  | succ i ih =>
    intro E _ _ f j x
    rw [show j + (i + 1) = j + 1 + i by omega, ← ih, ← norm_iteratedFDeriv_fderiv]
    have := iso_aux (F := A →L[ℝ] A [×i]→L[ℝ] E) (G := A [×(i + 1)]→L[ℝ] E)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => A) E).symm (fderiv ℝ (iteratedFDeriv ℝ i f))
      (iteratedFDeriv ℝ (i + 1) f) (fun _ => rfl) x j
    exact this
theorem iteratedFDeriv_comp_affine {f : A → E} (hs : IsOpen s) (h : ContDiffOn ℝ ∞ f s) (L : W →L[ℝ] A) (c : A) {x} (hx : L x + c ∈ s) (i : ℕ) :
    iteratedFDeriv ℝ i (fun z => f (L z + c)) x = (iteratedFDeriv ℝ i f (L x + c)).compContinuousLinearMap fun _ => L := by
  have o : IsOpen ((· + c) ⁻¹' s) := hs.preimage (by fun_prop)
  have o' := o.preimage L.continuous
  have := L.iteratedFDerivWithin_comp_right (f := fun z => f (z + c)) (s := (· + c) ⁻¹' s) (h.comp (by fun_prop) fun _ h => h)
    o.uniqueDiffOn o'.uniqueDiffOn (x := x) hx (le_inf i)
  rwa [iteratedFDerivWithin_of_isOpen i o' hx, iteratedFDerivWithin_of_isOpen i o hx, iteratedFDeriv_comp_add_right] at this
theorem norm_aff {f : A → E} (hs : IsOpen s) (h : ContDiffOn ℝ ∞ f s) (L : W →L[ℝ] A) (c : A) {x} (hx : L x + c ∈ s) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun z => f (L z + c)) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x + c)‖ * ‖L‖ ^ i := by
  rw [iteratedFDeriv_comp_affine hs h L c hx]
  simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ i f (L x + c)) fun _ => L
theorem mixed {G : A × W → E} {O : Set W} (hs : IsOpen s) (hO : IsOpen O) (h : ContDiffOn ℝ ∞ G (s ×ˢ O)) {M : A} (hM : M ∈ s) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun x => iteratedFDeriv ℝ i (fun z => G (z, x)) M) O ∧ ∀ j, ∀ x ∈ O,
      ‖iteratedFDeriv ℝ j (fun x => iteratedFDeriv ℝ i (fun z => G (z, x)) M) x‖ ≤ ‖iteratedFDeriv ℝ (j + i) G (M, x)‖ := by
  have hS := hs.prod hO
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := E) fun _ : Fin i => ContinuousLinearMap.inl ℝ A W
  have nL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun f =>
    (f.norm_compContinuousLinearMap_le _).trans (by
      rw [one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
        ContinuousLinearMap.norm_inl_le_one ..))
  have e : EqOn (fun x => iteratedFDeriv ℝ i (fun z => G (z, x)) M)
      (L ∘ fun x => iteratedFDeriv ℝ i G (ContinuousLinearMap.inr ℝ A W x + (M, 0))) O := fun x hx => by
    have := iteratedFDeriv_comp_affine hS h (.inl ℝ A W) (0, x) (x := M) (by simpa using ⟨hM, hx⟩) i
    simpa [L] using this
  have h' : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ i G) (s ×ˢ O) := fun z hz => (contDiffAt_iteratedFDeriv_smooth (at_of hS h hz) i).contDiffWithinAt
  have c : ContDiffOn ℝ ∞ (fun x => iteratedFDeriv ℝ i G (ContinuousLinearMap.inr ℝ A W x + (M, 0))) O :=
    h'.comp (by fun_prop) fun x hx => by simpa using ⟨hM, hx⟩
  refine ⟨(L.contDiff.comp_contDiffOn c).congr e, fun j x hx => ?_⟩
  rw [((e.eventuallyEq_of_mem (hO.mem_nhds hx)).iteratedFDeriv ℝ j).eq_of_nhds]
  refine (L.norm_iteratedFDeriv_comp_left (at_of hO c hx) (le_inf j)).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) nL).trans ((norm_aff hS h' _ _ (by simpa using ⟨hM, hx⟩) j).trans ?_)
  rw [norm_iteratedFDeriv_iteratedFDeriv]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..))).trans_eq ?_
  simp
theorem norm_comp {f : A → E} (hs : IsOpen s) (h : ContDiffOn ℝ ∞ f s) {t : Set W} (ht : IsOpen t) {P : W → A}
    (hP : ContDiffOn ℝ ∞ P t) (m : MapsTo P t s) {x} (hx : x ∈ t) {n : ℕ} {C D : ℝ}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (P x)‖ ≤ C) (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i P x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun z => f (P z)) x‖ ≤ n.factorial * C * D ^ n := by
  rw [← iteratedFDerivWithin_of_isOpen n ht hx]
  exact norm_iteratedFDerivWithin_comp_le h hP (le_inf n) hs.uniqueDiffOn ht.uniqueDiffOn m hx
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hs (m hx)]; exact hC i hi)
    (fun i a b => by rw [iteratedFDerivWithin_of_isOpen i ht hx]; exact hD i a b)
theorem unif {X : Type} [TopologicalSpace X] {P : W → A} {c : X → W} {K0 : Set X} (hK : IsCompact K0) (hc : Continuous c)
    (h : ∀ x ∈ K0, ContDiffAt ℝ ∞ P (c x)) (n : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ i ≤ n, ∀ x ∈ K0, ‖iteratedFDeriv ℝ i P (c x)‖ ≤ D := by
  have : ∀ i, ∃ D, ∀ x ∈ K0, ‖iteratedFDeriv ℝ i P (c x)‖ ≤ D := fun i => hK.exists_bound_of_continuousOn
    fun x hx => ((contDiffAt_iteratedFDeriv_smooth (h x hx) i).continuousAt.comp hc.continuousAt).continuousWithinAt
  choose D hD using this
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1), |D i|, le_add_of_nonneg_right (by positivity), fun i hi x hx => ?_⟩
  have := Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  linarith [hD i x hx, le_abs_self (D i)]
theorem sum_choose {n : ℕ} {u v : ℕ → ℝ} {a b : ℝ} (u0 : ∀ i, 0 ≤ u i) (v0 : ∀ i, 0 ≤ v i) (ha : ∀ i ≤ n, u i ≤ a)
    (hb : ∀ i ≤ n, v i ≤ b) : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * u i * v (n - i) ≤ 2 ^ n * a * b := by
  have a0 := (u0 0).trans (ha 0 n.zero_le)
  refine (Finset.sum_le_sum (g := fun i => (n.choose i : ℝ) * (a * b)) fun i hi => ?_).trans_eq ?_
  · rw [mul_assoc]
    have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    gcongr
    exacts [v0 _, ha i this, hb _ (Nat.sub_le _ _)]
  · rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {f : W → ℂ} {g : W → F} {O : Set W}
theorem norm_iteratedFDeriv_smul_le_two_pow (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) {x} (hx : x ∈ O) {n : ℕ} {a b : ℝ}
    (ha : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ a) (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ b) :
    ‖iteratedFDeriv ℝ n (fun z => f z • g z) x‖ ≤ 2 ^ n * a * b := by
  have := norm_iteratedFDerivWithin_smul_le hf hg hO.uniqueDiffOn hx (le_inf n)
  simp only [iteratedFDerivWithin_of_isOpen _ hO hx] at this
  exact this.trans (sum_choose (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ha hb)
theorem smooth_smul (hO : IsOpen O) (hf : ContDiff ℝ ∞ f) (hg : ContDiffOn ℝ ∞ g O) (h : tsupport f ⊆ O) :
    ContDiff ℝ ∞ fun z => f z • g z := contDiff_iff_contDiffAt.2 fun x => by
  by_cases hx : x ∈ tsupport f
  · exact hf.contDiffAt.smul (at_of hO hg (h hx))
  · exact contDiffAt_const.congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 hx).mono fun z e => by
      simp only [e]; exact zero_smul _ _)
end
theorem continuous_mul_of_tsupport_subset {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {f : X → ℂ} {O : Set X} (hO : IsOpen O)
    (hf : Continuous f) (h : tsupport f ⊆ O) {p : Z → X} (hp : Continuous p) {g : Z → ℂ} (hg : ContinuousOn g (p ⁻¹' O)) :
    Continuous fun z => f (p z) * g z := continuous_of_tsupport fun z hz =>
  (hf.comp hp).continuousAt.mul (hg.continuousAt ((hO.preimage hp).mem_nhds (h
    (tsupport_comp_subset_preimage f hp (tsupport_mul_subset_left hz)))))
theorem four_dec {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] {K0 : Set V} (hK : IsCompact K0) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (H : V → F) (a : ℝ), ContDiff ℝ ∞ H → tsupport H ⊆ K0 →
    (∀ j ≤ N, ∀ x ∈ K0, ‖iteratedFDeriv ℝ j H x‖ ≤ a) → 0 ≤ a → ∀ y, ‖𝓕 H y‖ ≤ C * a * (1 + ‖y‖) ^ (-(N : ℝ)) := by
  have v0 : 0 ≤ volume.real K0 := measureReal_nonneg
  refine ⟨2 ^ N * (2 * (2 ^ N * ((N + 1) * volume.real K0))), by positivity, fun {F} _ _ _ H a h s b a0 y => ?_⟩
  have cs : ∀ j, HasCompactSupport (iteratedFDeriv ℝ j H) := fun j =>
    HasCompactSupport.iteratedFDeriv (𝕜 := ℝ) (f := H) (hK.of_isClosed_subset (isClosed_tsupport _) s) j
  have I : ∀ j ≤ N, ∫ v, ‖iteratedFDeriv ℝ j H v‖ ≤ volume.real K0 * a := fun j hj => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K0) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun e => hx (s (tsupport_iteratedFDeriv_subset j e)), norm_zero]]
    exact (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const (f := fun v => ‖iteratedFDeriv ℝ j H v‖) hK.measure_lt_top fun x hx => by
      rw [norm_norm]; exact b j hj x hx).trans_eq (mul_comm _ _))
  have k : ∀ n ≤ N, ‖y‖ ^ n * ‖𝓕 H y‖ ≤ 2 ^ N * ((N + 1) * volume.real K0) * a := fun n hn => by
    have := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := ⊤) h (fun k j hk _ => by
      obtain rfl : k = 0 := by simpa using hk
      simpa using ((h.continuous_iteratedFDeriv (le_inf j)).integrable_of_hasCompactSupport (cs j)).norm)
      (k := 0) (n := n) le_rfl le_top y
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add, Finset.range_one,
      Finset.singleton_product, Finset.sum_map, Function.Embedding.sectR_apply] at this
    refine this.trans ?_
    rw [mul_assoc]
    refine mul_le_mul (pow_le_pow_right₀ one_le_two hn) ?_ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ (volume.real K0 * a) fun j hj => I j (by have := Finset.mem_range.1 hj; omega)).trans ?_
    rw [Finset.card_range, nsmul_eq_mul, mul_assoc]
    gcongr; exact_mod_cast Nat.succ_le_succ hn
  have p : 0 < 1 + ‖y‖ := by positivity
  rw [Real.rpow_neg p.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have := add_pow_le zero_le_one (norm_nonneg y) N
  have t : (2 : ℝ) ^ (N - 1) ≤ 2 ^ N := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
  have k0 := k 0 N.zero_le
  have kN := k N le_rfl
  calc ‖𝓕 H y‖ * (1 + ‖y‖) ^ N ≤ ‖𝓕 H y‖ * (2 ^ N * (1 ^ N + ‖y‖ ^ N)) := by
        gcongr; exact this.trans (by gcongr)
    _ = 2 ^ N * (‖y‖ ^ 0 * ‖𝓕 H y‖ + ‖y‖ ^ N * ‖𝓕 H y‖) := by ring
    _ ≤ _ := by rw [mul_assoc]; gcongr; linarith
end RankinSelbergTheory.A1
end
end
section
open MeasureTheory Filter Topology Set
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.S1
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
  {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
def ψa (a : A → ℂ) (p : A × A) : ℂ := a (Ring.inverse p.1 * p.2)
theorem contDiffOn_units_prod_univ {a : A → ℂ} (ha : ContDiff ℝ ∞ a) : ContDiffOn ℝ ∞ (ψa a) ({M : A | IsUnit M} ×ˢ univ) := by
  rintro ⟨M, R⟩ ⟨hM, -⟩
  obtain ⟨u, rfl⟩ := hM
  refine ContDiffAt.contDiffWithinAt ?_
  exact ha.contDiffAt.comp ((u : A), R) (((contDiffAt_ringInverse ℝ u).comp ((u : A), R) contDiffAt_fst).mul contDiffAt_snd)
theorem ψa_part (a : A → ℂ) (R M : A) : (fun z => ψa a (ContinuousLinearMap.inl ℝ A A z + (0, R))) =
    fun z => a (Ring.inverse z * R) := funext fun z => by simp [ψa]
theorem norm_part {a : A → ℂ} (ha : ContDiff ℝ ∞ a) {M R : A} (hM : IsUnit M) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun z => a (Ring.inverse z * R)) M‖ ≤ ‖iteratedFDeriv ℝ i (ψa a) (M, R)‖ := by
  have h := RankinSelbergTheory.A1.norm_aff (Units.isOpen.prod isOpen_univ) (contDiffOn_units_prod_univ ha) (ContinuousLinearMap.inl ℝ A A) (0, R)
    (x := M) (by simpa using hM) i
  rw [ψa_part a R M] at h
  simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one _ _ _)))
theorem contDiffAt_comp_inverse_mul {a : A → ℂ} (ha : ContDiff ℝ ∞ a) (R : A) {M : A} (hM : IsUnit M) :
    ContDiffAt ℝ ∞ (fun z => a (Ring.inverse z * R)) M := by
  obtain ⟨u, rfl⟩ := hM
  exact ha.contDiffAt.comp (u : A) ((contDiffAt_ringInverse ℝ u).mul contDiffAt_const)
theorem iteratedFDeriv_convolution_eq_integral [T2Space Y] {a : A → ℂ} (ha : ContDiff ℝ ∞ a) {r : Y → A} (hr : Continuous r) {f : Y → ℂ}
    (hf : Continuous f) {s0 S : Set A} (so : IsOpen s0) (s1 : (1 : A) ∈ s0) (hS : IsCompact S) (s0S : s0 ⊆ S)
    (Su : ∀ M ∈ S, IsUnit M) {Kc : Set Y} (hK : IsCompact Kc) (hz : ∀ y ∉ Kc, ∀ M ∈ s0, a (Ring.inverse M * r y) = 0) :
    ContDiffAt ℝ ∞ (fun M => ∫ y, a (Ring.inverse M * r y) * f y ∂ν) 1 ∧ ∀ i,
      Integrable (fun y => f y • iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * r y)) 1) ν ∧
      iteratedFDeriv ℝ i (fun M => ∫ y, a (Ring.inverse M * r y) * f y ∂ν) 1 =
        ∫ y, f y • iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * r y)) 1 ∂ν := by
  let F : Y → A → ℂ := fun y M => a (Ring.inverse M * r y) * f y
  have eqF : ∀ y, F y = f y • fun M => a (Ring.inverse M * r y) := fun y => funext fun M => by
    simp [F, smul_eq_mul, mul_comm]
  have dF : ∀ y, ContDiffOn ℝ ∞ (F y) s0 := fun y M hM =>
    ((contDiffAt_comp_inverse_mul ha (r y) (Su M (s0S hM))).mul contDiffAt_const).contDiffWithinAt
  have m : ∀ M ∈ s0, AEStronglyMeasurable (F · M) ν := fun M _ =>
    ((ha.continuous.comp (continuous_const.mul hr)).mul hf).aestronglyMeasurable
  have b : ∀ i, ∃ b, Integrable b ν ∧ ∀ y, ∀ M ∈ s0, ‖iteratedFDeriv ℝ i (F y) M‖ ≤ b y := fun i => by
    have co : ContinuousOn (iteratedFDeriv ℝ i (ψa a)) ({M : A | IsUnit M} ×ˢ univ) := fun p hp =>
      (RankinSelbergTheory.A1.contDiffAt_iteratedFDeriv_smooth (RankinSelbergTheory.A1.at_of (Units.isOpen.prod isOpen_univ) (contDiffOn_units_prod_univ ha) hp) i).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := (hS.prod (hK.image hr)).exists_bound_of_continuousOn
      (co.mono fun p hp => ⟨Su _ hp.1, trivial⟩)
    refine ⟨Kc.indicator fun y => ‖f y‖ * C, ((hf.norm.mul continuous_const).continuousOn.integrableOn_compact hK).integrable_indicator
      hK.measurableSet, fun y M hM => ?_⟩
    by_cases hy : y ∈ Kc
    · rw [eqF, iteratedFDeriv_const_smul_apply ((contDiffAt_comp_inverse_mul ha (r y) (Su M (s0S hM))).of_le (RankinSelbergTheory.A1.le_inf i)), norm_smul,
        indicator_of_mem hy]
      exact mul_le_mul_of_nonneg_left ((norm_part ha (Su M (s0S hM)) i).trans (hC _ ⟨s0S hM, mem_image_of_mem r hy⟩))
        (norm_nonneg _)
    · have e : F y =ᶠ[𝓝 M] fun _ => 0 := mem_of_superset (so.mem_nhds hM) fun M' hM' => by
        simp [F, hz y hy M' hM']
      rw [(e.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, indicator_of_notMem hy]; simp
  have H := RankinSelbergTheory.A1.smooth_int so dF m b
  have e3 : ∀ i y, iteratedFDeriv ℝ i (F y) 1 = f y • iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * r y)) 1 :=
    fun i y => by rw [eqF, iteratedFDeriv_const_smul_apply ((contDiffAt_comp_inverse_mul ha (r y) isUnit_one).of_le (RankinSelbergTheory.A1.le_inf i))]
  refine ⟨RankinSelbergTheory.A1.at_of so H.1 s1, fun i => ⟨(H.2 i 1 s1).1.congr (.of_forall fun y => e3 i y), ?_⟩⟩
  rw [(H.2 i 1 s1).2]
  exact integral_congr_ae (.of_forall fun y => e3 i y)
theorem multilinear_norm_le_of_basis_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (i : ℕ) :
    ∃ (d : ℕ) (e : (Fin i → Fin d) → (Fin i → V)) (C : ℝ), 0 ≤ C ∧
      ∀ (T : ContinuousMultilinearMap ℝ (fun _ : Fin i => V) ℂ) (B : ℝ), 0 ≤ B → (∀ τ, ‖T (e τ)‖ ≤ B) → ‖T‖ ≤ C * B := by
  classical
  let b := Module.finBasis ℝ V
  let c : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun j => LinearMap.toContinuousLinearMap (b.coord j)
  let Cc : ℝ := ∑ j, ‖c j‖
  have Cc0 : 0 ≤ Cc := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨Module.finrank ℝ V, fun τ k => b (τ k), ((Module.finrank ℝ V) ^ i : ℕ) * Cc ^ i, by positivity,
    fun T B hB hT => ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hm : m = fun k => ∑ j, (c j (m k)) • b j := funext fun k => (b.sum_repr (m k)).symm
  have e1 : T m = ∑ r : Fin i → Fin (Module.finrank ℝ V), (∏ k, c (r k) (m k)) • T (fun k => b (r k)) := by
    conv_lhs => rw [hm]
    rw [T.map_sum]
    exact Finset.sum_congr rfl fun r _ => T.map_smul_univ (fun k => c (r k) (m k)) _
  rw [e1]
  refine (norm_sum_le _ _).trans ?_
  have e2 : ∀ r : Fin i → Fin (Module.finrank ℝ V), ‖(∏ k, c (r k) (m k)) • T (fun k => b (r k))‖ ≤
      Cc ^ i * (∏ k, ‖m k‖) * B := fun r => by
    rw [norm_smul, norm_prod]
    refine mul_le_mul ?_ (hT r) (norm_nonneg _) (by positivity)
    rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
    exact ((c (r k)).le_opNorm (m k)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j => ‖c j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg _))
  refine (Finset.sum_le_sum fun r _ => e2 r).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast; rw [Fintype.card_fin]; ring
end RankinSelbergTheory.S1
end
end
