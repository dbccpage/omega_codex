import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.TestFunctionLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.GodementBound

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)
open GeneralLinearForms.Proofs₂.ConvolutionKernelExistence
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem Fn.cont {c : G k m → ℂ} (h : Fn c) : Continuous c := by
  have A := adelicAnalysis_aux_three_holds k m
  obtain ⟨M, -, hM⟩ := h.lev
  refine continuous_iff_continuousAt.2 fun y => (continuousAt_const (y := c y)).congr ?_
  filter_upwards [((isClopen_HM A M).isOpen.preimage (continuous_const_mul y⁻¹)).mem_nhds (x := y) (by simp)] with x hx
  exact ((hM _ hx y).2).symm.trans (h.congr fun v => by simp [localComponent_finitePart A])

theorem Fn.sub {c : G k m → ℂ} (h : Fn c) {L} (hL : IsCompact L) : ∃ L', IsCompact L' ∧ ∀ y, c y ≠ 0 → glInfiniteComponent y ∈ L → y ∈ L' := by
  have A := adelicAnalysis_aux_three_holds k m
  obtain ⟨T, hT, e⟩ := h.cpt
  exact ⟨_, (hL.image A.cont.2.1).mul hT, fun y a b => ⟨_, ⟨_, b, rfl⟩, fp y, e _ (ginf_fp_eq_one A y) (by rwa [h.congr fun v => localComponent_finitePart A ..]), mul_inv_cancel_left ..⟩⟩

theorem tsum_average_eq_kernel {j} (hj : IsLatticeEmbedding j) (hn : 0 < m) {h : G k m → ℂ} (c : Continuous h) (s : HasCompactSupport h) (x y) : ∑' γ, av h (x⁻¹ * j γ * y) = K0 h x y := by
  obtain ⟨cl, al, rl⟩ := (reduction_theory_aux_two k m).lnd
  have N := nu0 (k := k) hn
  obtain ⟨lz, az, cz, -⟩ := N.zz
  have := N.locallyCompactBorelGroups.1
  have := (everyPlace_unim_holds k m).1
  obtain ⟨-, s', -⟩ := mean (m := Measure.haar) (w := fun _ => 1) (H := av h) volume (isCompact_Icc (a := 0) (b := 1)) (by simp) cz continuous_const c s (by simp [av])
  obtain ⟨T, hT⟩ := fin_terms (hj.disc N) (isCompact_singleton (x := x)) (isCompact_singleton (x := y)) s'
  rw [(summable_of_ne_finset_zero (s := T) fun γ hγ => image_eq_zero_of_notMem_tsupport (hT x rfl y rfl γ hγ)).tsum_prod]
  refine tsum_congr fun γ => ?_
  generalize hw : x⁻¹ * rat γ * y = w
  have i : Integrable fun t => h (w * realScalarOfLogDet k m t) := Continuous.integrable_of_hasCompactSupport (c.comp (continuous_const.mul cz))
    (.intro (s.isCompact.image (f := fun y => lnd y - lnd w) (cl.sub continuous_const)) fun t ht => image_eq_zero_of_notMem_tsupport fun h =>
      ht ⟨_, h, by simp [al, lz]⟩)
  rw [← (i.hasSum_intervalIntegral 0).tsum_eq]
  refine tsum_congr fun a : ℤ => ?_
  have := intervalIntegral.integral_comp_add_left (a := 0) (b := 1) (fun t => h (w * realScalarOfLogDet k m t)) (0 + a)
  rw [add_zero] at this
  rw [← this, av, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (.of_forall fun t => congrArg h ?_)
  rw [zero_add, az, ← hw]
  refine (congrArg (x⁻¹ * · * _ * _) (hj γ a)).trans ?_
  simp only [mul_assoc]; rw [← mul_assoc y, mul_realCentral_comm (a : ℝ), mul_assoc]; rfl

theorem kf_one {j} (hj : IsLatticeEmbedding j) (hn : 0 < m) {h l : G k m → ℂ} (c : Continuous h) (s : HasCompactSupport h) (c' : Continuous l) (s' : HasCompactSupport l) {F}
    (e : ∀ t, F t = ∫ g, h g * conj (l (g * t)) ∂Measure.haar) : Continuous F ∧ HasCompactSupport F ∧
      ∀ x x', HasSum (fun γ => av F (x⁻¹ * j γ * x')) (kf j Measure.haar (av h) (av l) x x') := by
  have N := nu0 (k := k) hn
  have cz := N.zz.2.2.1
  have := N.locallyCompactBorelGroups.1
  have := (everyPlace_unim_holds k m).1
  have d := hj.disc N
  have r : ∀ w : G k m → ℂ, ∫ g, h g * w g ∂Measure.haar = ∫ g in tsupport h, h g * w g ∂Measure.haar := fun w =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => by simp [image_eq_zero_of_notMem_tsupport hg]).symm
  obtain ⟨c₁, s₁, -⟩ := mean (m := Measure.haar) (w := fun _ => 1) (H := av l) volume (isCompact_Icc (a := 0) (b := 1)) (by simp) cz continuous_const c' s' (by simp [av])
  obtain ⟨-, -, -, R⟩ := mean (m := Measure.haar) (w := fun _ => 1) (H := av h) volume (isCompact_Icc (a := 0) (b := 1)) (by simp) cz continuous_const c s (by simp [av])
  have : FirstCountableTopology (G k m) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  simp only [r] at e
  refine ⟨funext e ▸ continuous_parametric_integral_of_continuous (by fun_prop) s, .intro (s.isCompact.inv.mul s') fun t ht => ?_, fun x x' => ?_⟩
  · exact (e t).trans (setIntegral_eq_zero_of_forall_eq_zero fun g hg => by
      rw [image_eq_zero_of_notMem_tsupport (f := l) fun h => ht ⟨_, Set.inv_mem_inv.2 hg, _, h, by simp⟩]; simp)
  have loc : ∀ L, IsCompact L → ∃ S : Finset _, ∀ g ∈ L, ∀ γ ∉ S, conj (av l ((x * g⁻¹)⁻¹ * j γ * x')) = 0 := fun L hL =>
    (fin_terms d (hL.image (f := fun g => x * g⁻¹) (by fun_prop)) (isCompact_singleton (x := x')) s₁).imp fun S hS g hg γ hγ => by
      rw [image_eq_zero_of_notMem_tsupport (hS _ ⟨g, hg, rfl⟩ _ rfl γ hγ), map_zero]
  have cΨ : Continuous fun g => JacquetLanglandsSteinberg.ker j (av l) (x * g⁻¹) x' := continuous_iff_continuousAt.2 fun p => by
    obtain ⟨L, hL, hp⟩ := exists_compact_mem_nhds p
    obtain ⟨S, hS⟩ := loc L hL
    refine (show Continuous fun g => ∑ γ ∈ S, conj (av l ((x * g⁻¹)⁻¹ * j γ * x')) by fun_prop).continuousAt.congr ?_
    filter_upwards [hp] with y hy using (tsum_eq_sum (hS y hy)).symm
  obtain ⟨S, hS⟩ := loc _ s
  have t : ∀ γ, av F (x⁻¹ * j γ * x') = ∫ g in tsupport h, h g * conj (av l ((x * g⁻¹)⁻¹ * j γ * x')) ∂Measure.haar := fun γ => by
    simp only [av, e, ← integral_conj, ← integral_const_mul, _root_.mul_inv_rev, inv_inv, mul_assoc]
    refine integral_integral_swap ?_
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod s) (Continuous.continuousOn (by unfold Function.uncurry; fun_prop))
  rw [kf, R _ cΨ fun t y => ?_, r, setIntegral_congr_fun s.measurableSet fun g hg => congrArg (h g * ·) (show JacquetLanglandsSteinberg.ker j (av l) (x * g⁻¹) x' = _ from tsum_eq_sum (hS g hg))]
  · simp only [Finset.mul_sum, t]
    rw [integral_finsetSum _ fun γ _ => ContinuousOn.integrableOn_compact s (Continuous.continuousOn (by fun_prop))]
    exact hasSum_sum_of_ne_finset_zero fun γ hγ => setIntegral_eq_zero_of_forall_eq_zero fun g hg => by rw [hS g hg γ hγ, mul_zero]
  · rw [one_mul, ← hj.zi hn N c' s' s₁ (by simp [av]) (x * y⁻¹) (t / m), JacquetLanglandsSteinberg.ker, JacquetLanglandsSteinberg.ker, ← realScalarOfLogDet]
    simp only [_root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_realCentral_comm]

variable (k) in
theorem twistedTestFunctionProperties_holds : TwistedTestFunctionProperties k where
  cont m N f c hf hc := by
    obtain ⟨L, hL, e⟩ := hc.sub hf.1
    exact ⟨(hf.cont.comp (adelicAnalysis_aux_three_holds k m).cont.1).mul hc.cont, .intro hL fun y hy => of_not_not fun h =>
      hy (e y (right_ne_zero_of_mul h) (subset_tsupport _ (left_ne_zero_of_mul h)))⟩
  haar m _ _ W c C := by
    have A := adelicAnalysis_aux_three_holds k m
    have := (everyPlace_unim_holds k m).1
    have : LocallyCompactBorelGroup (G k m) := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
    have : LocallyCompactSpace (Matrix (Fin m) (Fin m) (EE k)) := inferInstanceAs (LocallyCompactSpace (_ → _ → _))
    have : SecondCountableTopology (Matrix (Fin m) (Fin m) (EE k)) := inferInstanceAs (SecondCountableTopology (_ → _ → _))
    have : LocallyCompactBorelGroup (GL (Fin m) (EE k)) := ⟨inferInstance, inferInstance, sc_units _, inferInstance, inferInstance⟩
    have ne : ∀ y ∈ W, c y ≠ 0 := fun y hy => norm_ne_zero_iff.1 ((C.mul y hy).1.trans_ne one_ne_zero)
    have o : IsOpen (W : Set (G k m)) := by
      rw [show (W : Set (G k m)) = Function.support c from Set.ext fun y => ⟨ne y, C.mem y⟩]; exact C.fn.cont.isOpen_support
    have jW : ∀ x, jE x ∈ W := fun x => C.mem _ (by rw [C.fn.congr (y := 1) fun v => by simp [(A.jE _).2]]; exact ne 1 W.one_mem)
    refine ⟨_, (haar_map ⟨A.cont.1, o, fun y => ⟨_, jW y, (A.jE y).1⟩, fun L hL => ?_⟩ Measure.haar).1, fun f w cf cw e => ?_⟩
    · obtain ⟨L', hL', e⟩ := C.fn.sub hL
      exact hL'.of_isClosed_subset ((W.isClosed_of_isOpen o).inter (hL.isClosed.preimage A.cont.1)) fun y hy => e y (ne y hy.1) hy.2
    rw [integral_map (f := fun x => f x * w (jE x)) A.cont.1.aemeasurable (cf.mul (cw.comp A.cont.2.1)).aestronglyMeasurable, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) fun y hy => by
      simp [tf, of_not_not (mt (C.mem y) hy)]]
    refine setIntegral_congr_fun o.measurableSet fun y hy => ?_
    have := e (fp y) (mul_mem (inv_mem (jW _)) hy) (ginf_fp_eq_one A y) (glInfiniteComponent y)
    rw [C.fn.congr fun v => localComponent_finitePart A .., fp, mul_inv_cancel_left] at this
    simp only [tf, Pi.conj_apply, this, mul_assoc, ← mul_assoc (conj _), Complex.conj_mul', (C.mul y hy).1]; simp
  kf m hm j n h l F hj H e x x' := by
    have K := fun i => kf_one hj hm (H i).1 (H i).2.1 (H i).2.2.1 (H i).2.2.2 fun _ => rfl
    obtain rfl := funext e
    rw [← tsum_average_eq_kernel hj hm (continuous_finsetSum _ fun i _ => (K i).1) (.intro (isCompact_iUnion fun i => (K i).2.1) fun y hy => Finset.sum_eq_zero fun i _ =>
      image_eq_zero_of_notMem_tsupport (f := fun t => ∫ g, h i g * conj (l i (g * t)) ∂Measure.haar) fun h => hy (Set.mem_iUnion.2 ⟨i, h⟩)),
      ← (hasSum_sum fun i _ => (K i).2.2 x x').tsum_eq]
    refine tsum_congr fun γ => (integral_finsetSum _ fun i _ => ?_).symm
    exact ((K i).1.comp (continuous_const.mul (nu0 hm).zz.2.2.1)).continuousOn.integrableOn_compact isCompact_Icc

end GeneralLinearForms.TwistedTrace
