import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.TestFunctionLattice
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.Normaliser
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.EisensteinCosets

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal Pointwise Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant)
open GeneralLinearForms.ArchimedeanModels (IsComplexLevelKernel cvC IsCuspidalWithRealCentralCharacter)
open GeneralLinearForms.Proofs₂.ConvolutionKernelExistence
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (infinite_component_eq_one_of_near_zero near_one)

theorem ext_zero {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {N : WithTop ℕ∞} {f : Aˣ → ℂ} {F : A → ℂ}
    (s : HasCompactSupport f) (c : ContDiff ℝ N F) (e : ∀ g, f g = F g.val) :
    ∃ F' : A → ℂ, ContDiff ℝ N F' ∧ HasCompactSupport F' ∧ ∀ g, f g = F' g.val := by
  have hK : IsCompact (Units.val '' tsupport f) := s.isCompact.image Units.continuous_val
  have z : ∀ x ∉ Units.val '' tsupport f, Set.indicator {x | IsUnit x} F x = 0 := fun x hx => Set.indicator_apply_eq_zero.2 fun ⟨u, hu⟩ => by
    rw [← hu, ← e]; exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨u, h, hu⟩
  refine ⟨Set.indicator {x | IsUnit x} F, contDiff_iff_contDiffAt.2 fun x => ?_, .intro hK z, fun g => (e g).trans (Set.indicator_of_mem (s := {x | IsUnit x}) g.isUnit F).symm⟩
  by_cases h : IsUnit x
  · exact c.contDiffAt.congr_of_eventuallyEq (mem_of_superset (Units.isOpen.mem_nhds h) fun y hy => Set.indicator_of_mem hy F)
  · exact contDiffAt_const.congr_of_eventuallyEq (mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds fun ⟨u, _, hu⟩ => h ⟨u, hu⟩) z)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem kerC (A : AdelicAnalysis.AdelicGLComponentProperties k m) (M : (Ad k)ˣ) {L N f} (hf : IsContDiffCompactSupport (k := k) (m := m) (N : ℕ) f) (hL : Function.support f ⊆ L) :
    IsComplexLevelKernel M (jE '' L * BoundedEntriesSet₂ 1) N fun y => if y ∈ FiniteLevelSubgroup A M then f (glInfiniteComponent y) else 0 := by
  have : FiniteDimensional ℝ (Matrix (Fin m) (Fin m) (EE k)) := inferInstance
  have : CompleteSpace (Matrix (Fin m) (Fin m) (EE k)) := FiniteDimensional.complete ℝ _
  have : ProperSpace (Matrix (Fin m) (Fin m) (EE k)) := FiniteDimensional.proper_real _
  obtain ⟨s, F, c, e⟩ := hf
  obtain ⟨F, c, s', e⟩ := ext_zero s c e
  obtain ⟨C, δ, d0, h⟩ := GeneralLinearForms.Proofs₂.KernelFiniteDifferences.dif_pure N c s'
  have cf : Continuous f := funext e ▸ c.continuous.comp Units.continuous_val
  refine ⟨?_, fun y hy => ?_, fun y x hx => ?_, fun y h => of_not_not fun h' => h (ite_eq_right h'), C, δ, d0, fun x y hx => ?_⟩
  · exact Continuous.if (fun a ha => absurd ((isClopen_HM A M).frontier_eq ▸ ha : a ∈ (∅ : Set _)) (Set.notMem_empty a)) (cf.comp A.cont.1) continuous_const
  · have w : y ∈ FiniteLevelSubgroup A M := of_not_not fun h' => hy (ite_eq_right h')
    rw [ite_eq_left w] at hy
    refine ⟨_, ⟨_, hL hy, rfl⟩, fp y, fun a b => ?_, mul_inv_cancel_left _ _⟩
    have o : ‖(1 : Matrix (Fin m) (Fin m) (EE k)) a b‖ ≤ 1 := by
      rw [one_apply]; split_ifs
      · exact max_le ((pi_norm_le_iff_of_nonneg one_pos.le).2 fun _ => norm_one.le) ((pi_norm_le_iff_of_nonneg one_pos.le).2 fun _ => norm_one.le)
      · simp
    have ko := fun v => (A.ko v _).1 ((show Near _ _ _ _ from w).2.2 v).1 a b
    exact ⟨⟨(congrArg (fun g => ‖g.val a b‖) (ginf_fp_eq_one A y)).trans_le o, fun v => (ko v).1⟩,
      (congrArg (fun g => ‖g.inv a b‖) (ginf_fp_eq_one A y)).trans_le o, fun v => (ko v).2⟩
  · simp only [mul_mem_cancel_right (near_mem A hx), map_mul, infinite_component_eq_one_of_near_zero hx, mul_one]
  · have hj : ∀ j : ℕ, ((jE x ^ j)⁻¹ : G k m) ∈ FiniteLevelSubgroup A M := fun j => inv_mem (pow_mem (jE_mem_HM A M x) j)
    simp only [fun j => mul_mem_cancel_left (y := y) (hj j), map_mul, map_inv, map_pow, (A.jE x).1, e, Units.val_mul]
    split_ifs
    · exact h x _ hx
    · simpa using (norm_nonneg _).trans (h x 1 hx)

theorem Fn.sum (A : AdelicAnalysis.AdelicGLComponentProperties k m) {c : G k m → ℂ} (hc : Fn c) {M} (hM : ∀ κ, Near Set.univ 0 M κ → ∀ y, c (y * κ) = c y) :
    ∃ (T : Finset (G k m ⧸ FiniteLevelSubgroup A M)) (r : G k m ⧸ FiniteLevelSubgroup A M → G k m), (∀ q, glInfiniteComponent (r q) = 1) ∧
      ∀ y, c y = ∑ q ∈ T, if (r q)⁻¹ * y ∈ FiniteLevelSubgroup A M then c (r q) else 0 := by
  obtain ⟨L, hL, h⟩ := hc.cpt
  have e : ∀ y, c (fp y) = c y := fun y => by rw [← hc.inf _ (glInfiniteComponent y) (ginf_fp_eq_one A y), fp, mul_inv_cancel_left]
  have iv : ∀ y, ∀ κ ∈ FiniteLevelSubgroup A M, c (y * κ) = c y := fun y κ hκ => by rw [← e, fp_mul A, hM _ hκ, e]
  have mk : ∀ y : G k m, (fp y : G k m ⧸ FiniteLevelSubgroup A M) = y := fun y => by
    refine QuotientGroup.eq.2 ((mem_HM_iff A).2 fun v => ?_)
    simp [localComponent_finitePart A]
  have := QuotientGroup.discreteTopology (isClopen_HM A M).isOpen
  have fi := (hL.image (QuotientGroup.continuous_mk (N := FiniteLevelSubgroup A M))).finite_of_discrete
  refine ⟨fi.toFinset, fun q => fp q.out, fun q => ginf_fp_eq_one A _, fun y => ?_⟩
  simp only [← QuotientGroup.eq, mk, QuotientGroup.out_eq', Finset.sum_ite_eq', e]
  split_ifs with hy
  · obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (FiniteLevelSubgroup A M) y
    rw [hκ, iv _ _ κ.2]
  · exact of_not_not fun h0 => hy (fi.mem_toFinset.2 ⟨_, h _ (ginf_fp_eq_one A y) (e y ▸ h0), mk y⟩)

variable (k) [AdeleTopologyProperties k]
theorem s_side : St_side k := by
  intro m hm j D u δ ϖ c L hj ex eD hδ hϖ hc ec hL
  have n0 : 0 < m := by omega
  have N := s_nu k (iwahori_eisenstein_cosets k) m n0 ∅
  have A := adelicAnalysis_aux_three_holds k m
  have := N.locallyCompactBorelGroups.1
  have := (everyPlace_unim_holds k m).1
  obtain ⟨M, -, hM⟩ := hc.lev
  obtain ⟨T, r, r1, hr⟩ := hc.sum A fun κ h y => (hM κ h y).2
  have hK : IsCompact (jE '' L * BoundedEntriesSet₂ 1 : Set (G k m)) := (hL.image A.cont.2.1).mul ((reduction_theory_aux_two k m).cpt 1)
  obtain ⟨N₀, god⟩ := s_ArchimedeanModels_godementBoundForAdelicKernels k m M 0 _ n0 hK
  refine ⟨N₀, fun f hf sf => ?_⟩
  have K := kerC A M hf sf
  obtain ⟨C, god⟩ := god _ K
  have e : tf f (conj c) = fun y => ∑ q ∈ T, conj (c (r q)) * (fun y => if y ∈ FiniteLevelSubgroup A M then f (glInfiniteComponent y) else 0) ((r q)⁻¹ * y) := funext fun y => by
    rw [tf, Pi.conj_apply, hr y, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [map_mul, map_inv, r1, inv_one, one_mul]
    split_ifs <;> simp [mul_comm]
  generalize (fun y => if y ∈ FiniteLevelSubgroup A M then f (glInfiniteComponent y) else 0) = α at K god e
  have cα := K.cont
  have sα : HasCompactSupport α := .intro hK fun y hy => of_not_not fun h => hy (K.sup y h)
  have sq : ∀ q, HasCompactSupport fun y => conj (c (r q)) * α ((r q)⁻¹ * y) := fun q => (sα.comp_homeomorph (.mulLeft (r q)⁻¹)).mul_left
  have ch : Continuous (tf f (conj c)) := by rw [e]; fun_prop
  have sh : HasCompactSupport (tf f (conj c)) := by
    rw [e]
    refine .intro (T.isCompact_biUnion fun q _ => (sq q).isCompact) fun y hy => Finset.sum_eq_zero fun q hq => ?_
    exact image_eq_zero_of_notMem_tsupport (f := fun y => conj (c (r q)) * α ((r q)⁻¹ * y)) fun h => hy (Set.mem_biUnion hq h)
  have rt : ∀ κ a, glInfiniteComponent κ = 1 → (∀ y, c (y * κ) = a * c y) → ∀ y, tf f (conj c) (y * κ) = conj a * tf f (conj c) y := fun κ a h1 h2 y => by
    simp only [tf, Pi.conj_apply, map_mul, h1, h2, mul_one, mul_left_comm]
  generalize tf f (conj c) = h at ch sh rt e ⊢
  obtain ⟨-, az, cz, mz⟩ := N.zz
  replace mz : ∀ t y, y * realScalarOfLogDet k m t = realScalarOfLogDet k m t * y := fun t y => (mz _ y).eq.symm
  have E : ∀ y, av h y = ∫ t in Set.Icc (0 : ℝ) 1, h (y * realScalarOfLogDet k m t) * 1 := fun y => by simp [av]
  obtain ⟨c', s', -, R⟩ := mean (m := Measure.haar) _ isCompact_Icc (by simp) cz continuous_const ch sh E
  have d := hj.disc N
  have := (reduction_theory_quotient_measure k m m).1
  have : Countable (GL (Fin m) k) := Function.Surjective.countable (f := (Subtype.val : {γ : GL (Fin m) k // IsUnipotentFromRow m γ} → _))
    fun γ => ⟨⟨γ, fun a _ h => absurd a.2 h.not_gt⟩, rfl⟩
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  have z0 : realScalarOfLogDet k m 0 = 1 := by simpa using az 0 0
  refine side_of_bound ⟨inferInstance, inferInstance⟩ ex d (isFiniteMeasure_restrict.1 (eD ▸ (slice_measure_integration k m n0).1)) c' s'
    (C := ∑ q ∈ T, ‖c (r q)‖ₑ * ‖C‖ₑ) (ENNReal.sum_ne_top.2 fun _ _ => by finiteness) fun x => ?_
  have ck := d.ker_cont c' s' x
  have zi := hj.zi n0 N ch sh s' E x
  obtain ⟨B, hB⟩ := d.ker_bound c' s' x
  have hb : ∀ y, ‖ker j (av h) x y‖ₑ ≤ B := fun y => enorm_tsum_le_tsum_enorm.trans (by simpa [enorm] using hB y)
  have tk : ∀ κ a, glInfiniteComponent κ = 1 → (∀ y, c (y * κ) = a * c y) → ∀ y, ker j (av h) x (y * κ) = a * ker j (av h) x y := fun κ a h1 h2 y => by
    rw [JacquetLanglandsSteinberg.ker, JacquetLanglandsSteinberg.ker, ← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    simp only [av, mz, ← mul_assoc, rt κ a h1 h2, integral_const_mul, map_mul, Complex.conj_conj]
  have cu := converseParameterLists_cu_holds k m u δ ϖ _ hδ hϖ ck (fun γ g _ => by simpa [hj γ, z0] using ker_right (j := j) (h := av h) (γ, 1) x g)
    fun a y g hy => tk _ _ (A.jF u y).1 (fun g => ec a y g hy) g
  have lv : Lev Set.univ M (ker j (av h) x) := fun y g hy => by simpa using tk y 1 (infinite_component_eq_one_of_near_zero hy) (fun z => by rw [(hM y hy z).2, one_mul]) g
  generalize ker j (av h) x = φ at *
  replace god : ∀ g, ‖cvC α φ g‖ ≤ C * ∫ y, ‖φ y‖ ∂mu0 k m := god (.ofNormedAddCommGroup φ ck B fun y => ENNReal.coe_le_coe.1 (hb y)) ⟨cu, lv, fun t g => (zi t g).trans (by simp; rfl)⟩
  have cg : Continuous fun y => φ (x * y) := ck.comp (continuous_const_mul x)
  rw [R _ cg fun t y => by rw [← mul_assoc, mz, one_mul]; exact zi _ _, ← eD, e]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun q _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (by exact (sq q).mul_right)]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [← integral_mul_left_eq_self _ (r q)]
  simp only [inv_mul_cancel_left, mul_assoc (conj _), integral_const_mul, ← mul_assoc x, enorm_mul, mul_assoc ‖c _‖ₑ]
  gcongr
  · simp [enorm]
  · refine le_trans (b := ‖C * ∫ y, ‖φ y‖ ∂mu0 k m‖ₑ) (ENNReal.coe_le_coe.2 ((god (x * r q)).trans (le_abs_self _))) ?_
    rw [enorm_mul]
    gcongr
    simpa using enorm_integral_le_lintegral_enorm (μ := mu0 k m) fun y => ‖φ y‖

end GeneralLinearForms.TwistedTrace
