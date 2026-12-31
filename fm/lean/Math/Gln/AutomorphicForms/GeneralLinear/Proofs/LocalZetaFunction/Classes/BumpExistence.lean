import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Archimedean.BumpIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.RightHalfPlane.ArchimedeanInvariance
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Metric
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaBumpTestFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals
open GeneralLinearForms.Proofs₂.ArchimedeanBumpIntegral GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem apply_eq_archimedean_part_of_level (cmp : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} {f : G k n → ℂ} (hlev : Lev Set.univ M f) {y : G k n} (hy : y ∈ CongruenceUnits₂ M) : f y = f (jE (glInfiniteComponent y)) := by
  conv_lhs => rw [← fp_mul y]
  refine hlev _ _ ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
  · rw [ginf_fp_eq_one₂ cmp, Units.val_one, sub_self, norm_zero]
  · rw [gv_fp_eq_gv cmp]; exact hy v

theorem core [AdeleTopologyProperties k] (cmp : AdelicGLComponentProperties k n) (om : ReductionTheory.OmApi k n) (hl : IdeleLogNormProperties k) (f : G k n → ℂ) (hf : Bc f) (h1 : f 1 ≠ 0) (M : (Ad k)ˣ) (hMi : IsIntegralAdele₂ M.val)
    (hlev : Lev Set.univ M f) (hmeas : MeasurableSet (CongruenceUnits₂ M : Set (G k n))) :
    ∃ ε b, Bump (k := k) (n := n) ε b ∧ Differentiable ℂ (fun w : ℂ => ∫ y in (CongruenceUnits₂ M : Set (G k n)), (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) : ℂ) * f y * exp (w * lnd y) ∂Measure.haar) ∧
      ∃ w : ℂ, ∫ y in (CongruenceUnits₂ M : Set (G k n)), (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) : ℂ) * f y * exp (w * lnd y) ∂Measure.haar ≠ 0 := by
  have hl1 : lnd (1 : G k n) = 0 := by have := om.lnd.2.1 1 1; rw [one_mul] at this; linarith
  have hU : {g : G k n | ‖f g / f 1 - 1‖ < 1 / 8} ∩ {g | |lnd g| < 1 / 8} ∩ BoundedEntriesSet₂ 2 ∈ 𝓝 1 := by
    refine inter_mem (inter_mem ?_ ?_) om.nhd
    · have hc : Continuous fun g : G k n => ‖f g / f 1 - 1‖ := ((hf.1.div_const _).sub continuous_const).norm
      exact hc.continuousAt.eventually_lt_const (by simp [div_self h1])
    · have hc : Continuous fun g : G k n => |lnd g| := om.lnd.1.abs
      exact hc.continuousAt.eventually_lt_const (by simp [hl1])
  obtain ⟨ε0, M', hε0, hM', hN⟩ := cmp.nhd' _ hU
  set ε : ℝ := ε0 / (n + 1) with hε
  have hεp : 0 < ε := by positivity
  have hnε : n * ε ≤ ε0 := by
    rw [hε, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  let φ : ContDiffBump (MatrixZetaIntegrals.vec (1 : Matrix (Fin n) (Fin n) (EE k))) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hB : Bump ε (φ : (Fin (n * n) → EE k) → ℝ) := by
    refine ⟨φ.contDiff, φ.one_of_mem_closedBall (mem_closedBall_self (by positivity)), fun x => ⟨φ.nonneg, fun hx => ?_⟩⟩
    have h2 : x ∈ Function.support φ := hx
    rw [φ.support_eq, mem_ball, dist_eq_norm] at h2
    exact h2.le
  refine ⟨ε, φ, hB, ?_⟩
  have hjc : Continuous fun y : G k n => jE (glInfiniteComponent y) := cmp.cont.2.1.comp cmp.cont.1
  have hFc : Continuous fun y : G k n => φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) := by
    refine φ.continuous.comp (continuous_pi fun i => ?_)
    exact (Units.continuous_val.comp cmp.cont.1).matrix_elem _ _
  have hin : ∀ y : G k n, φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) ≠ 0 → jE (glInfiniteComponent y) ∈
      {g : G k n | ‖f g / f 1 - 1‖ < 1 / 8} ∩ {g | |lnd g| < 1 / 8} ∩ BoundedEntriesSet₂ 2 := by
    intro y hy
    refine hN _ ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
    · rw [(cmp.jE _).1]
      exact (near_of _ ε hεp.le ((hB.2.2 _).2 hy)).trans hnε
    · rw [(cmp.jE _).2 v]
      exact ⟨one_mem _, fun a b => by simp⟩
  obtain ⟨C, hC⟩ := hf.2
  have hOm : ∀ y ∈ (CongruenceUnits₂ M : Set (G k n)), φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) ≠ 0 → y ∈ (BoundedEntriesSet₂ 2 : Set (G k n)) := by
    intro y hy h0 a b
    have hg := (hin y h0).2 a b
    have e := (cmp.jE (glInfiniteComponent y)).1
    have e1 : pinf ((jE (glInfiniteComponent y) : G k n).val a b) = pinf (y.val a b) := congrArg (fun z : GL (Fin n) (EE k) => z.val a b) e
    have e2 : pinf ((jE (glInfiniteComponent y) : G k n).inv a b) = pinf (y.inv a b) := congrArg (fun z : GL (Fin n) (EE k) => z.inv a b) e
    have hk := fun v => (cmp.ko v (gv v y)).1 (hy v).1 a b
    exact ⟨⟨e1 ▸ hg.1.1, fun v => (hk v).1⟩, ⟨e2 ▸ hg.2.1, fun v => (hk v).2⟩⟩
  have hFi : Integrable (fun y : G k n => φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val)) (Measure.haar.restrict (CongruenceUnits₂ M)) := by
    have h2 : IntegrableOn (fun y : G k n => φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val)) (BoundedEntriesSet₂ 2) Measure.haar :=
      hFc.continuousOn.integrableOn_compact (om.cpt 2)
    refine IntegrableOn.of_forall_sdiff_eq_zero h2 hmeas fun y hy => ?_
    by_contra h0
    exact hy.2 (hOm y hy.1 h0)
  have hpos : 0 < ∫ y : G k n in CongruenceUnits₂ M, φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) ∂Measure.haar := by
    rw [integral_pos_iff_support_of_nonneg (fun y => φ.nonneg) hFi]
    have ho : IsOpen (Function.support fun y : G k n => φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val)) := hFc.isOpen_support
    rw [Measure.restrict_apply ho.measurableSet]
    refine Measure.measure_pos_of_mem_nhds _ (x := (1 : G k n)) (inter_mem (ho.mem_nhds ?_) (mem_of_superset (cmp.opn 1 M one_pos) fun y hy => hy.2.2))
    have : φ (MatrixZetaIntegrals.vec (glInfiniteComponent (1 : G k n)).val) = 1 := by rw [map_one, Units.val_one]; exact hB.2.1
    show φ (MatrixZetaIntegrals.vec (glInfiniteComponent (1 : G k n)).val) ≠ 0
    rw [this]; exact one_ne_zero
  obtain ⟨hd, hz⟩ := an (Measure.haar.restrict (CongruenceUnits₂ M : Set (G k n))) (fun y => φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val)) (fun y => f (jE (glInfiniteComponent y)))
    (fun y => lnd (jE (glInfiniteComponent y) : G k n)) C (1 / 8) hFi (hf.1.comp hjc).measurable (om.lnd.1.comp hjc).measurable
    (fun y hy => ⟨hC _, (hin y hy).1.2.le⟩)
  have eA : (fun w : ℂ => ∫ y in (CongruenceUnits₂ M : Set (G k n)), (φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) : ℂ) * f y * exp (w * lnd y) ∂Measure.haar) =
      fun s : ℂ => ∫ y in (CongruenceUnits₂ M : Set (G k n)), φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * f (jE (glInfiniteComponent y)) * exp (s * lnd (jE (glInfiniteComponent y) : G k n)) ∂Measure.haar := by
    funext w
    refine setIntegral_congr_fun hmeas fun y hy => ?_
    show (φ (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) : ℂ) * f y * exp (w * lnd y) = _
    rw [apply_eq_archimedean_part_of_level cmp hlev hy, lnd_eq_lnd_jE_ginf_of_mem_UN cmp om hl hMi hy]
  refine ⟨by rw [eA]; exact hd, 0, ?_⟩
  rw [congrFun eA 0]
  refine hz 0 (1 / 2) (f 1)⁻¹ (by norm_num) (fun y => φ.nonneg) (fun y hy s hs => ?_) hpos 0 (by simp)
  have h3 := hin y hy
  have e : (f 1)⁻¹ * f (jE (glInfiniteComponent y)) = f (jE (glInfiniteComponent y)) / f 1 := by rw [div_eq_mul_inv, mul_comm]
  rw [e]
  refine re_ge _ s _ 0 h3.1.1.le ?_ hs
  have h4 : |lnd (jE (glInfiniteComponent y) : G k n)| ≤ 1 / 8 := h3.1.2.le
  simpa using h4

end GeneralLinearForms.Proofs₂.LocalZetaBumpTestFunction
