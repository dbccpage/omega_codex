import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.FundamentalLemmaAlgebra
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.AdeleComponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.EisensteinCosets

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top GeneralLinearForms.TwistedTrace.TwistedTraceAlgebra
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)
variable {k : Type} [Field k] [NumberField k] {K : Type} [Field K] [NumberField K] [Algebra k K] {m : ℕ}

namespace TwistedTraceAlgebra
theorem isCompact_isOpen_OV (v : Pl k) : IsCompact (IntegersAbove K v : Set (CompletionsAbove K v)) ∧ IsOpen (IntegersAbove K v : Set (CompletionsAbove K v)) := by
  have e : (IntegersAbove K v : Set (CompletionsAbove K v)) = Set.univ.pi fun w => Metric.closedBall 0 1 := by ext x; simp [mem_integersAbove_iff]
  rw [e]
  exact ⟨isCompact_univ_pi fun w => have := (s_LocalSphericalIntegrals_localHaarMeasureProperties K w.1).1; isCompact_closedBall _ _,
    isOpen_set_pi Set.finite_univ fun w _ => IsUltrametricDist.isOpen_closedBall _ one_ne_zero⟩

theorem isCompact_isOpen_KV (v : Pl k) : IsCompact (IntegralGLAbove K v m : Set (GL (Fin m) (CompletionsAbove K v))) ∧ IsOpen (IntegralGLAbove K v m : Set (GL (Fin m) (CompletionsAbove K v))) := by
  constructor
  · have : CompactSpace (IntegersAbove K v) := isCompact_iff_compactSpace.1 (isCompact_isOpen_OV v).1
    have : CompactSpace (Matrix (Fin m) (Fin m) (IntegersAbove K v)) := inferInstanceAs (CompactSpace (Fin m → Fin m → IntegersAbove K v))
    convert isCompact_range (mp_cont (m := m) (f := (IntegersAbove K v).subtype) continuous_subtype_val)
    exact Set.ext fun x => mem_integralGLAbove_iff_exists_map
  · have : (IntegralGLAbove K v m : Set (GL (Fin m) (CompletionsAbove K v))) = ⋂ a, ⋂ b, {x | x.val a b ∈ IntegersAbove K v} ∩ {x | (x⁻¹).val a b ∈ IntegersAbove K v} := by
      ext x; simp only [SetLike.mem_coe, mem_integralGLAbove_iff_entries, Set.mem_iInter]; rfl
    rw [this]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      ((isCompact_isOpen_OV v).2.preimage (Units.continuous_val.matrix_elem a b)).inter ((isCompact_isOpen_OV v).2.preimage (Units.continuous_coe_inv.matrix_elem a b))
end TwistedTraceAlgebra

theorem s_good (X : CyclicTwistData k K) : St_good X := fun m => (X.cyc m).2.2.2.mono fun v hv => by
  refine ⟨⟨one_mem _, (isCompact_isOpen_KV v).1, fun x c hc c' hc' h => mul_mem ((Subgroup.mul_mem_cancel_right _ hc).1 h) hc', fun _ _ _ => rfl, continuousOn_const, one_ne_zero,
    mem_of_superset ((isCompact_isOpen_KV v).2.mem_nhds (one_mem _)) fun c hc => ⟨1, ⟨1, map_one _⟩, c, hc, one_mul c⟩⟩, fun γ hγ => ?_⟩
  refine good_abs _ (IntegersAbove K v).subtype _ (X.so v) (X.emb.2 v).injective Subtype.val_injective ((X.cyc m).2.2.1 v).2.1 hv (X.cmp.2.2.2 v) (X.fix.2.2 v) ?_ _ _
    (Subgroup.ext fun _ => mem_integralGLAbove_iff_exists_map) (fun _ => X.mp_lv_mem_KV_iff.symm) γ hγ
  have : CompactSpace (IntegersAbove K v) := isCompact_iff_compactSpace.1 (isCompact_isOpen_OV v).1
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
  have h1 : ‖ϖ.val‖ < 1 := by rw [IwahoriMatrixBounds.nrm_unif hϖ]; exact inv_lt_one_of_one_lt₀ IwahoriMatrixBounds.hq
  let I : ℕ → Ideal (IntegersAbove K v) := fun n =>
    { carrier := {x | lv X.toExt v (ϖ.val⁻¹ ^ n) * x.1 ∈ IntegersAbove K v}
      add_mem' := fun a b => (congrArg (· ∈ IntegersAbove K v) (mul_add ..)).mpr ((IntegersAbove K v).add_mem a b)
      zero_mem' := by simp
      smul_mem' := fun c x h => by simpa [mul_left_comm] using mul_mem c.2 h }
  refine norm_unit hv (continuous_induced_rng.2 ?_) I (fun n x h => ?_) (fun n => (isCompact_isOpen_OV v).2.preimage (f := fun x : IntegersAbove K v => _ * x.1) (by fun_prop)) (fun n x h => ?_) fun x h => ?_
  · exact ((X.cs.2 v).comp continuous_subtype_val).congr fun x => (X.cmp.2.2.2 v x).symm
  · have := mul_mem ((X.int v _).2 h1.le) h
    rwa [← mul_assoc, ← map_mul, pow_succ', mul_inv_cancel_left₀ ϖ.ne_zero] at this
  · have := X.sv_mem_OV h
    rwa [map_mul, (X.fix.2.2 v _).2 ⟨_, rfl⟩, ← X.cmp.2.2.2] at this
  · refine Subtype.ext (funext fun w => norm_le_zero_iff.1 ?_)
    have t := (((continuous_apply w).comp (X.emb.2 v).continuous).tendsto' 0 0 (by simp)).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1)
    refine ge_of_tendsto' (tendsto_zero_iff_norm_tendsto_zero.1 t) fun n => ?_
    have e : x.1 = lv X.toExt v (ϖ.val ^ n) * (lv X.toExt v (ϖ.val⁻¹ ^ n) * x.1) := by
      rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ ϖ.ne_zero]; simp
    rw [e, Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mem_integersAbove_iff.1 (h n) w)

end GeneralLinearForms.TwistedTrace
