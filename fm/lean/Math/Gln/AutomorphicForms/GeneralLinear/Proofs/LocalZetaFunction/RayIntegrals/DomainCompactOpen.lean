import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.RayIntegrals.DomainDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.LocalField.BallVolume

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RayIntegralEvaluation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem Om_eq_iInter_preimage_closedBall (t : v.adicCompletion k) : RayDomain v n t = ⋂ a : Fin n, ⋂ b : Fin n, (fun x : Mx n (v.adicCompletion k) => x a b) ⁻¹'
    Metric.closedBall (if a.val = 0 then 0 else if a = b then 1 else 0) (if a.val = 0 then 1 else ‖t‖) := by
  ext x
  have : x ∈ RayDomain v n t ↔ ∀ a b : Fin n, if a.val = 0 then ‖x a b‖ ≤ 1 else ‖x a b - (if a = b then 1 else 0)‖ ≤ ‖t‖ := Iff.rfl
  rw [this]
  simp only [Set.mem_iInter, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  by_cases h : a.val = 0
  · simp [h]
  · simp [h]

theorem isOpen_rayDomain {t : v.adicCompletion k} (ht : t ≠ 0) : IsOpen (RayDomain v n t) := by
  rw [Om_eq_iInter_preimage_closedBall]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => IsOpen.preimage (by fun_prop) ?_
  refine IsUltrametricDist.isOpen_closedBall _ ?_
  split_ifs
  · exact one_ne_zero
  · exact norm_ne_zero_iff.2 ht

theorem isClosed_rayDomain (t : v.adicCompletion k) : IsClosed (RayDomain v n t) := by
  rw [Om_eq_iInter_preimage_closedBall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => IsClosed.preimage (by fun_prop) Metric.isClosed_closedBall

theorem isCompact_rayDomain (Bs : AdeleComponentProperties k) (lcF : GodementJacquet.AdicCompletionProperMeasure) {t : v.adicCompletion k} (ht : ‖t‖ < 1) : IsCompact (RayDomain v n t) := by
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_rayDomain t) ((Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun x hx => ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  exact int_of Bs ht hx a

theorem one_mem (t : v.adicCompletion k) : (fun a b => if a = b then 1 else 0 : Mx n (v.adicCompletion k)) ∈ RayDomain v n t := by
  intro a b
  by_cases h : a.val = 0
  · rw [if_pos h]
    by_cases h' : a = b
    · show ‖(if a = b then (1 : v.adicCompletion k) else 0)‖ ≤ 1
      rw [if_pos h', norm_one]
    · show ‖(if a = b then (1 : v.adicCompletion k) else 0)‖ ≤ 1
      rw [if_neg h', norm_zero]; exact zero_le_one
  · rw [if_neg h, sub_self, norm_zero]; exact norm_nonneg _

def RayDomainIndicator (v : Pl k) (n : ℕ) (t : v.adicCompletion k) : Mx n (v.adicCompletion k) → ℂ := (RayDomain v n t).indicator fun _ => 1

theorem rayDomainIndicator_mem_testFunctions (Bs : AdeleComponentProperties k) (lcF : GodementJacquet.AdicCompletionProperMeasure) {t : v.adicCompletion k} (h0 : t ≠ 0) (ht : ‖t‖ < 1) :
    RayDomainIndicator v n t ∈ TsF (v.adicCompletion k) n :=
  ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => by
      by_cases hx : x ∈ RayDomain v n t
      · exact ⟨_, isOpen_rayDomain h0, hx, fun y hy => by rw [RayDomainIndicator, Set.indicator_of_mem hy, Set.indicator_of_mem hx]⟩
      · exact ⟨_, (isClosed_rayDomain t).isOpen_compl, hx, fun y hy => by rw [RayDomainIndicator, Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]⟩,
    HasCompactSupport.intro (isCompact_rayDomain Bs lcF ht) fun x hx => Set.indicator_of_notMem hx _⟩

theorem measure_Om_ne_zero_and_ne_top (Bs : AdeleComponentProperties k) (lcF : GodementJacquet.AdicCompletionProperMeasure) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {t : v.adicCompletion k}
    (h0 : t ≠ 0) (ht : ‖t‖ < 1) : muM μ n n (RayDomain v n t) ≠ 0 ∧ muM μ n n (RayDomain v n t) ≠ ⊤ := by
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  unfold muM
  have a1 : SigmaFinite μ := inferInstance
  have a2 : μ.IsOpenPosMeasure := inferInstance
  have a3 : (Measure.pi fun _ : Fin n => μ).IsOpenPosMeasure := inferInstance
  have a4 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have a5 : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ).IsOpenPosMeasure := inferInstance
  exact ⟨((isOpen_rayDomain h0).measure_pos (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ) ⟨_, one_mem t⟩).ne', (isCompact_rayDomain Bs lcF ht).measure_lt_top.ne⟩

theorem det_int (Bs : AdeleComponentProperties k) (X : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (h : ∀ a b, ‖X a b‖ ≤ 1) : ‖X.det‖ ≤ 1 := by
  let Y : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) := fun a b => ⟨X a b, ((Bs.nrm v _).1).1 (h a b)⟩
  have e : X = Y.map (v.adicCompletionIntegers k).subtype := rfl
  have e2 : (Y.map (v.adicCompletionIntegers k).subtype).det = (v.adicCompletionIntegers k).subtype Y.det :=
    (RingHom.map_det (v.adicCompletionIntegers k).subtype Y).symm
  rw [e, e2]
  exact ((Bs.nrm v _).1).2 (Y.det).2

theorem ball_c (lcF : GodementJacquet.AdicCompletionProperMeasure) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {c : v.adicCompletion k} (hc : c ≠ 0)
    (δ : v.adicCompletion k) : μ {s | ‖s + δ‖ ≤ ‖c‖} = ENNReal.ofReal ‖c‖ * μ {s : v.adicCompletion k | ‖s‖ ≤ 1} := by
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have hB : MeasurableSet {s : v.adicCompletion k | ‖s‖ ≤ 1} := (isClosed_le continuous_norm continuous_const).measurableSet
  have h1 := ((lcF k v).2.2 μ inferInstance).2.1 c⁻¹ (inv_ne_zero hc)
  have h2 := congrArg (fun m : Measure (v.adicCompletion k) => m {s : v.adicCompletion k | ‖s‖ ≤ 1}) h1
  simp only [Measure.smul_apply, smul_eq_mul, norm_inv, inv_inv] at h2
  rw [← h2, Measure.map_apply (measurable_const_mul _) hB]
  have e : {s : v.adicCompletion k | ‖s + δ‖ ≤ ‖c‖} = (fun s => s + δ) ⁻¹' ((fun s => c⁻¹ * s) ⁻¹' {s | ‖s‖ ≤ 1}) := by
    ext s
    show ‖s + δ‖ ≤ ‖c‖ ↔ ‖c⁻¹ * (s + δ)‖ ≤ 1
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hc), mul_one]
  rw [e, measure_preimage_add_right]

end GeneralLinearForms.Proofs₂.RayIntegralEvaluation
