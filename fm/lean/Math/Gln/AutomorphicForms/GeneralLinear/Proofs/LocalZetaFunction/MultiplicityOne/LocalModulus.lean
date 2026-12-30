import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.ClosedSubspaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ForcedZeros GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃

theorem exists_local_modulus_data (hb : AdelicAnalysis.St_bas) (hc : AdelicAnalysis.St_cmp) (hps : AdelicAnalysis.St_psi) (hm : ReductionTheory.St_mat) (h1 : MirabolicExpansion.St_co1) (h2 : MirabolicExpansion.St_co2) (clsp : ClassClosedUnderSpan) (levj : LevelIffLocalLevel) (hq : NumberFieldPlaces.St_q1)
    (hmod : LocalZetaFunction.St_mod) (hmodv : LocalZetaFunction.ModulusWithGivenComponent) {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (ψ ψ' : G k f.n → ℂ) (M₀ M : (Ad k)ˣ) (μ : G k f.n →₀ ℂ) (U : Set (G k f.n))
    (hψ : InCuspidalClass f ψ) (hψ' : InCuspidalClass f ψ') (Lψ : Lev {v} M₀ ψ) (Lψ' : Lev {v} M₀ ψ') (hT : IsCutOffOperatorAtPlace v f.n M₀ μ M U) (hy : ∃ y, gv v y = 1 ∧ co 1 0 ψ y ≠ 0) (hy' : ∃ y, gv v y = 1 ∧ co 1 0 ψ' y ≠ 0) :
    ∃ Mv : (Ad k)ˣ, IsModulus₂ {v} Mv ∧ InCuspidalClass f (act μ ψ) ∧ Lev {v} Mv (act μ ψ) ∧ Lev {v} Mv ψ' ∧ (∃ y, gv v y = 1 ∧ co 1 0 (act μ ψ) y ≠ 0) ∧
      (∀ x, LastRowCongruentOne (pv v Mv.val) x → IsCommonUnitaryEigenPoint (co 1 0 (act μ ψ)) (co 1 0 ψ') x ∨ ∀ z, gv v z = 1 → co 1 0 (act μ ψ) (z * finitePlaceEmbedding v x) = 0) ∧
      ∀ (J : Type) [Fintype J] (κ : J → GL (Fin f.n) (v.adicCompletion k)), IsPermutedCompactFamily v Mv κ →
        LocalMeanTorusSeriesCondition v 0 (fun x => if Qq (pv v Mv.val) (co 1 0 (act μ ψ)) (co 1 0 ψ') x then (1 : ℂ) else 0) (fun _ => 1) := by
  have iψ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co.cl_inv hψ
  have iψ' := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co.cl_inv hψ'
  obtain ⟨ψb, rfl⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co.exists_boundedContinuous_of_class hψ
  obtain ⟨ψb', rfl⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co.exists_boundedContinuous_of_class hψ'
  have A1 := h1 k f.n 1
  have eW : co 1 0 (act μ ⇑ψb) = act μ (co 1 0 ⇑ψb) := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co.co_act A1 0 μ ψb
  have tΛ := co_mul_left_eq_cb_mul_of_Uni hm h2 ψb iψ
  have tΛ' := co_mul_left_eq_cb_mul_of_Uni hm h2 ψb' iψ'
  have lΛ := level_fourierCoefficient A1 Lψ
  have lΛ' := level_fourierCoefficient A1 Lψ'
  have wa' := wa hb hc hm hT lΛ lΛ' (type_zero_of_unipotent_equivariant hm tΛ _) (type_zero_of_unipotent_equivariant hm tΛ' _) hy'
  obtain ⟨S', M', -, -, hle, hlt⟩ := hmod k {v} M M₀
  have hlt := hlt v (Finset.mem_singleton_self v)
  obtain ⟨Mv, hMd, hMv⟩ := hmodv k v (pv v M'.val) (M'.isUnit.map (pv v)).ne_zero hlt.le
  have nz : ∃ y, gv v y = 1 ∧ co 1 0 (act μ ⇑ψb) y ≠ 0 := by
    obtain ⟨y, y1, y2⟩ := hy
    exact ⟨y, y1, by rw [eW, wa' y y1]; exact y2⟩
  have lA : HasLevelAlong v (finitePlaceEmbedding v) (pv v Mv.val) (act μ (co 1 0 ⇑ψb)) :=
    localLevel_mono₃ (by rw [hMv]; exact (hle v).1) ((levj k v f.n M _).1 (hT.2.2.2.2 _ lΛ).1)
  have lB : HasLevelAlong v (finitePlaceEmbedding v) (pv v Mv.val) (co 1 0 ⇑ψb') := localLevel_mono₃ (by rw [hMv]; exact (hle v).2) ((levj k v f.n M₀ _).1 lΛ')
  refine ⟨Mv, hMd, ?_, ?_, ?_, nz, ?_, ?_⟩
  · refine clsp k f _ _ {v} hψ (act_mem_span_translates _ μ (fun y hy => (hT.2.1 y hy).1) _) fun h0 => ?_
    obtain ⟨y, -, y2⟩ := nz
    rw [h0, co_zero A1] at y2
    exact y2 rfl
  · exact (levj k v f.n Mv _).2 (localLevel_mono₃ (by rw [hMv]; exact (hle v).1) ((levj k v f.n M _).1 (hT.2.2.2.2 _ Lψ).1))
  · exact (levj k v f.n Mv _).2 (localLevel_mono₃ (by rw [hMv]; exact (hle v).2) ((levj k v f.n M₀ _).1 Lψ'))
  · rw [eW]
    exact eigenPoint_or_vanishes_of_lastRow_near_one hb hc hm hps hT lΛ lΛ' (type_zero_of_unipotent_equivariant hm tΛ _) (type_zero_of_unipotent_equivariant hm tΛ' _) hy' f.pos (by rw [hMv]; exact hlt) lA lB
  · intro J _ κ hR
    obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂.exUnif v
    have n1 : ‖ϖ.val‖ < 1 := by
      rw [(((hb k).nrm v ϖ.val).2.1 1).1 hϖ, _root_.zpow_neg, zpow_one]
      exact inv_lt_one_of_one_lt₀ (by linarith [(hq k).1 v])
    rw [eW]
    exact rl (hc k f.n) hm Mv _ ⟨lastRowCongruent_one _, Aa_at_one hm _ _⟩
      (fun y x hy => and_congr (Pc_mul_left_iff_of_Uni (hm _ f.n) f.pos _ hy x) (Aa_mul_left_iff_of_Uni hb hc hm hps (act_unipotent_equivariant tΛ μ) tΛ' x hy))
      (fun x m h => Qq_mul_right_iff_of_mem_Kl hb hc hm lA lB x h) (fun x h => h.2.choose_spec.2.2) κ hR ϖ hϖ n1

end GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
