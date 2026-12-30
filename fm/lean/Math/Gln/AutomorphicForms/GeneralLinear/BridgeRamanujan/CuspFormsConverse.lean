import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.UnipotentMatrices
import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.MeanZeroFunctions

open NumberField Filter Topology RamanujanSelberg RamanujanBound.Statement Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.CuspFormComparisonBackward
open CuspFormComparisonForward

theorem go (adl : AdelicAnalysis.AdelesLocallyCompact) (bx : AdelicAnalysis.St_box) (sa : AdelicAnalysis.St_sa) : CuspidalityAveragesOfIntegral := by
  intro E _ _ n φ h
  have iv (g : G E n) : Inv g.val := (inv_iff _).2 g.isUnit
  have un (g : Mat n (Ad E)) (hg : Inv g) : ∃ u : G E n, u.val = g := (inv_iff g).1 hg
  refine ⟨?_, ?_, ?_, fun γ g hγ hg => ?_, fun k h0 hk g hg U hU => ?_⟩
  · obtain ⟨g, hg⟩ := Function.ne_iff.1 h.ne_zero
    exact ⟨g.val, iv g, hg⟩
  · let f : {p : Mat n (Ad E) × Mat n (Ad E) | mul p.1 p.2 = diagonalMatrix fun _ => 1} → G E n := fun p =>
      ⟨p.1.1, p.1.2, (mul_eq _ _).symm.trans p.2, mul_eq_one_comm.1 ((mul_eq _ _).symm.trans p.2)⟩
    have : Continuous f := Units.continuous_iff.2 ⟨continuous_fst.comp continuous_subtype_val, continuous_snd.comp continuous_subtype_val⟩
    exact continuousOn_iff_continuous_restrict.2 (h.continuous.comp this)
  · obtain ⟨C, hC⟩ := h.bounded
    refine ⟨_, isCompact_closedBall (0 : ℂ) C, fun g hg => ?_⟩
    obtain ⟨u, rfl⟩ := un g hg
    exact mem_closedBall_zero_iff.2 (hC u)
  · obtain ⟨u, rfl⟩ := un g hg
    obtain ⟨c, rfl⟩ : ∃ u : GL (Fin n) E, u.val = γ := (inv_iff γ).1 hγ
    exact (congrArg φ (mul_eq _ _)).trans (h.left c u)
  · obtain ⟨g, rfl⟩ := un g hg
    have := (adl E).sc
    have := cpt bx sa E
    borelize (AdeleClass E)
    let μ : Measure (Fin n → Fin n → AdeleClass E) := Measure.addHaarMeasure ⊤
    have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
    obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 hU
    have hl : Left fun g : G E n => φ g.val := h.left
    obtain ⟨r, c, x, h1, h2⟩ := small μ (continuous_ct hl h.continuous k g) (h.cuspidal μ k h0 hk g) hε
    refine ⟨r, c, fun i => (unipotent k fun a b => (x i a b).out).val, (sum_ofFn c).trans h1, fun i => uni_uni _ _, fun y hy => hs ?_⟩
    rw [sum_ofFn, mem_ball_zero_iff]
    refine lt_of_eq_of_lt (congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)) (h2 (cl y))
    exact (((congrArg (fun z => ct (fun g : G E n => φ g.val) k g (z + cl y)) (cl_out (x i)).symm).trans (ct_cl_add_cl hl k g _ _)).trans
      (congrArg φ ((mul_mul_val _ _ _).symm.trans (congrArg (fun z => mul (mul _ z) _) (uni_eq hy))))).symm

theorem main : AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_box → AdelicAnalysis.St_sa → RamanujanBridge.CuspidalityAveragesOfIntegral := go

end GeneralLinearForms.RamanujanBridge.CuspFormComparisonBackward
