import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.UnipotentMatrices

open NumberField Filter Topology RamanujanSelberg RamanujanBound.Statement Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.CuspFormComparisonForward

theorem go (adl : AdelicAnalysis.AdelesLocallyCompact) (bx : AdelicAnalysis.St_box) (sa : AdelicAnalysis.St_sa) : CuspidalityIntegralOfAverages := by
  intro E _ _ n φ h
  have iv (g : G E n) : Inv g.val := (inv_iff _).2 g.isUnit
  have hl : Left fun g : G E n => φ g.val := fun γ g =>
    (congrArg φ (mul_eq (GeneralLinearGroup.map (algebraMap E (Ad E)) γ).val g.val).symm).trans (h.left γ.val g.val ((inv_iff γ.val).2 γ.isUnit) (iv g))
  have hc : Continuous fun g : G E n => φ g.val :=
    h.cont.comp_continuous (f := fun g : G E n => ((g.val, g⁻¹.val) : Mat n (Ad E) × Mat n (Ad E))) 
      ((Units.continuous_val (M := Matrix (Fin n) (Fin n) (Ad E))).prodMk (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) (Ad E))))
      fun g => (mul_eq _ _).trans g.mul_inv
  refine ⟨fun e => ?_, hc, ?_, hl, ?_⟩
  · obtain ⟨g, h1, h2⟩ := h.ne
    exact h2 (congrFun e ((inv_iff g).1 h1).unit)
  · obtain ⟨B, h1, h2⟩ := h.bdd
    obtain ⟨C, hC⟩ := h1.isBounded.exists_norm_le
    exact ⟨C, fun g => hC _ (h2 _ (iv g))⟩
  · intro _ _ μ _ k h0 hk g
    have := (adl E).sc
    have := cpt bx sa E
    refine int_zero μ (continuous_ct hl hc k g) fun ε hε => ?_
    obtain ⟨r, c, u, h1, h2, h3⟩ := h.cusp k h0 hk g.val (iv g) _ (Metric.closedBall_mem_nhds 0 hε)
    refine ⟨r, c, fun i => cl (u i), (sum_ofFn c).symm.trans h1, fun y => ?_⟩
    have := h3 _ (uni_uni k fun a b => (y a b).out)
    rw [sum_ofFn, mem_closedBall_zero_iff] at this
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)) this
    exact ((congrArg (fun z => ct (fun g : G E n => φ g.val) k g (cl (u i) + z)) (cl_out y).symm).trans (ct_cl_add_cl hl k g _ _)).trans
      (congrArg φ ((mul_mul_val _ _ _).symm.trans (congrArg (fun z => mul (mul z _) _) (uni_eq (h2 i)))))

theorem main : AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_box → AdelicAnalysis.St_sa → RamanujanBridge.CuspidalityIntegralOfAverages := go

end GeneralLinearForms.RamanujanBridge.CuspFormComparisonForward
