import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Abelianisation.ModuleData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Basic

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Abelianisation
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem openSubgroupModule_existence_reduction : ExOf_Cut p := by
  intro hO hF hS hA hR X
  refine ⟨fun V hV => ?_, fun M => ?_⟩
  swap
  · obtain ⟨h1, -, h3, -⟩ := (hR X M.V M.V_open).2 M.h M.R M.f M.act M.ab M.b M.D M.U M.q M.pair M.full
      M.free M.foxDerivationMatrix M.cos
    obtain ⟨h4, h5, -⟩ := (hA X M.V M.V_open).2 M.h M.act M.ab M.pair M.full
    have h0 := M.rk
    exact ⟨h3, by rw [← h3]; omega, h4, h5⟩
  obtain ⟨h, act, N, ab, hL, hP, hfull, hK⟩ := (hA X V hV).1
  obtain ⟨R, b, hb⟩ := (hR X V hV).1
  have hW : IsOpen ((V.comap X.pr : Subgroup X.Ph) : Set X.Ph) := hV.preimage X.lift.2.2.1
  have hfin : Finite (X.Ph ⧸ V.comap X.pr) := Subgroup.quotient_finite_of_isOpen _ hW
  obtain ⟨f, q, hq⟩ := ab_reps (V.comap X.pr)
  have hPt := ab_pairt X.toSurfaceGroupLiftData hP
  have he := X.lift.2.2.2.2.2.2.2.1
  obtain ⟨D, U, hfox, hU⟩ := OpenGroupFoxCalculus.foxDerivationExists_holds (p := p) X.H0 X.Ph X.ρt X.lift.1 X.lift.2.2.2.2.2.2.1 _ _ hW R 0 b
    Fin.elim0 ⟨le_rfl, hb, fun k => k.elim0, fun y hy hn => absurd hy hn⟩ h act _ hPt hPt.2.1
  obtain ⟨h1, -, -, h4, -, h6, -, h8⟩ := (hR X V hV).2 h R f act ab b D U q hP hfull hb hfox hq
  obtain ⟨T, hT⟩ := hO h R act N U hL hU
  have hx : X.pr (SenOperatorDepthTwo.w21_x X.gen) = 1 := (X.lift.2.2.2.2.2.1 _).mpr
    (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl))
  have hx' : ∀ k, X.pr (q k * SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹) = 1 := fun k => by simp [hx]
  have hq' : ∀ (σ : X.H0) k, (σ : padicInertiaSubgroup p) ∈ act.G → X.ρt σ (q k) * (q k)⁻¹ ∈ V.comap X.pr := fun σ k hσ => by
    rw [Subgroup.mem_comap, map_mul, map_inv, he]
    exact hK σ hσ _
  have hc : ∀ σ ∈ act.G, ∀ j : Fin R, ∑ i : Fin R, U σ i j * (th p (ab (X.pr (b i))) - 1) =
      openActionSubst p act σ (th p (ab (X.pr (b j))) - 1) := by
    intro σ hσ j
    have e1 := h4 _ ((hPt.2.1 ⟨σ, hP.1 hσ⟩ hσ _).2 (b j).2)
    rw [hfox.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ _ (b j).2, hfox.2.1 j, OpenGroupFoxCalculus.omv_single_eq_column, he,
      OpenGroupFoxCalculus.binomialMonomial_action_eq_openActionSubst hP ⟨σ, hP.1 hσ⟩ hσ (b j).2] at e1
    refine e1.trans ?_
    rw [OpenGroupFoxCalculus.openActionSubst_eq_galoisSubstRingHom, map_sub, map_one]
  refine ⟨{ h := h, R := R, f := f, n := (2 * X.g - 2) * f, rk := h1, p3 := hL.1, act := act, lat := hL.2.1,
            cont := hL.2.2.1, N := N, ht := hL.2.2.2.1, sen := hL.2.2.2.2, U := U, mod := hU, T := T,
            T_hol := hT.2.2.1, T_bd := hT.2.2.2.1, T_eq := hT.2.2.2.2.1, δ := fun r => ab (X.pr (b r)),
            δ_span := fun a => ?_, d_act := fun σ hσ => ab_twistedDualAction (hc σ hσ),
            d_th := sum_senMatrix_mul_groupElem_sub_one hF hT (Sen.sen_trivial_module hL) hc,
            ρ := fun k => D (q k * SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹), d_ρ := fun k => ?_,
            ρ_act := fun σ hσ k => ⟨_, h8 ⟨σ, hP.1 hσ⟩ k hσ (hq' _ k hσ)⟩, ρ_th := fun k => ?_, ρ_uni := h6,
            V := V, V_open := hV, ab := ab, pair := hP, full := hfull, b := b, free := hb, D := D, foxDerivationMatrix := hfox,
            δ_eq := fun _ => rfl, q := q, cos := hq, ρ_eq := fun _ => rfl, pin := hT.2.2.2.2.2 }, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := hPt.2.2.2.1 a
    exact ⟨_, OpenGroupFoxCalculus.ab_expand hb hPt.2.2.1 ⟨v, hv⟩⟩
  · rw [h4 _ (by rw [Subgroup.mem_comap, hx']; exact V.one_mem), hx', OpenGroupFoxCalculus.abelianCoords_one hP.2.2.1, OpenGroupFoxCalculus.binomialMonomial_zero,
      sub_self]
  · obtain ⟨a, -, ha⟩ := hS h act N act.G _ hL (cocycle_abelianisation_action_mul_inv X.hyp.2.2.2.2.1 hP hK (X.pr (q k)))
    refine ⟨a, fun r => congrFun ((ha R U T hT).1 _ fun σ hσ => ?_) r⟩
    have e := h8 ⟨σ, hP.1 hσ⟩ k hσ (hq' _ k hσ)
    rw [map_mul X.pr, map_inv X.pr, he] at e
    rw [show SenOperatorOnFunctions.ac p X.ρ σ (X.pr (q k)) = X.ρ ⟨σ, hP.1 hσ⟩ (X.pr (q k)) from dif_pos (hP.1 hσ)]
    exact e

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Abelianisation
