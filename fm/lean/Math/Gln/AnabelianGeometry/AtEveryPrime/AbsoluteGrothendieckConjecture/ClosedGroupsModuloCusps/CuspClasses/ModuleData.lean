import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.ModuleData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspCocycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.IwasawaCuspVectorsKey
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.ModuleCocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Matrix
open AbsoluteGrothendieck.L0 (form chi toV shift dZ)
open AbsoluteGrothendieck.T0 (acZ LogarithmicVectorField)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (y_rad)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eucl_Dat_atEveryPrime (hS : UnconditionalSenOperator.SenMatrixOnSmallerGroupAtEveryPrime p) : Dat_Cut_atEveryPrime p := by
  intro X M act c up U hP hX hB g f α β y hM hC
  obtain ⟨hT, H0, H1, n1, c', hGal, hSen⟩ := hB
  obtain ⟨⟨hl0, HL, hHL, hl1⟩, hJ⟩ := hGal.2.2.2.2
  obtain ⟨t0, u0, hL⟩ := hSen.2.2.2.2.1
  obtain ⟨t, W, hWo, hle, htV, h1, h2, h3⟩ := exists_cusp_cocycles_atEveryPrime act.G_open hP.1 hP.2.1 hM hC
  obtain ⟨act', N, a1, a2, a3, a4, a5, hSn, a6, a7, a8, a9⟩ := hS (two_le_prime_cuspClasses_atEveryPrime X) M.d M.e M.R act c up U M.T
    ⟨hT, H0, H1, n1, c', ⟨hGal.1, hGal.2.1, hGal.2.2.1, hGal.2.2.2.1, trivial⟩, hSen⟩ (W ⊓ HL) (hWo.inter hHL)
  have em : ∀ σ ∈ act'.G, openActionMatrixEntry p act' σ = openActionMatrixEntry p act σ := fun σ hσ => by
    unfold openActionMatrixEntry
    rw [a3 σ hσ]
  have eo : ∀ σ ∈ act'.G, auxiliaryActionDatum p act' U σ = auxiliaryActionDatum p act U σ := fun σ hσ => by
    funext x
    simp only [auxiliaryActionDatum, openActionSubst, em σ hσ]
  have hP' : Pair p X.ρ M.V act' M.ab := ⟨a1.trans hP.1, fun σ hσ => hP.2.1 σ (a1 hσ), hP.2.2.1, hP.2.2.2.1,
    fun σ hσ v hv i => by rw [a3 σ hσ]; exact hP.2.2.2.2 σ (a1 hσ) v hv i⟩
  have hX' : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act' M.ab M.b Fin.elim0 M.D U :=
    ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, fun σ hσ v hv => by
      refine (hX.2.2.2.2 σ (a1 hσ) v hv).trans ?_
      exact (congrFun (eo σ hσ) _).symm⟩
  have hc := boundary_equivariant_of_isFoxDerivationMatrix_atEveryPrime M hP' hX'
  have hy := y_rad hC
  have hρ : ∀ σ ∈ act'.G, ∀ k, auxiliaryActionDatum p act' U σ (M.D (y k)) =
      (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (M.ab (t k σ))) • M.D (y k) := fun σ hσ k =>
    (hX'.2.2.2.2 ⟨σ, hP'.1 hσ⟩ hσ _ (y k).2).symm.trans (h1 k ⟨σ, hP'.1 hσ⟩ (a2 hσ).1).2
  obtain ⟨n1', n2', -, n4'⟩ := eucl_num_atEveryPrime M hM hC
  have hsp : ∀ m ∈ M.D '' (Rad X.x : Set X.F), ∃ a : Fin f → padicIntMvPowerSeries p M.h, ∑ k, a k • M.D (y k) = m := by
    rintro _ ⟨v, hv, rfl⟩
    exact eucl_span_atEveryPrime M hC hv
  refine ⟨2 * g - 2, act', N, a1, a3, a4,
    { rk := by omega
      p3 := two_le_prime_cuspClasses_atEveryPrime X
      lat := hSn.1.2.1
      cont := hSn.1.2.2.1
      ht := hSn.1.2.2.2.1
      sen := hSn.1.2.2.2.2
      mod := hSn.2.1
      T_hol := hSn.2.2.1
      T_bd := hSn.2.2.2.1
      T_eq := hSn.2.2.2.2.1
      δ_span := fun a => ?_
      d_act := fun σ hσ => OpenSubgroupModule.OpenSubgroupAbelianisation.ab_twistedDualAction (hc σ hσ)
      d_th := OpenSubgroupModule.OpenSubgroupAbelianisation.sum_senMatrix_mul_groupElement_sub_one_atEveryPrime (OpenSubgroupModule.senFunctoriality_holds_atEveryPrime p) hSn (OpenSubgroupModule.SenAtEveryPrime.sen_trivial_module hSn.1) hc
      d_ρ := fun k => ?_
      ρ_act := fun σ hσ k => ⟨_, hρ σ hσ k⟩
      ρ_th := fun k => ?_
      ρ_uni := fun r k => ?_
      N2 := a5
      lam_N := eucl_lam_N hL ⟨hl0, HL, hHL, hl1⟩ a8 a9
      lam_fix := fun σ hσ => ?_
      jd := fun ζ hζ => ?_ }, ?_, a6, a7⟩
  · obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    exact ⟨_, ab_expand M.ex.2.1 hP.2.2.1 ⟨v, hv⟩⟩
  · refine (eucl_fund_atEveryPrime M (y k)).trans ?_
    rw [M.cap.2 _ (hy k), binomialMonomial_zero, sub_self]
  · obtain ⟨a, -, ha⟩ := OpenSubgroupModule.cocycleTwist_holds_atEveryPrime p M.h act' N act'.G (fun σ => M.ab (t k σ)) hSn.1
      ⟨act'.G_open, le_rfl, (h2 k).mono fun σ hσ => (a2 hσ).1, fun σ hσ τ hτ => by
        rw [← OpenSubgroupModule.OpenSubgroupAbelianisation.abelianisation_equivariant hP' ⟨σ, hP'.1 hσ⟩ hσ (htV k τ)]
        exact h3 k ⟨σ, hP'.1 hσ⟩ (a2 hσ).1 τ (a2 hτ).1⟩
    exact ⟨a, fun r => congrFun ((ha M.R U M.T hSn).1 _ fun σ hσ => hρ σ hσ k) r⟩
  · obtain ⟨Ψ, hΨ⟩ := eucl_uni_atEveryPrime M hM hy (M.b r)
    exact ⟨Ψ k, fun l => (hΨ k l).trans (by simp only [eq_comm])⟩
  · have e : semilinearSeriesAction₂ p act' σ = semilinearSeriesAction₂ p act σ := by
      funext F
      simp only [semilinearSeriesAction₂, em σ hσ]
    rw [e]
    exact eucl_lam_fix hT hL hl0 (a1 hσ) (hl1 σ (a2 hσ).2)
  · obtain ⟨n, hn⟩ := id hζ
    obtain ⟨y0, hy0⟩ := hJ t0 u0 hL n ζ hn
    refine ⟨y0, fun k => ?_⟩
    obtain ⟨-, -, -, -, q, K, L, a, m, w, v, -, b1, b2, b3, -⟩ := hy0 k
    refine ⟨q, v, w, b1, fun v' => (b2 v').imp fun b hb => vanishesToOrderModuloSpan_range hsp hζ hb, fun l => ?_⟩
    convert vanishesToOrderModuloSpan_range hsp hζ (b3 l) using 3
    funext r
    simp only [Thc, OpenSubgroupModule.SenOperatorOnVectors, a4 t0 u0 hL, Pi.add_apply]
  · refine le_antisymm (Submodule.span_le.2 fun m hm => ?_) (Submodule.span_mono ?_)
    · exact (Submodule.mem_span_range_iff_exists_fun _).2 (hsp m hm)
    · rintro _ ⟨k, rfl⟩
      exact ⟨y k, hy k, rfl⟩

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
