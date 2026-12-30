import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.SpectralNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.OpenImageStatement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

theorem openImageSenOperatorPullback_holds : openImageSenOperatorPullback := by
  intro p _ hp3 d e act c up F S O L Y hHT _ _ R H0 H1 U T0 n1 c' _ hSen
  obtain ⟨hH1o, -, hTmem, hTb, ⟨th, u, hLog⟩, hall⟩ := hSen
  obtain ⟨hUsen, -⟩ := hall th u hLog
  refine ⟨hH1o.preimage O.res_cont, ?_, ?_, ?_⟩
  · intro r hr i j
    obtain ⟨m, hm⟩ := AbsoluteGrothendieck.MultivariableSenOperator.J.exists_le_rho_of_lt_one (p := p) hr.2.1
    have hr0 : 0 < r :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1
    have hT := hTmem _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ m) i j
    exact (openImagePadicComplexPullback_mem_and_gaussNorm_le O Y hr (tate_restricted_of_radius_le_and_polyradiusGaussNorm_le hr0 hm hT).1).1
  · intro σ hσ
    have h := hUsen (O.res σ) hσ
    have e1 : (U (O.res σ)).map (openImagePadicIntPullback O Y) =
        (cocycleOverPadicComplex p U (O.res σ)).map (openImagePullbackRingHom O Y) := by
      ext i j
      simp [cocycleOverPadicComplex, openImagePullbackRingHom_apply, openImagePadicIntPullback_eq_complexPullback]
    have e2 : (T0.map (openImagePadicComplexPullback O Y)).map (Y.act σ) =
        (T0.map (inertiaPowerSeriesAction p act (O.res σ))).map (openImagePullbackRingHom O Y) := by
      ext i j
      simp [openImagePullbackRingHom_apply, act_openImagePadicComplexPullback hHT]
    have e3 : ((U (O.res σ)).map (openImagePadicIntPullback O Y)).map (fun f => Y.sF * Y.ds f) =
        ((cocycleOverPadicComplex p U (O.res σ)).map (senDerivation₂ p d e c th)).map (openImagePullbackRingHom O Y) := by
      ext i j
      simp [cocycleOverPadicComplex, openImagePullbackRingHom_apply, openImagePadicIntPullback_eq_complexPullback, openImagePadicComplexPullback_eulerOperator hHT O Y hLog]
    have e4 : T0.map (openImagePadicComplexPullback O Y) = T0.map (openImagePullbackRingHom O Y) := by
      ext i j
      simp [openImagePullbackRingHom_apply]
    rw [e3, e2, e1, e4, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (map_add (openImagePullbackRingHom O Y)), h]
  · obtain ⟨k0, hk⟩ := snorm_jt_openImagePullback_le_gaussNorm hp3 O Y
    refine ⟨max L.n0 n1, (k0 : ℝ) + c', le_max_left _ _, fun n hn i j => ?_⟩
    refine (hk n (le_trans (le_max_left _ _) hn) _ fun r hr => hTmem r hr i j).trans ?_
    have hb := hTb (n + k0) (by have := le_max_right L.n0 n1; omega) i j
    refine hb.trans (le_of_eq ?_)
    push_cast
    ring_nf

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
