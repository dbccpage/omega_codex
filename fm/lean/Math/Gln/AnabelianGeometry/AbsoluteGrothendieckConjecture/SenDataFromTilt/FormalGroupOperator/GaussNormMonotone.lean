import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

theorem gaussNormMono_holds : gaussNormMono := by
  intro p _ r r' f hr hrr hf
  refine ⟨(AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateRestrictionBound_thm (C' := ℂ_[p]) (g := (rankOneBaseCp p).g) (fun _ => r')
    (fun _ => r) (fun _ => hr) (fun _ => hrr)).1 hf, ?_⟩
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ f) fun t => ?_
  refine le_trans ?_ (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hf t)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simp only [Finsupp.prod]
  exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg hr.le _) (fun j _ => pow_le_pow_left₀ hr.le hrr _)

theorem jet_map_gauss_norm_le : jetNormBound := by
  intro p _ hp3 n hn f hf
  exact (multFormalGroupFunctions p hp3).levelRestriction_norm n hn f hf

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
