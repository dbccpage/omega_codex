import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisCommutant.Statements

noncomputable section

open Classical

namespace PadicSections.G.GaloisCommutantPart01

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians Matrix

theorem fxG : PadicSections.G.Statements₂.FxG := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l _ n _ ι₀ σ g hg x
  exact (hg x _ (QuotientAddGroup.out_eq' (ι₀ x)).symm).symm

end PadicSections.G.GaloisCommutantPart01
