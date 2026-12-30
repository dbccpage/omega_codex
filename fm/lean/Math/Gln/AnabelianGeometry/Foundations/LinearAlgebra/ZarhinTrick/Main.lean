import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.Dimension
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.Image

namespace PadicSections.G.ThetaVarieties

open Matrix PadicSections.G.MatrixActionLinear PadicSections.G.IsotropicSubspaceForm PadicSections.G.LagrangianHalves PadicSections.G.IsotropicSubspaceDimension PadicSections.G.StableSubspaceImage

theorem tk2_holds : ZarhinTrickStatement := by
  intro F _ _ n _ _ Ψ I W hd hΨ hI
  exact ⟨lag Ψ hd hΨ I hI W, finrank_span_sp_eq_four_mul_card Ψ hd I hI W,
    fun g a _ hW hg z hz => g_stab Ψ I W g a hW hg z hz, image_sub_matrixQuadrupleAction_sp Ψ I hI W⟩

end PadicSections.G.ThetaVarieties
