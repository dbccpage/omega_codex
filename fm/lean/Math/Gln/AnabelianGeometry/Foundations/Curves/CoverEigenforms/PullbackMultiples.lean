import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Part03
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem isDivOf_zpow₃ {K F : Type} [Field K] [Field F] [Algebra K F] {y : F} {Dy : B.HDiv K F}
    (h : B.IsDivOf K F y Dy) (m : ℤ) : B.IsDivOf K F (y ^ m) (m • Dy) := by
  intro V t ht
  rw [map_zpow₀, h V t ht, Finsupp.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]

theorem pu_zsmul_of_pu {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    {a : F →ₐ[k] E} {D : B.HDiv k F} {D' : B.HDiv k E} (h : ZarhinThetaJacobians.IsDivisorPullback₂ a D D') (m : ℤ) :
    ZarhinThetaJacobians.IsDivisorPullback₂ a (m • D) (m • D') := by
  intro W V t u hWV ht hu
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm m, mul_comm m,
    zpow_mul, zpow_mul, h W V t u hWV ht hu]

end PadicSections.G.Mv
