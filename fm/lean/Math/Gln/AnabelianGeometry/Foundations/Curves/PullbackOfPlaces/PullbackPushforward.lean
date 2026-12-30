import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.Part01
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PullbackExistence
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PushforwardExistence
noncomputable section
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem divisorPullbackExists_holds : DivisorPullbackExists₃ := by
  intro Ω F E _ _ _ _ _ _ p hF hE D
  exact ZarhinThetaJacobians.exists_divisor_pullback Ω F E hF hE p D

theorem divisorPushforwardExists_holds : DivisorPushforwardExists := by
  intro Ω F E _ _ _ _ _ _ q hF hE D'
  exact ZarhinThetaJacobians.exists_divisor_pushforward Ω F E hF hE q D'
end PadicSections.G.LocalCurveModels
