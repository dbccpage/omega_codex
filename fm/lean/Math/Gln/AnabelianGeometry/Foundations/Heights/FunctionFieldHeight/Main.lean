import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Assembly
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.PeriodInvariance
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.HeightZero
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.ParallelogramLaw

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem ht_of (hC0 : C0) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hSp0 : RingHomExtendsToSpecialization) (hDv : Dv)
    (hPs : ThetaFunctionFourthStatement) (productStatement₂ : ThetaProductStatement) (hPj : PolarDivisorStatement) (hS5 : S5) : HeightStatement :=
  functionFieldHeight_properties_of_parts (height_existsUnique_of hC0 hS0a hS0b hS0c hSp0 hPj hDv) algebraicElements_htO
    (height_zero_of hC0 hS0a hPj hPs) (height_period_invariant_of hC0 hS0c)
    (height_parallelogram_law_of hC0 hS0a hS0b hS0c hSp0 hPj hDv hS5 productStatement₂) (height_invariance_of hC0 hS0a hPj)

end PadicSections.G.ZarhinThetaJacobians
