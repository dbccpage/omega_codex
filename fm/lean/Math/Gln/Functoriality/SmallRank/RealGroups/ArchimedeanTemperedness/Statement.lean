import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.Statements
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory
open AutomorphicRepresentationsGL RankinSelbergTheory
def GammaZerosForceFiniteLZero : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n m : ℕ) (ρ : Cusp k (Fin n)) (π : Cusp k (Fin m))
  e u l z e' u' l' z' (w : CP k) (x y : ℂ) P Pd ε f, 0 < m → m < n → ρ.Unitary → π.Unitary → Ind ρ e u l z → Ind π e' u' l' z' →
  0 < meromorphicOrderAt (fun s => ∏ i, BaseChangeAndInduction.gC (l w i) (z w i) s) x →
  0 < meromorphicOrderAt (fun s => ∏ j, BaseChangeAndInduction.gC (l' w j) (z' w j) s) y →
  AreFiniteLocalFactors ρ π P Pd ε → Differentiable ℂ f → HasEulerProductFarRight P 1 f → f (x + y) = 0
def GammaZerosOfExactGodementJacquet : Prop := ExactGodementJacquetGamma → HeckeInfinityTypesDense → HeckeCharacterCuspInduced → GammaZerosForceFiniteLZero
def WeakTensorInfinitesimalCharacter : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (X Z A : AutomorphicTensorProduct.Isob k), AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.Unit A →
  AutomorphicTensorProduct.IsWeakTensorProduct₂ X Z A → ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = (BaseChangeAndInduction.isobaricInfinitesimalCharacter X φ).bind fun p => (BaseChangeAndInduction.isobaricInfinitesimalCharacter Z φ).map (p + ·)
def WeakTensorCharacterOfGammaFactors : Prop := AutomorphicTensorProduct.In → TensorProductLocalParameters.StrongMultiplicityOnePair → WeakTensorInfinitesimalCharacter
def TemperedAtInfinityOfGammaZeros : Prop := AutomorphicTensorProduct.Core → SimpleTraceFormula.SimpleSupercuspidalProperties → RankinSelbergTheory.ArchimedeanComponentProperty → WeakTensorInfinitesimalCharacter → GammaZerosForceFiniteLZero → HeckeInfinityTypesDense → HeckeCharacterCuspInduced → UnitaryWhittaker.NonVanS → TensorProductLocalParameters.T4i
end ArchimedeanWhittakerTheory
