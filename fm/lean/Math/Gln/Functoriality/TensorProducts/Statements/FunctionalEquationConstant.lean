import Gln.Functoriality.TensorProducts.Statements.AnalyticLocalTheorem
open Matrix MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open UnitaryWhittaker.ArchimedeanZetaAssembly (IsEntireGluing)
def TowerFunctionalEquationUniform : Prop := AllL fun 𝕜 _ C L => ∀ n (I I' : Multiset C.I), ∃ κ : ℂ, ∀ M M' : Multiset (PP C), M.map Prod.fst = I → M'.map Prod.fst = I' →
  ∀ (W : Fn 𝕜 (n + 1)) (w : Fn 𝕜 n), Tow C true (n + 1) M W → Tow C false n M' w →
    ∃ x E, IsEntireGluing x (fun s => AdjacentRankRankinSelbergIntegral s W w * L.aa M M' s) (fun s => AdjacentRankRankinSelbergIntegral (1 - s) (contragredientWhittaker W) (contragredientWhittaker w) * (κ * L.bb M M' s)) E
def UniformLocalImplication : Prop := EntireOrderProperties → EntireFamilyProperties → ContinuationParameterContinuity → TowerClosure₂ → TowerFunctionalEquationUniform → FamilyClosure → PairFamilyClosureProperties → TowersNotOrthogonalToDual → LocalTheoremPadded → AnalyticLocalTheorem
end FontaineMazurTheory.Z
