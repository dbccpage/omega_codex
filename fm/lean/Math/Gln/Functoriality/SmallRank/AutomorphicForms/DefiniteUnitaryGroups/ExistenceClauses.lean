import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalDivisionAlgebraNorms
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition

open scoped NumberField TensorProduct Matrix Topology Classical UnitaryBaseChange
open NumberField
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ RationalPoints prG jG Datum act)

namespace TameTaylorWilesSystems
noncomputable section

def HyperspecialFrameExists : Prop := UnitaryBaseChange.ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S _ =>
  ∃ F : DefiniteUnitaryGroup.Frame N B C S, ∀ w, AutomorphyLiftingStatement.conjPlace E w = w → DefiniteUnitaryGroup.Hyp B N C w (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w)

theorem localJacquetLanglands_of_type (h2 : HyperspecialFrameExists) : UnitaryDatumConstruction₂.ConstituentContainingType := by
  intro E _ _ B _ _ _ _ _ N C S A hU hO h1 hD l π' hπ' w hw σ hσ d r hr hJL j' hj0 hjπ hjK
  obtain ⟨F, -⟩ := h2 E B N C S A hU hO h1 hD
  obtain ⟨nf, χ, hχ, hc, φ, hφ0, hφπ, hφ⟩ :=
    UnitaryFormsExistence.exists_twist hD (DefiniteUnitaryGroup.tFacts _ _ _ _ _ F) (by omega) l hπ' hw hr j' hj0 hjπ hjK
  exact UnitaryFormsExistence.local_twist_of_supercuspidal_transfer nf l hσ hr hJL χ hχ hc φ hφ0 hφπ hφ

end
end TameTaylorWilesSystems
