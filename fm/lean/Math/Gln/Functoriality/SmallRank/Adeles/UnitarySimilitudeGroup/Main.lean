import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.UnitsModuloSquares
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.GoodPlaces
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.LevelDecomposition
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura

theorem stSoft : StSoft := fun k E₀ _ _ B _ _ _ _ _ N _ C S h => by
  have hn : 0 < N := by have := h.one; omega
  have hF : ReducedNormProperties N k B := reducedNormStatement_holds N k B hn h.dat.central h.dat.dim
  have f1 : ∀ K : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) →
      ∃ X : Finset (UnitarySimilitudeGroupType B C), ∀ x, ∃ γ ∈ Del B C, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b :=
    fun K hKo _ => AdelicSimilitudeGroup.fin_cls h K hKo
  have f2 : ∀ K : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) →
      ∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Del B C}.Finite :=
    fun K _ hKc x => AdelicSimilitudeGroup.stab_fin h.dat hF K hKc x
  exact ⟨AdelicSimilitudeGroup.tg, AdelicSimilitudeGroup.t2, fun w ψ hw => AdelicSimilitudeGroup.splitW w ψ hw, fun w a hs ha => AdelicSimilitudeGroup.existsUnique_isOppositeCentral h.base w a hs ha,
    fun K hKo hKc => ⟨f1 K hKo hKc, f2 K hKo hKc, fun K' hKo' hKc' => AdelicSimilitudeGroup.good h K K' hKo hKc hKo' hKc',
      fun K' hle hK' => AdelicSimilitudeGroup.dec AdelicSimilitudeGroup.tg f1 f2 hKo hKc hle hK'⟩⟩
end UnitarySimilitudeShimura
