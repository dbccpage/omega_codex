import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SpectralIdentityClassForm
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.IrreducibleDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.TemperedAtInfinity
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
section
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem twist_lifting_quadratic_cm (h1 : BaseChangeAndInduction.I1c) (h2 : UPr) : UPq := by
  intro k k' _ _ _ s σ η C tr n hn τ v t l o u sp i
  rcases tr with tr | tr
  · obtain ⟨T, uT, W, L⟩ := h2 k k' 2 s σ η C Nat.prime_two rfl tr inferInstance n hn τ v t l o u sp i
    refine ⟨T, uT, W, fun v w e hs => ?_⟩
    have tp := splE_incl hs (SupportCharacterSeparation.residueDegree_of_localIso hs)
    have a : localComponentClass τ v = pull e.toRingHom (localComponentClass T w) := by
      rw [pull_cl]; exact cl_of_iso (L v w e hs)
    rw [isobaricSupport, isobaricSupport, Multiset.singleton_bind, Multiset.singleton_bind]
    show supp (localComponentClass T w) = (supp (localComponentClass τ v)).map _
    rw [← supp_pull tp.symm (by rw [CuspFormLocalComponents₂.rank_localComponent]; exact hn), a, pull_symm]
  · exact h1 k k' 2 s σ η C Nat.prime_two inferInstance n hn τ v t l o u sp i
end TotallyRealFunctoriality
end
end
section
namespace TotallyRealFunctoriality
theorem induction_datum_irreducible : InductionDatumIrreducible := induction_datum_irreducible_of BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds AutomorphicTensorProduct.places
end TotallyRealFunctoriality
end
