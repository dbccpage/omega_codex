import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyRealStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
theorem selfDualIsUnitary_holds : AutomorphyLifting.TrivialMonodromyCompatibility.RegularAlgebraicSelfDualUnitary := fun k _ m τ _ _ hd => by
  obtain ⟨s, hs⟩ := τ.2.1
  have h := AutomorphicRepresentationsGL.Cusp.cen_dual τ hs
  rw [hd] at h
  have e : s = -s := AutomorphicRepresentationsGL.Cusp.cen_unique τ hs h
  refine ⟨s, ?_, hs⟩
  have := congrArg Complex.re e
  simp only [Complex.neg_re] at this
  linarith
theorem localParameterDimension_holds : AutomorphyLifting.TrivialMonodromyCompatibility.LocalParameterDimension := fun _ π P hP _ => LocalCoefficients.Det.dimP_parT LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal π P hP
end AutomorphyLifting.TrivialMonodromyCompatibility
