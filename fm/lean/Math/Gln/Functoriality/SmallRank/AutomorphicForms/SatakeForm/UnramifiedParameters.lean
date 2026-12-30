import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
namespace RamanujanSelberg
open AutomorphicRepresentationsGL
theorem parU : UnramifiedParameterSatakeMatch := fun k _ π v => by
  have P : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems := LocalLanglandsCorrespondence.recs.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have g : (π.1.2.loc v).Good := (LocalHarmonicAnalysis.locAll.1 _ _ π.1.2 v).1.1
  refine ⟨P.cas (WeilDeligneTheory.ptV k v) _ _ g, fun s => ?_⟩
  obtain ⟨z, h, -, -⟩ := Lt.hecke_ex LocalCoefficients.wlf P (x := WeilDeligneTheory.ptV k v) g s
  obtain ⟨α, a, e⟩ := Classical.epsilon_spec (p := fun t => ∃ α, HeckeM (π.1.2.loc v) α ∧ t = ms α) ⟨_, _, h, rfl⟩
  exact (Lt.hecke_sat LocalCoefficients.wlf P (x := WeilDeligneTheory.ptV k v) g a).2.trans e.symm
end RamanujanSelberg
