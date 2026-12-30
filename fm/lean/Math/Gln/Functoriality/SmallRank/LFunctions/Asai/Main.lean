import Gln.Functoriality.SmallRank.LFunctions.Asai.Holomorphy
import Gln.Functoriality.SmallRank.LFunctions.Asai.FiniteAdeles
import Gln.Functoriality.SmallRank.LFunctions.Asai.LittlewoodIdentity
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.ConjugationBasic
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.AdelicCharacters
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.KirillovKernel
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.HolomorphyRightOfOne
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
namespace CMBaseChange
theorem asai_holomorphy (hS : Step) : AsH :=
  asai_holomorphy_of_local_and_global_hypotheses embEx cmp conj hS (averagedFourierExpansion_of cmp conj) (intZ_of_cmp_of_conj cmp conj) topK hol (locU lit) (asaiLocalIntegralAnyPlace_holds cmp) (RankinSelbergTheory.ArchimedeanIwasawa.arch cmp)
theorem asH : AsH := asai_holomorphy step
end CMBaseChange
