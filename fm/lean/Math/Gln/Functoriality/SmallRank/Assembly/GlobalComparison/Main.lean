import Gln.Functoriality.SmallRank.Assembly.GlobalComparison.GammaFactors
import Gln.Functoriality.SmallRank.Assembly.GlobalComparison.UnitaryModels
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.WhittakerComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.LocalComponents
noncomputable section
namespace AutomorphicRepresentationsGL
open Gl SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL.Sp AutomorphicComparison
theorem gdEx' (ck : CKPSSGenericSymplecticFunctoriality) (hs : HechtSchmidLeadingExponents) (ht : LocalLanglandsGL) (l11 : T.ExistsTwistedInducedCuspForm) (l13 : T.ExistsIsobaricSumOfInduced) : T.GlobalizationDataExist :=
  globalizationDataExist_of_functoriality ck hs ht (fun _ _ _ ψ m hn => flath_semilocal_symplectic hn ψ m) l11 l13
variable [Fact CharCusp] {R : LLC W0}
theorem GlobalComparisonHypotheses.mk' (ck : CKPSSGenericSymplecticFunctoriality) (hs : HechtSchmidLeadingExponents) (hE : WeilDeligneTheory.T.EpsLoc) (af : SymmetricPowerDeduction.AutFacts W0) (r : IsLocalLanglandsRec R) : GlobalComparisonHypotheses R :=
  ⟨ck, hs, WeilDeligneTheory.localFacts WeilDeligneTheory.weil hE _, af, WeilDeligneTheory.localShape_world WeilDeligneTheory.weil hE _, r, fun _ _ _ ψ m hn => inFlath hn ψ m⟩
theorem functorialLiftHypotheses_of_eq_dict_glob (H : GlobalComparisonHypotheses R) (cs : CasselmanShalikaSymplecticFormula) (W : WeilGroupTheorems) (B : Bas) (P : GlobalGLTheorems) (O : T.ParOps) (hE : WeilDeligneTheory.T.EpsLoc)
    (gd : T.GlobalizationDataExist) (cusp X K n lam v₀ a b c) (G : Glob R K n lam v₀) (hG : G = (dict H gd cusp X).glob K n lam v₀ a b c) :
    FunctorialLiftHypotheses G.ψ G.m G.σ0 G.ℒ G.l := by
  refine functorialLiftHypotheses_of_functionalEquation H cs W B.recX (gd K n lam v₀ a b c) (one_le_of a) c _ G hG ?_
  subst hG
  refine rankinSelbergFunctionalEquation_of_unramified W B P O hE R H.r.1 _ lem11 a b c (gd K n lam v₀ a b c).some.std fun σ 𝒲 v h1 h2 o ⟨W, hW, s⟩ => ?_
  obtain ⟨-, -, u, -⟩ := H.unr (one_le_of a) cs h1 h2 v o hW s
  exact (congrArg SymmetricPowerDeduction.Loc.Unr (tau_par (H.tau (one_le_of a) h1) h2 v)).mpr u
end AutomorphicRepresentationsGL
