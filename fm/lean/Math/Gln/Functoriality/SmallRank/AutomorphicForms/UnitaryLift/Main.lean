import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.UnramifiedTheorems
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryUniqueness.CompactInduction
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.Main
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements
namespace UnitaryLift
theorem uniq : LocalUniquenessAll := tUniq' iwasawaPropertiesAll_holds
theorem g24 : ExistsGammaFactorAll := t24 iwasawaPropertiesAll_holds tFlat sec rat local_zeta_integral_rational local_zeta_integral_nonvanishing uniq
theorem loc : UnitaryWhittaker.Loc := ⟨tQ, iwasawaPropertiesAll_holds, tWh, sphOne, tFlat, casselmanShalikaFamiliesAll_holds, sec, rat, tMatG, local_zeta_integral_rational, local_zeta_integral_nonvanishing, local_zeta_integral_spherical_section, unramified_zeta_integral_formula, g24, line, unr, ext, s0⟩
theorem pack (hC : LocalComponentsDetermined) (hN : NonvanishingStatement) : LocalFactorPackage :=
  tPack tOK iwasawaPropertiesAll_holds tFlat casselmanShalikaFamiliesAll_holds sec rat spherical_intertwining_factor local_zeta_integral_rational local_zeta_integral_spherical_section unramified_zeta_integral_formula g24 unr' hC hN sphOne tw
theorem asm (hS : RankinSelbergTheory.Sha) (hF : RankinSelbergTheory.GlobalFunctionalEquation₂) (h2 : RankinSelbergTheory.H2) : StandardAdditiveCharacterExists ∧ UnramifiedCMComparison ∧ UnitaryCuspFamilyBoundExists ∧ RankinSelbergLocalFactorProperties ∧ ExponentBoundOfFamilyBound ∧ LocalFactorsLiftProperties :=
  ⟨tPsi, tUnrE, tFam' hS, tLF, exponentBoundOfFamilyBound_holds, lift hS hF h2⟩
end UnitaryLift
