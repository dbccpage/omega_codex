import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.LocalCase
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Specialization

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem hz_of_ka0_srP_ar_av0_leR_r2_rs_de2 (hKa0 : KodairaSpencerStatement) (hSrP : SrP) (hAR : DerivationReductionStep) (hAv0 : LocalEquationProperties) (hLeR : LocalEquationAuxiliaryC) (hR2 : R2)
    (hRs : ResidueStatement) (hDe2 : DerivationStatementTwo) : RepartitionIdentity :=
  repartitionIdentity_of_regularLiftIdentity hKa0 hSrP hRs hDe2
    (regularLiftIdentity_of_local (localLiftIdentity_of_localEquationProperties hKa0 hDe2 hAv0 (derivationReductionSpecialization_of hAv0.2.1 hLeR hR2) hLeR) hAR)

end PadicSections.G.Mv
