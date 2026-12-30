import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.Extension
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.Stability

noncomputable section

namespace PadicSections.G.DerivationDescentMain

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem derivation_extension_of_parts (hKa0 : KodairaSpencerStatement) (hRs : ResidueStatement) : LocalEquationAuxiliaryB :=
  PadicSections.G.DerivationDescentParts.dr_of_drK_drE (PadicSections.G.DerivationStability.drK hKa0 hRs) derivationDescent_drE

end PadicSections.G.DerivationDescentMain
