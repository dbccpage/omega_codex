import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.Nonvanishing

noncomputable section

open Classical

namespace PadicSections.G.CartierProductFamilyMain

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem sh_of_q (hQ : PadicSections.G.CartierProductFamilyReduction.Q) (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) (hPp : MultiplicationByIntegerProperty)
    (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf) (hKtg : Ktg) : TensorDifferentialAuxiliaryC :=
  PadicSections.G.CartierProductFamilyReduction.glue (PadicSections.G.FamilyProperty.f_holds hTn2 hCa0 hDe2 hPp hKta hKtb hKtc hKtd hKtf)
    (PadicSections.G.StablePartNonzero.m_holds hTn2 hCa0 hDe2 hPp hKta hKtb hKtc hKtd hKtf hKtg) hQ

end PadicSections.G.CartierProductFamilyMain
