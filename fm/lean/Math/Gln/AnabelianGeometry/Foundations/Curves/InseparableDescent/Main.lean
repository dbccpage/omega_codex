import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.LiftExistence
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.LiftUniqueness
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.PBasisExists
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.KernelSubfieldForm
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.IteratedLeibniz
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.Reduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem u1L_of (hDn0 : CurveFormAuxiliaryA) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) (hKa0 : KodairaSpencerStatement) (hRs : ResidueStatement) (hKsE : KsE)
    (hLD : PlaceDivisorFirstStatement) : U1L := by
  intro p k Ω _ _ _ hp hUm C hC _ L F₁ hSL hF D hD hks
  obtain ⟨Δ⟩ := hDe p k k Ω hp hUm C hC
  exact PadicSections.G.LiftExistence.valuationDivisionOneDerivation_of hDn0 hDe hDe2 hKa0 hRs hKsE hLD p k Ω hp hUm C hC L F₁ hSL hF D hD Δ
    (fun ks h => hks Δ ks h)

theorem u1_of (hDn0 : CurveFormAuxiliaryA) (hKsE : KsE) (hRs : ResidueStatement) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) (hKa0 : KodairaSpencerStatement) (hGn : PlaceDivisorTowerClause)
    (hLD : PlaceDivisorFirstStatement) : U1 :=
  u1_of_parts2 PadicSections.G.PBasisKernelExistence.pBasisWithDerivationKernel_holds (u1L_of hDn0 hDe hDe2 hKa0 hRs hKsE hLD)
    (PadicSections.G.LiftUniqueness₂.liftUniqueness_of_derivation_of_residue hDn0 hDe hKa0 hRs hGn) PadicSections.G.DerivationActionKernelProof.derivationActionAndKernel_holds PadicSections.G.IteratedLeibnizRule.derivationPthIterate_holds

end PadicSections.G.Mv
