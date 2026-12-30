import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.WeilPairingUnimodular

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace TateModulePairingPart03

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.WeilPairingBilinear₂ PadicSections.G.WeilPairingData PadicSections.G.PairingDiscreteLogarithmMatrix PadicSections.G.WeilPairingFormula PadicSections.G.WeilPairingAntisymmetry
  PadicSections.G.WeilPairingDetUnit Matrix

theorem pb (hS2 : S2) : PadicSections.G.TateModuleExistenceStatement.PairingHasIntegralMatrix := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l _ ζ hne hζ n _ ι hker hran
  have hl : l.Prime := Fact.out
  have hS := fun j => hS2 p K k Ω hp hU h T hT (l ^ j) (PadicSections.G.TateModuleExistenceStatement.not_dvd_pow hp hl hne j)
  have hP : WeilPairingHypotheses T ζ ι :=
    { ker := hker
      ran := hran
      zt := hζ
      bil := fun j => ⟨(hS j).1, (hS j).2.1⟩
      pw := fun j A B hA hB => (hS j).2.2.1 A B hA hB
      pairing_self₂ := fun j => (hS j).2.2.2.1
      mn := fun j A B hA hB => (hS j).2.2.2.2.2.1 l A B hA hB
      nd := (hS 1).2.2.2.2.2.2.1 }
  refine ⟨Matrix.of (Psi ζ ι), hker, hran, det_unit hP, weilPairingMatrix_transpose_eq_neg hP, ?_⟩
  intro j x y A B hA hB
  exact formula hP j x y A B hA hB

end TateModulePairingPart03
end G
end PadicSections
