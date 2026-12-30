import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.TestCurveStatements

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def ClassGroupBaseChangeAtInfinity : Prop := ∀ (Om Om' F F' : Type u) [Field Om] [IsAlgClosed Om] [Field Om']
  [IsAlgClosed Om'] [Field F] [Algebra Om F] [Field F'] [Algebra Om' F'] (j : Om →+* Om')
  (f : Om[X]) (g : ℕ) (C : KCurve Om F f) (C' : KCurve Om' F' (f.map j)), KSmooth f g →
  ∃ bc : B.Pic Om F →+ B.Pic Om' F', Function.Injective bc ∧
    (∀ a b : Om, b ^ 2 = aeval a f → bc (DivisorClass₂ (C.ptDiv a b)) = DivisorClass₂ (C'.ptDiv (j a) (j b))) ∧
    ∀ (w : Om) (V : B.HPlace Om F) (V' : B.HPlace Om' F'), C.IsSecondChartPoint g V 0 w → C'.IsSecondChartPoint g V' 0 (j w) →
      bc (DivisorClass₂ (Finsupp.single V 1)) = DivisorClass₂ (Finsupp.single V' 1)

def OcticFixedClassNormBoundKeepingInfinity : Prop := ∀ (T : OcticCurveData) (j : H.TOm →+* H.TCp) (L : IntermediateField ℚ H.TOm),
  FiniteDimensional ℚ L → ∀ (F' : Type) [Field F'] [Algebra H.TCp F']
  (C' : KCurve H.TCp F' (IntegralOcticPolynomial.map (algebraMap S4O H.TCp))) (Fb : Type) [Field Fb]
  [Algebra (IsLocalRing.ResidueField S4O) Fb]
  (Cb : KCurve (IsLocalRing.ResidueField S4O) Fb (IntegralOcticPolynomial.map (IsLocalRing.residue S4O)))
  (red : B.Pic H.TCp F' →+ B.Pic (IsLocalRing.ResidueField S4O) Fb), KIsRed C' Cb 3 red →
  ∀ bc : B.Pic H.TOm T.F →+ B.Pic H.TCp F', (∀ a b : H.TOm, b ^ 2 = aeval a H.tf →
    bc (DivisorClass₂ (T.C.ptDiv a b)) = DivisorClass₂ (C'.ptDiv (j a) (j b))) →
  (∀ (w : H.TOm) (V : B.HPlace H.TOm T.F) (V' : B.HPlace H.TCp F'), T.C.IsSecondChartPoint 3 V 0 w →
    C'.IsSecondChartPoint 3 V' 0 (j w) → bc (DivisorClass₂ (Finsupp.single V 1)) = DivisorClass₂ (Finsupp.single V' 1)) →
  ∃ (R : Fin 3 → B.HPlace H.TCp F') (N' : ℕ) (r : S4O.ValueGroup), IsGenericBasePoints S4O C' 3 R ∧
    1 ≤ N' ∧ S4O.valuation (19 : H.TCp) ≤ r ∧ r < 1 ∧ (∀ ε, ε ≠ 0 → ∃ k : ℕ, r ^ k < ε) ∧
    ∀ y : B.Pic H.TOm T.F, (∀ σ : H.TOm ≃ₐ[ℚ] H.TOm, (∀ z ∈ L, σ z = z) → T.act σ y = y) →
      (∃ D ∈ B.DegreeZeroDivisors H.TOm T.F, DivisorClass₂ D = y) →
      red (N' • bc y) = 0 ∧ (red (bc y) = 0 → S1NormLe S4O C' 3 R (bc y) r)

end K
end PadicSections

end
