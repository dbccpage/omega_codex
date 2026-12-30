import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.NormRelationStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.FunctionFieldData

noncomputable section

open Polynomial Filter Topology

namespace PadicSections
namespace K

universe u

def HyperellipticFunctionFieldExists : Prop := ∀ (Om : Type u) [Field Om] (f : Om[X]), (2 : Om) ≠ 0 → Squarefree f →
  1 ≤ f.natDegree → ∃ (F : Type u) (_ : Field F) (_ : Algebra Om F), Nonempty (KCurve Om F f)

def KernelOfReductionNormProperties : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] [CharZero Om]
  (O : ValuationSubring Om) (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F]
  (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
  (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O)))
  (red : B.Pic Om F →+ B.Pic (IsLocalRing.ResidueField O) Fb), HasHyperellipticGoodReduction O fO g → KIsRed C Cb g red →
  ∀ R, IsGenericBasePoints O C g R → ∀ p : ℕ,
    S4NormHyp red.ker (fun a r => S1NormLe O C g R a r) p (O.valuation (p : Om))

def SecondChartClassNormBound : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] [CharZero Om]
  (O : ValuationSubring Om) (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F]
  (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
  (C : KCurve Om F (fO.map (algebraMap O Om)))
  (_Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))), HasHyperellipticGoodReduction O fO g →
  ∀ R, IsGenericBasePoints O C g R → ∀ (a b a' b' : Om) (u w u' w' : O),
    b ^ 2 = aeval a (fO.map (algebraMap O Om)) → b' ^ 2 = aeval a' (fO.map (algebraMap O Om)) →
    (u : Om) * a = 1 → (u' : Om) * a' = 1 → (w : Om) = b / a ^ (g + 1) →
    (w' : Om) = b' / a' ^ (g + 1) → IsLocalRing.residue O u = 0 →
    IsLocalRing.residue O u' = 0 → IsLocalRing.residue O w = IsLocalRing.residue O w' →
    ((IsLocalRing.residue O w ≠ 0 ∧
      S1NormLe O C g R (C.kap (a, b) - C.kap (a', b')) (O.valuation ((u : Om) - u'))) ∨
     (IsLocalRing.residue O w = 0 ∧
      S1NormLe O C g R (C.kap (a, b) - C.kap (a', b')) (O.valuation ((w : Om) - w'))))

abbrev S4O : ValuationSubring H.TCp := (Valued.v : Valuation H.TCp NNReal).valuationSubring

def IntegralOcticPolynomial : S4O[X] := X ^ 8 + 14 * X ^ 4 + 1

def OcticGoodReductionAtNineteen : Prop := HasHyperellipticGoodReduction S4O IntegralOcticPolynomial 3

def IntegralOcticPolynomialMap : Prop := ∀ j : H.TOm →+* H.TCp, IntegralOcticPolynomial.map (algebraMap S4O H.TCp) = H.tf.map j

def OcticFixedClassNormBound : Prop := ∀ (T : OcticCurveData) (j : H.TOm →+* H.TCp) (L : IntermediateField ℚ H.TOm),
  FiniteDimensional ℚ L → ∀ (F' : Type) [Field F'] [Algebra H.TCp F']
  (C' : KCurve H.TCp F' (IntegralOcticPolynomial.map (algebraMap S4O H.TCp))) (Fb : Type) [Field Fb]
  [Algebra (IsLocalRing.ResidueField S4O) Fb]
  (Cb : KCurve (IsLocalRing.ResidueField S4O) Fb (IntegralOcticPolynomial.map (IsLocalRing.residue S4O)))
  (red : B.Pic H.TCp F' →+ B.Pic (IsLocalRing.ResidueField S4O) Fb), KIsRed C' Cb 3 red →
  ∀ bc : B.Pic H.TOm T.F →+ B.Pic H.TCp F', (∀ a b : H.TOm, b ^ 2 = aeval a H.tf →
    bc (DivisorClass₂ (T.C.ptDiv a b)) = DivisorClass₂ (C'.ptDiv (j a) (j b))) →
  ∃ (R : Fin 3 → B.HPlace H.TCp F') (N' : ℕ) (r : S4O.ValueGroup), IsGenericBasePoints S4O C' 3 R ∧
    1 ≤ N' ∧ S4O.valuation (19 : H.TCp) ≤ r ∧ r < 1 ∧ (∀ ε, ε ≠ 0 → ∃ k : ℕ, r ^ k < ε) ∧
    ∀ y : B.Pic H.TOm T.F, (∀ σ : H.TOm ≃ₐ[ℚ] H.TOm, (∀ z ∈ L, σ z = z) → T.act σ y = y) →
      (∃ D ∈ B.DegreeZeroDivisors H.TOm T.F, DivisorClass₂ D = y) →
      red (N' • bc y) = 0 ∧ (red (bc y) = 0 → S1NormLe S4O C' 3 R (bc y) r)

def OcticNineteenAdicLimit : Prop := ∀ (T : OcticCurveData) (j : H.TOm →+* H.TCp) (L : IntermediateField ℚ H.TOm),
  FiniteDimensional ℚ L → ∀ (c : ℕ → H.TOm × H.TOm), Function.Injective c →
  (∀ i, c i ∈ H.testPtsIn L) → ∀ X : H.TCp × H.TCp,
  Tendsto (fun i => (j (c i).1, j (c i).2)) atTop (𝓝 X) → ∀ e : ℕ,
  (∀ k : ℕ, ∀ᶠ i in atTop, ∃ y : B.Pic H.TOm T.F,
    (∀ σ : H.TOm ≃ₐ[ℚ] H.TOm, (∀ z ∈ L, σ z = z) → T.act σ y = y) ∧
    19 ^ e • T.D.κ (c i) = 19 ^ k • y) →
  ∃ c' ∈ H.testPts H.TOm, (j c'.1, j c'.2) = X ∧ ∃ n : ℕ, 1 ≤ n ∧ n • T.D.κ c' = 0

end K
end PadicSections

end
