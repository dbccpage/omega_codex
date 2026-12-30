import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models

noncomputable section

namespace PadicSections
namespace G
namespace ModelIsomorphismExtension

open B UltralimitFunctionField

def ExtensionOverModel : Prop :=
  ∀ (k1 KK L1 Sf A1 As : Type) [Field k1] [Field KK] [Field L1] [Field Sf] [Field A1] [Field As]
    [Algebra k1 KK] [Algebra k1 L1] [Algebra KK Sf] [Algebra L1 Sf] [Algebra k1 Sf]
    [IsScalarTower k1 KK Sf] [IsScalarTower k1 L1 Sf] [Algebra L1 A1] [Algebra Sf As]
    (k1' KK' L1' Sf' A1' As' : Type) [Field k1'] [Field KK'] [Field L1'] [Field Sf'] [Field A1']
    [Field As'] [Algebra k1' KK'] [Algebra k1' L1'] [Algebra KK' Sf'] [Algebra L1' Sf']
    [Algebra k1' Sf'] [IsScalarTower k1' KK' Sf'] [IsScalarTower k1' L1' Sf'] [Algebra L1' A1']
    [Algebra Sf' As'],
    IsModel k1 KK L1 Sf → IsModel k1' KK' L1' Sf' →
    IsAlgClosed A1 → Algebra.IsAlgebraic L1 A1 → IsAlgClosed A1' → Algebra.IsAlgebraic L1' A1' →
    IsAlgClosed As → Algebra.IsAlgebraic Sf As → IsAlgClosed As' → Algebra.IsAlgebraic Sf' As' →
    ∀ (jA : A1 →+* As) (jA' : A1' →+* As'),
    (∀ x : L1, jA (algebraMap L1 A1 x) = algebraMap Sf As (algebraMap L1 Sf x)) →
    (∀ x : L1', jA' (algebraMap L1' A1' x) = algebraMap Sf' As' (algebraMap L1' Sf' x)) →
    ∀ (thL1 : L1 ≃+* L1') (thL : Sf ≃+* Sf') (th1 : A1 ≃+* A1'),
    (∀ x, thL (algebraMap L1 Sf x) = algebraMap L1' Sf' (thL1 x)) →
    (∀ x, th1 (algebraMap L1 A1 x) = algebraMap L1' A1' (thL1 x)) →
    ∃ th : As ≃+* As', (∀ x, th (algebraMap Sf As x) = algebraMap Sf' As' (thL x)) ∧
      ∀ y, th (jA y) = jA' (th1 y)

end ModelIsomorphismExtension
end G
end PadicSections
