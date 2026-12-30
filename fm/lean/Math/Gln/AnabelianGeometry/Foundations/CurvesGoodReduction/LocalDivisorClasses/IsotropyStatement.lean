import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def DlogVanishesModQSeparating {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F]
    [Algebra E F] {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (F0 : Type u) [Field F0] [Algebra F0 F] (q : ℕ) (f : F) : Prop :=
  ∃ u ∈ G.A, u ∈ Set.range (algebraMap F0 F) ∧
    KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red u) ≠ 0 ∧
    ∃ hh ∈ G.A, f⁻¹ • KaehlerDifferential.D E F f = ((q : F) * hh) • KaehlerDifferential.D E F u

def LogDerivPairingIsotropicRankOne : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ (E : Type u) [Field E] [IsAlgClosed E] [CharZero E]
    (O : ValuationSubring E), OComplete2 O → O.valuation (q : E) < 1 →
    ∀ (F : Type u) [Field F] [Algebra E F] (Fb : Type u) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed E O F Fb), G.NoDefect →
    ∀ (E0 F0 : Type u) [Field E0] [Field F0] [Algebra E0 E] [Algebra E0 F0] [Algebra F0 F]
      [Algebra E0 F] [IsScalarTower E0 E F] [IsScalarTower E0 F0 F],
    IsFunField E0 F0 →
    IntermediateField.adjoin E (Set.range (algebraMap F0 F)) = ⊤ →
    (∀ s : Finset F0, LinearIndependent E0 (fun x : s => (x : F0)) →
      LinearIndependent E (fun x : s => algebraMap F0 F x)) →
    IsDiscreteValuationRing (O.comap (algebraMap E0 E)) →
    PerfectField (IsLocalRing.ResidueField (O.comap (algebraMap E0 E))) →
    (∀ a : F0, ∃ c : E0, G.A.valuation (algebraMap F0 F a) = G.A.valuation (algebraMap E0 F c)) →
    ∀ (f f' : F) (D D' : HDiv E F),
    f ∈ Set.range (algebraMap F0 F) → f' ∈ Set.range (algebraMap F0 F) →
    f ≠ 0 → f' ≠ 0 → IsDivOf E F f (q • D) → IsDivOf E F f' (q • D') →
    DlogVanishesModQSeparating G F0 q f → DlogVanishesModQSeparating G F0 q f' → Disjoint D.support D'.support →
    ∀ c c' : HPlace E F → E, (∀ P ∈ D'.support, IsFunctionValueAtPlace P f (c P)) →
      (∀ P ∈ D.support, IsFunctionValueAtPlace P f' (c' P)) →
      ∏ P ∈ D'.support, c P ^ D' P = ∏ P ∈ D.support, c' P ^ D P

end V
end PadicSections
