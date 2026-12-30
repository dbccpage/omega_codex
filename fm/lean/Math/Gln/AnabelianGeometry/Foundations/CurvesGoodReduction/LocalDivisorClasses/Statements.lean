import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def IsFunctionValueAtPlace {K F : Type u} [Field K] [Field F] [Algebra K F] (P : HPlace K F) (f : F)
    (c : K) : Prop :=
  P.1.valuation (f - algebraMap K F c) < 1

def ReductionKernelByPoints : Prop :=
  ∀ (E : Type u) [Field E] [IsAlgClosed E] (O : ValuationSubring E) (F : Type u) [Field F]
    [Algebra E F] (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (g : ℕ), G.genus = g → ∀ (Q : Fin g → HPlace E F) (Qb : Fin g → HPlace (IsLocalRing.ResidueField O) Fb),
    (∀ a, G.RedAt (Q a) (Qb a)) → Function.Injective Qb →
    Module.finrank (IsLocalRing.ResidueField O)
      (LSp (K := IsLocalRing.ResidueField O) (F := Fb) (∑ a, Finsupp.single (Qb a) 1)) = 1 →
    ∀ x : PicardZero E F, G.pic0Red2 h hd hp x = 0 →
      (∃ R : Fin g → HPlace E F, (∀ a, G.RedAt (R a) (Qb a)) ∧
        ∃ hD : (∑ a, Finsupp.single (R a) (1 : ℤ) - ∑ a, Finsupp.single (Q a) 1) ∈ DegreeZeroDivisors E F,
          (QuotientAddGroup.mk ⟨_, hD⟩ : PicardZero E F) = x) ∧
      ∀ R R' : Fin g → HPlace E F, (∀ a, G.RedAt (R a) (Qb a)) → (∀ a, G.RedAt (R' a) (Qb a)) →
        ∀ (hD : (∑ a, Finsupp.single (R a) (1 : ℤ) - ∑ a, Finsupp.single (Q a) 1) ∈ DegreeZeroDivisors E F)
          (hD' : (∑ a, Finsupp.single (R' a) (1 : ℤ) - ∑ a, Finsupp.single (Q a) 1) ∈ DegreeZeroDivisors E F),
          (QuotientAddGroup.mk ⟨_, hD⟩ : PicardZero E F) = QuotientAddGroup.mk ⟨_, hD'⟩ → R = R'

def ValueOnPrincipalIsPower : Prop :=
  ∀ (K F : Type u) [Field K] [Field F] [Algebra K F], IsFunField K F →
    ∀ (n : ℕ), 0 < n → ∀ (f k : F) (D Dk : HDiv K F), f ≠ 0 → k ≠ 0 →
    IsDivOf K F f (n • D) → IsDivOf K F k Dk → Disjoint Dk.support D.support →
    (∀ P ∈ Dk.support, P.deg = 1) → ∀ c : HPlace K F → K,
    (∀ P ∈ Dk.support, IsFunctionValueAtPlace P f (c P)) →
    ∃ w : K, w ≠ 0 ∧ ∏ P ∈ Dk.support, c P ^ Dk P = w ^ n

def DlogVanishesModQ {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F]
    [Algebra E F] {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (q : ℕ) (f : F) : Prop :=
  ∃ u ∈ G.A, KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red u) ≠ 0 ∧
    ∃ hh ∈ G.A, f⁻¹ • KaehlerDifferential.D E F f = ((q : F) * hh) • KaehlerDifferential.D E F u

def LogDerivTorsionPairingIsotropic : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ (E : Type u) [Field E] [IsAlgClosed E] [CharZero E]
    (O : ValuationSubring E), OComplete O → O.valuation (q : E) < 1 →
    ∀ (F : Type u) [Field F] [Algebra E F] (Fb : Type u) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed E O F Fb) (f f' : F) (D D' : HDiv E F),
    f ≠ 0 → f' ≠ 0 → IsDivOf E F f (q • D) → IsDivOf E F f' (q • D') →
    DlogVanishesModQ G q f → DlogVanishesModQ G q f' → Disjoint D.support D'.support →
    ∀ c c' : HPlace E F → E, (∀ P ∈ D'.support, IsFunctionValueAtPlace P f (c P)) →
      (∀ P ∈ D.support, IsFunctionValueAtPlace P f' (c' P)) →
      ∏ P ∈ D'.support, c P ^ D' P = ∏ P ∈ D.support, c' P ^ D P

end V
end PadicSections
