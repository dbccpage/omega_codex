import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def ClosedRk1F (E : Type u) [Field E] (O : ValuationSubring E) : Prop :=
  ClosedRk1 E O ∧ ∃ p : ℕ, p.Prime ∧ ((p : IsLocalRing.ResidueField O) = 0) ∧
    ∀ y : IsLocalRing.ResidueField O, ∃ n : ℕ, 0 < n ∧ y ^ p ^ n = y

theorem closedRk1_of_closedRk1F {E : Type u} [Field E] {O : ValuationSubring E} (h : ClosedRk1F E O) :
    ClosedRk1 E O :=
  h.1

def Api_RedPlace7 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1F E O →
    PerfectField (IsLocalRing.ResidueField O) → ∀ G : GoodRed E O F Fb, G.NoDefect → G.DegreeOnePlaceReductionUnique



def Api_TorsInj7 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1F E O →
    PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (N : ℕ), (N : IsLocalRing.ResidueField O) ≠ 0 →
    ∀ x ∈ Pic0Tors E F N, G.pic0Red2 h hd hp x = 0 → x = 0



def Api_TorsSurj7 : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1F E O →
    PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (N : ℕ), (N : IsLocalRing.ResidueField O) ≠ 0 →
    ∀ y ∈ Pic0Tors (IsLocalRing.ResidueField O) Fb N,
      ∃ x ∈ Pic0Tors E F N, G.pic0Red2 h hd hp x = y



end V
end PadicSections
