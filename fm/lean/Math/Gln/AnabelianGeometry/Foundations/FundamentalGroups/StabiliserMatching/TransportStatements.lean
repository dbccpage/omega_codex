import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace TransportStatements

open B FrattiniFrame CurveSequenceStatements

def PlaceStabilizerInjective₂ : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    TowerRestriction.TowerRestrictionHypotheses k L A l → ∀ W W' : fullTowerPlace k L A l, twStab W = twStab W' → W = W'

def TowerMapsIntoTower : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l n : ℕ)
    (S : Fin n → HPlace k L) (S' : Fin n → HPlace k' L')
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l) (thL : L ≃+* L'),
    TowerRestriction.TowerRestrictionHypotheses k L A l → TowerRestriction.TowerRestrictionHypotheses k' L' A' l → isEquivariantTowerIso al th →
    (∀ x, th (algebraMap L _ x) = algebraMap L' _ (thL x)) →
    (∀ c (x : L), x ∈ (S c).1 ↔ thL x ∈ (S' c).1) →
    ∀ y : maximalProLExtension k L A l, (y : A) ∈ twT k L A l (Set.range S) →
      ((th y : maximalProLExtension k' L' A' l) : A') ∈ twT k' L' A' l (Set.range S')

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

def KummerDescription : Prop :=
  ∀ (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L), NewSeq c z → Covers c z →
    ∃ N, 1 ≤ N ∧ ∃ t : c.L, IsUnif (z 0) t ∧
      ∃ y : twT c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N)),
        y ^ (l ^ b) = algebraMap c.L _ t ∧
        (∀ g ∈ frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N))) l (max N m), g y = y) ∧
        ∃ W : towerPlace c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N)),
          W.1.comap (algebraMap c.L _) = (z 0).1 ∧ ∃ si, IsCanonicalGeneratorAtLevel l b c.ze W si

end TransportStatements
end G
end PadicSections
