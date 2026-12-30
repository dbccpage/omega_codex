import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.SectionByLifts
import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.FiniteLayer

namespace PadicSections
namespace G
namespace Sa

open B HR AffineCurveCorrespondences PuncturedLineSections Classical

noncomputable section

section
variable {K : Type} [Field K] (p : ℕ)
def IsTwoPowerDegreeConstant (v : HE.Cl K) : Prop := ∃ e : ℕ, v ^ p ^ 2 ^ e = v
def VanishesLessThanConstants {T : Type} [Field T] (c : HE.Cl K →+* T) (m : ValuationSubring T) (f : T) : Prop := m.valuation f < 1 ∧ ∀ (x : HE.Cl K) (j : ℕ), m.valuation (c x) < 1 → m.valuation (c x) < m.valuation f ^ j
end
def HSa (R : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (a : Fin n → Option (HE.Cl K)) (_ : Fin n → ℕ) (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (_ : L)
    (_ : HE.GK K →* RingAut (twT (HE.Cl K) L A 2 ∅)) (_ : HE.Cl K →+* twT (HE.Cl K) L A 2 ∅), Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime], 512 ∣ p - 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], IsFunField ka K → ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (o : Fin n → ℕ), 3 ≤ n → PtNorm a → IsNonisotrivial p a →
  (∀ i, ∃ e ≥ 1, o i = 2 ^ e) → (2 : ℚ) < ∑ i, (1 - 1 / (o i : ℚ)) → ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] [IsAlgClosure L A] (t : L) (j : L →+* MarkedLineTower 2 a), OCv 2 a o t j ∅ →
  ∀ (s : HE.GK K →* RingAut (twT (HE.Cl K) L A 2 ∅)) (c : HE.Cl K →+* twT (HE.Cl K) L A 2 ∅), c = (algebraMap L _).comp (algebraMap (HE.Cl K) L) → (∀ y, IsOpen {g : HE.GK K | s g y = y}) →
  (∀ g x, s g (c x) = c (g x)) → R p K n a o L A t s c
def HasGoodPlaceWithFixedPoint (p : ℕ) {K T : Type} [Field K] [Field T] {n : ℕ} (a : Fin n → Option (HE.Cl K)) (s : HE.GK K →* RingAut T) (c : HE.Cl K →+* T) (t : T) (m : ValuationSubring T) : Prop := PointsDistinctAtPlace a (m.comap c) ∧
  (∃ F d, HE.Fr p F (m.comap c) d ∧ ∀ f, s F f ∈ m ↔ f ∈ m) ∧ (∀ x ∈ FiniteMarkedPoints a, ∃ v, IsTwoPowerDegreeConstant p v ∧ m.valuation (c (x - v)) < 1) ∧ (VanishesLessThanConstants c m t⁻¹ ∨ ∃ v, IsTwoPowerDegreeConstant p v ∧ VanishesLessThanConstants c m (t - c v))
def UniqueFixedTowerPlace : Prop := HSa fun p _ K _ _ n a o L A _ _ _ _ t s c => ∃! W : towerPlace (HE.Cl K) L A 2 ∅, ∀ g y, s g y ∈ W.1 ↔ y ∈ W.1
def UniqueTowerPlaceOfGoodPlace : Prop := HSa fun p _ K _ _ n a o L A _ _ _ _ t s c => (∃ m, HasGoodPlaceWithFixedPoint p a s c (algebraMap L _ t) m) → ∃! W : towerPlace (HE.Cl K) L A 2 ∅, ∀ g y, s g y ∈ W.1 ↔ y ∈ W.1

end

end Sa
end G
end PadicSections
