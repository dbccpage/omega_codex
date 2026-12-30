import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.InductiveStep

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

def OIn : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => (∀ (s : HE.GK K →* RingAut (MarkedLineTower l a)) S, IsPuncturedLineSection l a s → IsUnramifiedSectionOutside l a s S → OSc l a o (⇑s) S) ∧
  ((∀ i : Fin n, i.1 < 3 → o i = 0) → (∃ (i : Fin n) (w : HE.Cl K), o i = 0 ∧ a i = some w ∧ w ∉ HE.kSet (K := K) p) → OLv p l a o (tM l a))
def ORt : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => ∀ y : MarkedLineTower l a, CoordinateIsFunctionOf l a y → (∀ σ ∈ OrbifoldRelations l a o, σ y = y) → (∀ P : TowerPlaceOfMarkedLine l a, P.1.valuation y ≠ 1 →
    OCu l a o P ∨ (OOr l a o P ∧ ∀ σ ∈ twStab P, σ y = y) ∧ ∀ i, TowerPlaceLiesOverPoint l a (a i) P → l ∣ o i) → ∃ φ : MarkedLineTower l a, φ ^ l = y ∧ CoordinateIsFunctionOf l a φ ∧ ∀ σ ∈ OrbifoldRelations l a o, σ φ = φ
def OEx : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => IsNonisotrivial p a → (∃ i, o i = 0) → (∀ i, l ∣ o i) → ∃ y, OLv p l a o y
def LevelFreeSectionFixesPlace : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => Fxa a → IsNonisotrivial p a → (∃ i, o i = 0) → (∀ i, l ∣ o i) → ∀ s S, OSc l a o s S →
  ∃ P : TowerPlaceOfMarkedLine l a, ∀ g : HE.GK K, ∃ σ ∈ OrbifoldRelations l a o, ∀ z : MarkedLineTower l a, s g z ∈ P.1 ↔ σ z ∈ P.1
def OInOf : Prop := TowerGroupProperties → OIn
def BirationalSectionReduction : Prop := TowerGroupProperties → ORt
def OExOf : Prop := TowerGroupProperties → ORt → OEx
def LevelFreeSectionPlaceReduction : Prop := OEx → OrbifoldSectionFixesPlace → LevelFreeSectionFixesPlace

end

end PuncturedLineSections
end G
end PadicSections
