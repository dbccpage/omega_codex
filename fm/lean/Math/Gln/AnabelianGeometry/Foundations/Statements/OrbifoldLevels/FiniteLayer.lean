import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.BirationalSections
import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.DivisibleElements

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

def OCv {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (o : Fin n → ℕ) {L : Type} [Field L] [Algebra (HE.Cl K) L] (t : L) (j : L →+* MarkedLineTower l a)
    (S : Set (HPlace (HE.Cl K) L)) : Prop := j t = tM l a ∧ (∀ x : HE.Cl K, j (algebraMap _ L x) = cM l a x) ∧ IsOpen {σ : MarkedLineGaloisGroup l a | ∀ x : L, σ (j x) = j x} ∧
  (∀ σ ∈ OrbifoldRelations l a o, ∀ x : L, σ (j x) = j x) ∧ (∀ P : TowerPlaceOfMarkedLine l a, OOr l a o P → ∀ σ ∈ twStab P, (∀ x : L, σ (j x) = j x) → σ ∈ OrbifoldRelations l a o) ∧
  ∀ V : HPlace (HE.Cl K) L, V ∈ S ↔ ∃ P : TowerPlaceOfMarkedLine l a, OCu l a o P ∧ P.1.comap j = V.1
def OTw : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] [IsAlgClosure L A] (t : L) (j : L →+* MarkedLineTower l a) S,
  OCv l a o t j S → ∃ ι : twT (HE.Cl K) L A l S →+* MarkedLineTower l a, (∀ x : L, ι (algebraMap L _ x) = j x) ∧ ∀ z, z ∈ ι.range ↔ ∀ σ ∈ OrbifoldRelations l a o, σ z = z
def CurveSectionFixesPlace : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => Fxa a → IsNonisotrivial p a → (∃ i, o i = 0) → (∀ i, l ∣ o i) →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] [IsAlgClosure L A] (t : L) (j : L →+* MarkedLineTower l a) S, OCv l a o t j S →
  ∀ (s : HE.GK K →* RingAut (twT (HE.Cl K) L A l S)) (S₀ : Set (ValuationSubring K)), (∀ y, IsOpen {g : HE.GK K | s g y = y}) →
    (∀ g, s g (algebraMap L _ t) = algebraMap L _ t ∧ ∀ x : HE.Cl K, s g (algebraMap L _ (algebraMap _ L x)) = algebraMap L _ (algebraMap _ L (g x))) → S₀.Finite →
    (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ → ∀ g, HE.InertAt g u → ∀ θ : RingAut (twT (HE.Cl K) L A l S), θ (algebraMap L _ t) = algebraMap L _ t →
      (∀ x : HE.Cl K, θ (algebraMap L _ (algebraMap _ L x)) = algebraMap L _ (algebraMap _ L x)) → s g * θ = θ * s g) →
    ∃ W : towerPlace (HE.Cl K) L A l S, ∀ g y, s g y ∈ W.1 ↔ y ∈ W.1
def OCy : Prop := ForallOrbifoldMarking fun p l _ _ K _ _ n a o => ∀ (m : Fin n → ℕ) (z : MarkedLineTower l a), z ^ l = ∏ i, MarkedPointLinearFactor l a i ^ m i → (∀ i, a i = none → o i = 0) → (∀ i, o i = 0 ∨ o i = l ∧ ¬ l ∣ m i) →
  IsOpen {σ : MarkedLineGaloisGroup l a | σ z = z} ∧ (∀ σ ∈ OrbifoldRelations l a o, σ z = z) ∧ ∀ P : TowerPlaceOfMarkedLine l a, OOr l a o P → ∀ σ ∈ twStab P, σ z = z → σ ∈ OrbifoldRelations l a o
def OTwOf : Prop := TowerGroupProperties → OTw
def CurveSectionPlaceReduction : Prop := TowerGroupProperties → OTw → LevelFreeSectionFixesPlace → CurveSectionFixesPlace
def OrbifoldFiniteLayerReduction : Prop := TowerGroupProperties → OCy


end

end PuncturedLineSections
end G
end PadicSections
