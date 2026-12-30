import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

namespace PadicSections
namespace G
namespace Kal
open B MultiplicityOne₂ FrattiniFrame

def FilledLayerInTower : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S → ∀ H : Subgroup (towerGaloisGroup₂ C.k C.L C.A l S), IsOpen (H : Set (towerGaloisGroup₂ C.k C.L C.A l S)) →
  ∃ (C₁ : Cv l) (j : C.L →+* C₁.L) (ι : twT C₁.k C₁.L C₁.A l ∅ →+* twT C.k C.L C.A l S) (r : H →* towerGaloisGroup₂ C₁.k C₁.L C₁.A l ∅),
    Continuous r ∧ Function.Surjective r ∧ (∀ s y, ι (r s y) = (s : towerGaloisGroup₂ C.k C.L C.A l S) (ι y)) ∧ (∀ x, ι (algebraMap _ _ (j x)) = algebraMap _ _ x) ∧
    (∀ s, r s = 1 ↔ (s : towerGaloisGroup₂ C.k C.L C.A l S) ∈ (Subgroup.closure {x | x ∈ H ∧ ∃ y ∈ S, ∃ W, CurveTraceFormula.lies W y ∧ x ∈ twStab W}).topologicalClosure) ∧
    (∀ W : towerPlace C.k C.L C.A l S, ∃ W₁ : towerPlace C₁.k C₁.L C₁.A l ∅, W₁.1 = W.1.comap ι) ∧
    ((∃ a b : towerGaloisGroup₂ C₁.k C₁.L C₁.A l ∅, a * b ≠ b * a) ↔ twHypS (∅ : Set (HPlace C₁.k C₁.L))) ∧
    ∀ Q ph, twFrob Q ph → (∀ s s', twIsConj ph s s' → (s ∈ H ↔ s' ∈ H)) → ∃ ph₁, twFrob Q ph₁ ∧ ∀ y, ι (ph₁ y) = ph (ι y)
def FrobeniusStablePlacesOverOnePoint : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (p : ℕ) (ph : twT C.k C.L C.A l ∅ ≃+* twT C.k C.L C.A l ∅), twHypS (∅ : Set (HPlace C.k C.L)) →
  p.Prime → twFrob p ph → (∀ s s', twIsConj ph s s' → s⁻¹ * s' ∈ frattiniSeries₂ _ l 3) → ∀ W W' y y', CurveTraceFormula.lies W y → CurveTraceFormula.lies W' y' →
    CurveTraceFormula.keeps ph 1 W → CurveTraceFormula.keeps ph 1 W' → y = y'
def TowerMapFrobeniusLimitFactorization : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (p : ℕ) (ph : RingAut (twT C.k C.L C.A l S)), twHypS S → p.Prime → twFrob p ph →
  ∀ si : C.k ≃+* C.k, ∃ (ps : RingAut (twT C.k C.L C.A l S)) (th : C.L ≃+* C.L), (∀ y, ps (algebraMap _ _ y) = algebraMap _ _ (th y)) ∧
    (∀ a, th (algebraMap _ _ a) = algebraMap _ _ (si a)) ∧ ∀ X : Finset (twT C.k C.L C.A l S), ∃ m : ℕ, ∀ y ∈ X, ps y = (ph ^ m) y ∧ ps⁻¹ y = (ph ^ m)⁻¹ y

end Kal
end G
end PadicSections
