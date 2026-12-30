import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.SelfMapMatrix

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B FrattiniFrame

def TowerBasicProperties : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S →
    IsTopologicallyFG₃ (towerGaloisGroup₂ C.k C.L C.A l S) ∧ (∀ m, IsOpen (frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m : Set (towerGaloisGroup₂ C.k C.L C.A l S))) ∧
    (⨅ m, frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m) = ⊥ ∧
    (∀ S₁, S ⊆ S₁ → ∃ r : towerGaloisGroup₂ C.k C.L C.A l S₁ →* towerGaloisGroup₂ C.k C.L C.A l S, Continuous r ∧ Function.Surjective r ∧
      ∀ σ₁ σ, IsRes l σ₁ σ ↔ σ = r σ₁) ∧
    ∀ Q ph, twFrob (l := l) (S := S) Q ph →
      (∃ α : MulAut (towerGaloisGroup₂ C.k C.L C.A l S), Continuous α ∧ ∀ g g', twIsConj ph g g' ↔ g' = α g) ∧
      (∀ y : HPlace C.k C.L, ∃ s : ℕ, 1 ≤ s ∧ CurveTraceFormula.phFix ((ph : RingAut _) ^ s) y) ∧
      ∀ ph' : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S,
        (∀ a : C.L, ph' (algebraMap _ _ a) = ph (algebraMap _ _ a)) →
        ∃ δ : towerGaloisGroup₂ C.k C.L C.A l S, ph' = ph.trans δ.toRingEquiv

def WitnessBasicProperties : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (G E : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* G)
    (c : Fin n → π.ker) (C : Cv l) S lab Q al ph e, FrobeniusMarkingWitness π c C S lab Q al ph e →
    (∀ s : ℕ, 1 ≤ s → FrobeniusMarkingWitness π c C S lab (Q ^ s) al ((ph : RingAut _) ^ s) (e ^ s)) ∧
    (∀ δ : towerGaloisGroup₂ C.k C.L C.A l S, FrobeniusMarkingWitness π c C S lab Q al (ph.trans δ.toRingEquiv) ((al δ : E) * e)) ∧
    (∀ i, ∃ f : π.ker, ∀ x, x ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i ↔ f⁻¹ * MulAut.conjNormal e x * f ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i) ∧
    ∀ (G' E' : Type) [Group G'] [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] (π' : E' →* G')
      (c' : Fin n → π'.ker) (be : π.ker ≃ₜ* π'.ker) (e' : E'),
      (∀ i, ∃ f : π'.ker, (GenusZeroNumberField.KernelMarkedClosure π.ker c i).map be.toMulEquiv.toMonoidHom = MulAut.conj f • GenusZeroNumberField.KernelMarkedClosure π'.ker c' i) →
      (∀ x y : π.ker, (y : E) = e * x * e⁻¹ → (be y : E') = e' * be x * e'⁻¹) → FrobeniusMarkingWitness π' c' C S lab Q (al.trans be) ph e'

def AtomTraceFunctionsOfParts : Prop := PadicFunctionSubalgebraStatement → UniformSubgroupForRepresentations → SymmetrisedMonomialFibreSum → EulerTraceTransport → AtomTraceFunctions
end MultiplicityOne₂
open MultiplicityOne₂

def LevelLefschetzOfParts : Prop := TowerBasicProperties → UniformSubgroupForRepresentations → EulerTraceTransport → AuxiliaryStatementTwentyOne → LevelLefschetz
def GameZeroOfParts : Prop := TowerBasicProperties → WitnessBasicProperties → CharacterIndependence₂ → EulerTraceTransport → AtomTraceFunctions → AuxiliaryStatementTwenty → SameTupleData → TowerGame 0

def GameStepOfTowerWitness : Prop := TowerBasicProperties → WitnessBasicProperties → TowerGameStep

def M1TopOf : Prop := TowerBasicProperties → WitnessBasicProperties → MultiplicityOneOfParts

end G
end PadicSections
