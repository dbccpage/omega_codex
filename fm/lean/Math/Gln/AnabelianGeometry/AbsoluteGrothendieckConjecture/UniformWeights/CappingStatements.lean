import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Statement02

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsCuspFilling {H0 : Subgroup (padicInertiaSubgroup p)} {F E : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
    [TopologicalSpace E] (ρ : H0 →* MulAut F) (ρ' : H0 →* MulAut E) {n : ℕ} (x : Fin n → F) (π : F →* E) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ (∀ (σ : H0) (z : F), π (ρ σ z) = ρ' σ (π z)) ∧
    ∀ z : F, π z = 1 ↔ z ∈ (Subgroup.normalClosure (Set.range x)).topologicalClosure

def CappedQuotientExists : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    2 ≤ g → ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
    (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (ρ' : H0 →* MulAut E) (π : F →* E) (a b : Fin g → (⊤ : Subgroup E)),
      IsCuspFilling p ρ ρ' x π ∧ GalHypS p H0 E ρ' ∧ SurfSys p ⊤ g a b ∧ InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ' a b
def CappedGroupUniformWeights : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (ρ' : H0 →* MulAut E) (π : F →* E) (a b : Fin g → (⊤ : Subgroup E)), IsCuspFilling p ρ ρ' x π → GalHypS p H0 E ρ' →
    SurfSys p ⊤ g a b → InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ' a b → ∃ s : ℤ → ℕ, SenWeightsSurfaceGroups.Unif p ρ' s
def HodgeTateJetsPassToQuotients : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (ρ' : H0 →* MulAut E) (π : F →* E), IsOpen (H0 : Set (padicInertiaSubgroup p)) → isJointlyContinuousAction p H0 F ρ → Continuous π →
    Function.Surjective π → (∀ (σ : H0) (z : F), π (ρ σ z) = ρ' σ (π z)) → AugmentationJetsHodgeTate p ρ → AugmentationJetsHodgeTate p ρ'
def HodgeTateJetsPassToOpenSubgroups : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (V : Subgroup F) (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (ρ1 : H1 →* MulAut V), IsOpen (V : Set F) →
    IsOpen (H1 : Set (padicInertiaSubgroup p)) → isJointlyContinuousAction p H0 F ρ →
    (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h σ.2⟩ v) → AugmentationJetsHodgeTate p ρ → AugmentationJetsHodgeTate p ρ1
def CappingFromHodgeTateJets : Prop := CappedQuotientExists p → CappedGroupUniformWeights p → HodgeTateJetsPassToQuotients p → HodgeTateJetsPassToOpenSubgroups p → CappingOfWeightCondition p

end
end AbsoluteGrothendieck.UniformWeights
