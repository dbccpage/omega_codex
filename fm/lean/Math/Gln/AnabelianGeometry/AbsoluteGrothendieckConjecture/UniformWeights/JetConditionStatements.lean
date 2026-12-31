import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MetabelianJets

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev ActionCondition₂ : Type 1 := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F],
  (H0 →* MulAut F) → Prop
abbrev cJ : ActionCondition₂ p := fun _ _ _ _ _ ρ => AugmentationJetsHodgeTate p ρ
abbrev cM : ActionCondition₂ p := fun _ _ _ _ _ ρ => HasHodgeTateMetabelianJets p ρ
abbrev c0 : ActionCondition₂ p := fun _ _ _ _ _ ρ => J0 p ρ

def TheoremUnderCondition (J : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ a b s →
    J H0 F ρ → NoNeg p ρ
def WcP (J : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ a b s →
    J H0 F ρ → OnlyWeightsZeroOne p ρ
def CappingForCondition (J : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → J H0 F ρ → OnlyWeightsZeroOne p ρ
def AllP (J : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    J H0 F ρ → OnlyWeightsZeroOne p ρ
def L1P (J : ActionCondition₂ p) : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (c0 : Fin n),
    MarkedGaloisHypotheses p H0 F ρ α β x → J H0 F ρ → L0.Ext p ρ1 ρ x → MagnusFoxCusps.AtCusp p ρ (x c0) → 2 ≤ n → L0.NoStableNoncuspidalProcyclic p ρ1 x →
    L1.IsCurve1 p ρ1 x g
def IffW (J : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ c : Fin n, MagnusFoxCusps.AtCusp p ρ (x c) → (J H0 F ρ ↔ OnlyWeightsZeroOne p ρ)
def LocalTheoremEquivalence₂ (J : ActionCondition₂ p) : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (c0 : Fin n),
    ProP p F → MarkSys p α β x → L0.Ext p ρ1 ρ x → MagnusFoxCusps.AtCusp p ρ (x c0) → 2 ≤ n → L0.NoStableNoncuspidalProcyclic p ρ1 x →
    ((openSubgroupHomologyHodgeTate p H0 F ρ ∧ J H0 F ρ) ↔ L1.IsCurve1 p ρ1 x g)
def ConditionPassesToQuotients (J : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (ρ' : H0 →* MulAut E) (π : F →* E), IsOpen (H0 : Set (padicInertiaSubgroup p)) → isJointlyContinuousAction p H0 F ρ → Continuous π →
    Function.Surjective π → (∀ (σ : H0) (z : F), π (ρ σ z) = ρ' σ (π z)) → J H0 F ρ → J H0 E ρ'
def PassesToOpenSubgroups₂ (J : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (V : Subgroup F) (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (ρ1 : H1 →* MulAut V), IsOpen (V : Set F) →
    IsOpen (H1 : Set (padicInertiaSubgroup p)) → isJointlyContinuousAction p H0 F ρ →
    (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h σ.2⟩ v) → J H0 F ρ → J H1 V ρ1
def TwP (J : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (ρ' : H0 →* MulAut F)
    (f : H0 → F), GalHyp p H0 F ρ → Continuous f → (∀ σ τ : H0, f (σ * τ) = f σ * ρ σ (f τ)) →
    (∀ (σ : H0) (z : F), ρ' σ z = f σ * ρ σ z * (f σ)⁻¹) → J H0 F ρ → J H0 F ρ'
def ConditionPassesToClosedSubgroups (J : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (D : Subgroup F) (ρ1 : H0 →* MulAut D), GalHyp p H0 F ρ → IsClosed (D : Set F) → IsFreeProP p (⊤ : Subgroup D) →
    (∀ (σ : H0) (v : D), ((ρ1 σ v : D) : F) = ρ σ v) → J H0 F ρ → J H0 D ρ1
def ConditionImplies (J J' : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    IsOpen (H0 : Set (padicInertiaSubgroup p)) → isJointlyContinuousAction p H0 F ρ → J H0 F ρ → J' H0 F ρ

def Crd_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F)
    (V : Subgroup F), IsOpen (H0 : Set (padicInertiaSubgroup p)) → FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) →
    ∃ (m : ℕ) (φ : Fin m → V → ℂ_[p]) (w : Fin m → ℤ) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      H ≤ H0 ∧ (∀ i : Fin m, w i ≠ 0 ∧ isCyclotomicEigenHom p ρ V H (w i) (φ i)) ∧
      (∀ P : MvPolynomial (Fin m) ℂ_[p], (∀ v : V, MvPolynomial.eval (fun i : Fin m => φ i v) P = 0) → P = 0) ∧
      ∀ g : V → ℂ_[p], g ∈ NonzeroWeightPolynomials p ρ V ↔
        ∃ P : MvPolynomial (Fin m) ℂ_[p], g = fun v : V => MvPolynomial.eval (fun i : Fin m => φ i v) P

end
end AbsoluteGrothendieck.UniformWeights
