import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

def CtxAtEveryPrime : Prop := (2 ≤ p ∧ IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ ProP p F ∧ IsFreeProP p (⊤ : Subgroup F) ∧
    isJointlyContinuousAction p H0 F ρ ∧ G1c p ρ) ∧ WeightsZeroOne p ρ ∧ ∀ V : Subgroup F, IsOpen (V : Set F) →
  ProP p V ∧ ∃ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]),
    IsFreeProPBasis p ⊤ R b ∧ IsMagnusSeries₂ p b μ

end

def CompletedGroupAlgebraCoordinatesAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ (V : Subgroup F) [V.Normal] [Fintype (F ⧸ V)] [DecidableEq (F ⧸ V)], IsOpen (V : Set F) →
    ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPBasis p ⊤ R b → IsMagnusSeries₂ p b μ →
    ∀ j : ℕ, ∃ (ν : F → (F ⧸ V) × W0 R j → ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (B : padicInertiaSubgroup p → Matrix _ _ ℤ_[p]),
      (∀ (v : V) (q q' : F ⧸ V) w, ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0) ∧
      H ≤ H0 ∧ Dat p (ac p ρ) H ν B ∧ (∀ d, co p d ν ∈ Pol p V (j + 1)) ∧
      ∀ f ∈ Pol p V (j + 1), ∃ d, f = co p d ν ∧ ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ i, ‖d i‖ ≤ C

def PolyDifferenceFiniteDimAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ,
      (∀ f ∈ Pol p V j, f ∈ Fn p (ac p ρ) ∧ T f ∈ Pol p V j ∧ (f 1 = 0 → T f 1 = 0)) ∧
      ∃ S : Submodule ℂ_[p] (F → ℂ_[p]), FiniteDimensional ℂ_[p] S ∧ (S : Set (F → ℂ_[p])) = Pol p V j

def FrameExistsAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∃ (H : Subgroup (padicInertiaSubgroup p)) (R : ℕ) (x : Fin R → V → ℂ_[p]) (w : Fin R → ℕ), Frame p ρ V H x w

def BidegreeSpanBasicFactsAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) →
      (∀ D : Set (ℕ × ℕ), D.Finite → FiniteDimensional ℂ_[p] (BidegreeSpan p ρ V D)) ∧
      (∀ D, ∀ h ∈ BidegreeSpan p ρ V D, Continuous h) ∧
      (∀ D D', BidegreeSpan p ρ V D ⊓ BidegreeSpan p ρ V D' = BidegreeSpan p ρ V (D ∩ D')) ∧
      (∀ D, IsLowerSet D → ∀ h ∈ BidegreeSpan p ρ V D, ∀ u : V, (fun v => h (v * u)) ∈ BidegreeSpan p ρ V D) ∧
      (∀ d, ∀ h ∈ Mon p ρ V d, ∀ u : V, (fun v => h (v * u) - h v) ∈ BidegreeSpan p ρ V {d' | d' < d}) ∧
      (∀ (N : Subgroup F) (hN : N ≤ V) d, ∀ h ∈ Mon p ρ V d, (fun v : N => h ⟨v, hN v.2⟩) ∈ Mon p ρ N d) ∧
      (∀ j, ∀ h ∈ BidegreeSpan p ρ V (TotalDegreeBelow j), ∀ l : List V, l.length = j → dif l h = 0) ∧
      (∀ j, ∀ h ∈ BidegreeSpan p ρ V (TotalDegreeBelow j), ∀ q, xt p V q h ∈ Pol p V j) ∧
      (∀ j, CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j) ⊆ Pol p V (j + 1)) ∧
      ∀ D, ∃ S : Submodule ℂ_[p] (F → ℂ_[p]), (S : Set (F → ℂ_[p])) = CuspQuotientBidegreeFunctionals p ρ V D

def GaloisActionStepAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ D, ∀ σ ∈ H, ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V D, (fun y => σ⁻¹ • f (ac p ρ σ y)) ∈ CuspQuotientBidegreeFunctionals p ρ V D

def DirectionalLeibnizRuleAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∃ (R : ℕ) (w : Fin R → ℕ) (L : Fin R → Module.End ℂ_[p] (F → ℂ_[p])), (∀ i, w i ≤ 1) ∧
      (∀ D ⊆ TotalDegreeBelow j, ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V D, T f ∈ CuspQuotientBidegreeFunctionals p ρ V D ∧ ∀ i, L i f ∈ CuspQuotientBidegreeFunctionals p ρ V (auxiliaryTransform (w i) D)) ∧
      (∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j), ∀ i, L i (T f) = T (L i f) + (w i : ℂ_[p]) • L i f) ∧
      ∀ (A : Set ℕ) (D : Set (ℕ × ℕ)), ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j),
        (∀ i, w i ∈ A → L i f ∈ CuspQuotientBidegreeFunctionals p ρ V (auxiliaryTransform (w i) D)) →
        (∀ d ∈ TotalDegreeBelow j, (0 ∈ A → d.1 = 0) → (1 ∈ A → d.2 = 0) → d ∈ D) → f ∈ CuspQuotientBidegreeFunctionals p ρ V D

def InvarianceStepAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ e : F → ℂ_[p], (∀ v ∈ V, ∀ y, e (v * y) = e y) → T e = 0

def AugmentationQuotientBoundAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R0 : ℕ)
    (b0 : Fin R0 → (⊤ : Subgroup F)) (V : Subgroup F) (j : ℕ), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b0 → V.Normal → IsOpen (V : Set F) →
    ∃ c : ℝ, ∀ (k : ℕ) (M : Subgroup F) [M.Normal] [Fintype (F ⧸ M)] [DecidableEq (F ⧸ M)], IsOpen (M : Set F) →
      M ≤ V → (∀ u ∈ V, ∀ v ∈ V, u * v * u⁻¹ * v⁻¹ ∈ M) → (∀ v ∈ V, v ^ p ^ k ∈ M) →
      ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup M)) (μ : M → List (Fin R) → ℤ_[p]) (ν : F → (F ⧸ M) × W0 R j → ℤ_[p]),
      IsFreeProPBasis p ⊤ R b → IsMagnusSeries₂ p b μ →
      (∀ (v : M) (q q' : F ⧸ M) w, ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0) →
      ∀ (H : Subgroup (padicInertiaSubgroup p)) B Θ, IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
        (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ y i, ν (ρ σ y) i = ∑ i', B (σ : padicInertiaSubgroup p) i i' * ν y i') →
        isContinuousPadicRep p H B → isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ → ∀ i i', ‖Θ i i'‖ ≤ (p : ℝ) ^ ((k : ℝ) + c)

def HomSmallOnLevelAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → KillsInterCuspSubgroup V φ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V), MemKerAbelianisationModPow p V k v → ‖φ v‖ ≤ C * (p : ℝ) ^ (-(k : ℝ))

end

end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
