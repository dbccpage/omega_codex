import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.InvarianceStatement

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

class ClosedNormalSubgroupData (F : Type) [Group F] [TopologicalSpace F] where
  N : Subgroup F
  nrm : N.Normal
  cls : IsClosed (N : Set F)

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
def KillsInterCuspSubgroup {K : Type} [Zero K] (V : Subgroup F) (φ : V → K) : Prop := ∀ r : V, (r : F) ∈ (ClosedNormalSubgroupData.N : Subgroup F) → φ r = 0
def FactorsThroughCuspQuotient {K : Type} (f : F → K) : Prop := ∀ y : F, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), f (y * r) = f y
def WeightHomsKillingCusps (V : Subgroup F) (k : ℤ) : Set (V → ℂ_[p]) := {φ | φ ∈ AbsoluteGrothendieck.SenOperatorTraceBound.HomsOfWeight₂ p ρ V k ∧ KillsInterCuspSubgroup V φ}
def MemKerAbelianisationModPow (V : Subgroup F) (k : ℕ) (v : F) : Prop :=
  ∀ l : F → ℤ_[p], IsHom p V l → KillsInterCuspSubgroup V (fun u : V => l u) → (p : ℤ_[p]) ^ k ∣ l v
def G1c : Prop := ∀ U : Subgroup F, IsOpen (U : Set F) →
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H U ∧
    ∀ φ : U → ℂ_[p], isContinuousHomToCp p U φ → KillsInterCuspSubgroup U φ →
      ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ : Fin n → U → ℂ_[p]) (k : Fin n → ℤ),
        (∀ i : Fin n, isCyclotomicEigenHom p ρ U H (k i) (ψ i) ∧ KillsInterCuspSubgroup U (ψ i)) ∧ φ = fun u : U => ∑ i : Fin n, c i * ψ i u
def WeightsZeroOne : Prop := ∀ (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : V → ℂ_[p]), IsOpen (V : Set F) →
  IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → φ ≠ 0 → isCyclotomicEigenHom p ρ V H k φ → KillsInterCuspSubgroup V φ → k = 0 ∨ k = 1
def Ctx : Prop := (p ≠ 2 ∧ IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ ProP p F ∧ IsFreeProP p (⊤ : Subgroup F) ∧
    isJointlyContinuousAction p H0 F ρ ∧ G1c p ρ) ∧ WeightsZeroOne p ρ ∧ ∀ V : Subgroup F, IsOpen (V : Set F) →
  ProP p V ∧ ∃ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]),
    IsFreeProPBasis p ⊤ R b ∧ IsMagnusSeries₂ p b μ
def Mon (V : Subgroup F) (d : ℕ × ℕ) : Set (V → ℂ_[p]) :=
  {h | ∃ l0 l1 : List (V → ℂ_[p]), l0.length = d.1 ∧ l1.length = d.2 ∧ (∀ φ ∈ l0, φ ∈ WeightHomsKillingCusps p ρ V 0) ∧
    (∀ ψ ∈ l1, ψ ∈ WeightHomsKillingCusps p ρ V 1) ∧ h = l0.prod * l1.prod}
def BidegreeSpan (V : Subgroup F) (D : Set (ℕ × ℕ)) : Submodule ℂ_[p] (V → ℂ_[p]) :=
  Submodule.span ℂ_[p] {h | ∃ d ∈ D, h ∈ Mon p ρ V d}
def CuspQuotientBidegreeFunctionals (V : Subgroup F) (D : Set (ℕ × ℕ)) : Set (F → ℂ_[p]) :=
  {f | Continuous f ∧ f 1 = 0 ∧ ∀ y, dy p V f y ∈ BidegreeSpan p ρ V D}
def Frame (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ} (x : Fin R → V → ℂ_[p]) (w : Fin R → ℕ) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V ∧
  (∀ i, w i ≤ 1 ∧ isCyclotomicEigenHom p ρ V H (w i : ℤ) (x i)) ∧
  ((∀ i, KillsInterCuspSubgroup V (x i)) ∧ ∀ φ, isContinuousHomToCp p V φ → KillsInterCuspSubgroup V φ → φ ∈ Submodule.span ℂ_[p] (Set.range x)) ∧
  (∀ Φ : MvPolynomial (Fin R) ℂ_[p], (∀ v : V, MvPolynomial.eval (fun i => x i v) Φ = 0) → Φ = 0) ∧
  ∀ (D : Set (ℕ × ℕ)) (h : V → ℂ_[p]), h ∈ BidegreeSpan p ρ V D ↔ ∃ Φ : MvPolynomial (Fin R) ℂ_[p],
    (∀ s ∈ Φ.support, exponentBidegree w s ∈ D) ∧ ∀ v : V, h v = MvPolynomial.eval (fun i => x i v) Φ
end

def CompletedGroupAlgebraCoordinates : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ (V : Subgroup F) [V.Normal] [Fintype (F ⧸ V)] [DecidableEq (F ⧸ V)], IsOpen (V : Set F) →
    ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPBasis p ⊤ R b → IsMagnusSeries₂ p b μ →
    ∀ j : ℕ, ∃ (ν : F → (F ⧸ V) × W0 R j → ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (B : padicInertiaSubgroup p → Matrix _ _ ℤ_[p]),
      (∀ (v : V) (q q' : F ⧸ V) w, ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0) ∧
      H ≤ H0 ∧ Dat p (ac p ρ) H ν B ∧ (∀ d, co p d ν ∈ Pol p V (j + 1)) ∧
      ∀ f ∈ Pol p V (j + 1), ∃ d, f = co p d ν ∧ ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ i, ‖d i‖ ≤ C
def PolyDifferenceFiniteDim : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ,
      (∀ f ∈ Pol p V j, f ∈ Fn p (ac p ρ) ∧ T f ∈ Pol p V j ∧ (f 1 = 0 → T f 1 = 0)) ∧
      ∃ S : Submodule ℂ_[p] (F → ℂ_[p]), FiniteDimensional ℂ_[p] S ∧ (S : Set (F → ℂ_[p])) = Pol p V j
def FrameExists : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∃ (H : Subgroup (padicInertiaSubgroup p)) (R : ℕ) (x : Fin R → V → ℂ_[p]) (w : Fin R → ℕ), Frame p ρ V H x w
def BidegreeSpanBasicFacts : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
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
def GaloisActionStep : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ D, ∀ σ ∈ H, ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V D, (fun y => σ⁻¹ • f (ac p ρ σ y)) ∈ CuspQuotientBidegreeFunctionals p ρ V D
def FreeOnDifferentials : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)), IsFreeProPBasis p ⊤ R b →
    ∀ D : Set (ℕ × ℕ), D.Finite → IsLowerSet D →
      (∀ e : F → ℂ_[p], Continuous e → e 1 = 0 → (∀ r, dy p V e ((b r : V) : F) ∈ BidegreeSpan p ρ V D) →
        (∀ q : F ⧸ V, q.out ∉ V → dy p V e q.out ∈ BidegreeSpan p ρ V D) → e ∈ CuspQuotientBidegreeFunctionals p ρ V D) ∧
      ∀ (u : Fin R → V → ℂ_[p]) (u' : F ⧸ V → V → ℂ_[p]), (∀ r, u r ∈ BidegreeSpan p ρ V D) → (∀ q, u' q ∈ BidegreeSpan p ρ V D) →
        ∃ h ∈ CuspQuotientBidegreeFunctionals p ρ V D, (∀ r, dy p V h ((b r : V) : F) = u r) ∧
          (∀ q : F ⧸ V, q.out ∉ V → dy p V h q.out = u' q) ∧
          ∀ C : ℝ, 0 ≤ C → (∀ r v, ‖u r v‖ ≤ C) → (∀ q v, ‖u' q v‖ ≤ C) → ∀ y, ‖h y‖ ≤ C
def DirectionalLeibnizRule : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∃ (R : ℕ) (w : Fin R → ℕ) (L : Fin R → Module.End ℂ_[p] (F → ℂ_[p])), (∀ i, w i ≤ 1) ∧
      (∀ D ⊆ TotalDegreeBelow j, ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V D, T f ∈ CuspQuotientBidegreeFunctionals p ρ V D ∧ ∀ i, L i f ∈ CuspQuotientBidegreeFunctionals p ρ V (auxiliaryTransform (w i) D)) ∧
      (∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j), ∀ i, L i (T f) = T (L i f) + (w i : ℂ_[p]) • L i f) ∧
      ∀ (A : Set ℕ) (D : Set (ℕ × ℕ)), ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j),
        (∀ i, w i ∈ A → L i f ∈ CuspQuotientBidegreeFunctionals p ρ V (auxiliaryTransform (w i) D)) →
        (∀ d ∈ TotalDegreeBelow j, (0 ∈ A → d.1 = 0) → (1 ∈ A → d.2 = 0) → d ∈ D) → f ∈ CuspQuotientBidegreeFunctionals p ρ V D
def InvarianceStep : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ e : F → ℂ_[p], (∀ v ∈ V, ∀ y, e (v * y) = e y) → T e = 0
def AugmentationQuotientBound : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R0 : ℕ)
    (b0 : Fin R0 → (⊤ : Subgroup F)) (V : Subgroup F) (j : ℕ), IsFreeProPContinuousAction p H0 F ρ b0 → V.Normal → IsOpen (V : Set F) →
    ∃ c : ℝ, ∀ (k : ℕ) (M : Subgroup F) [M.Normal] [Fintype (F ⧸ M)] [DecidableEq (F ⧸ M)], IsOpen (M : Set F) →
      M ≤ V → (∀ u ∈ V, ∀ v ∈ V, u * v * u⁻¹ * v⁻¹ ∈ M) → (∀ v ∈ V, v ^ p ^ k ∈ M) →
      ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup M)) (μ : M → List (Fin R) → ℤ_[p]) (ν : F → (F ⧸ M) × W0 R j → ℤ_[p]),
      IsFreeProPBasis p ⊤ R b → IsMagnusSeries₂ p b μ →
      (∀ (v : M) (q q' : F ⧸ M) w, ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0) →
      ∀ (H : Subgroup (padicInertiaSubgroup p)) B Θ, IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
        (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ y i, ν (ρ σ y) i = ∑ i', B (σ : padicInertiaSubgroup p) i i' * ν y i') →
        isContinuousPadicRep p H B → isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ → ∀ i i', ‖Θ i i'‖ ≤ (p : ℝ) ^ ((k : ℝ) + c)
def FunctionNormBound : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → (ClosedNormalSubgroupData.N : Subgroup F) ≤ V → ∀ j : ℕ, ∃ c : ℝ, ∀ k : ℕ,
      ∃ M : Subgroup F, M.Normal ∧ IsOpen (M : Set F) ∧ M ≤ V ∧ (ClosedNormalSubgroupData.N : Subgroup F) ≤ M ∧ (∀ v ∈ M, MemKerAbelianisationModPow p V k v) ∧
      ∀ h ∈ Pol p M j, ∀ C : ℝ, (∀ y, ‖h y‖ ≤ C) → ∀ y, ‖T h y‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * C
def HomSmallOnLevel : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → KillsInterCuspSubgroup V φ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V), MemKerAbelianisationModPow p V k v → ‖φ v‖ ≤ C * (p : ℝ) ^ (-(k : ℝ))
def TopBidegreeCoeffHom : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ (D : Set (ℕ × ℕ)) (t : ℕ × ℕ), D.Finite → IsLowerSet D → (∀ d, d < t → d ∈ D) →
      ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V (insert t D), ∃ (m : ℕ) (M : Fin m → V → ℂ_[p]) (c : Fin m → F → ℂ_[p]),
        (∀ i, M i ∈ Mon p ρ V t ∧ (isContinuousHomToCp p V fun v => c i v) ∧
          ((ClosedNormalSubgroupData.N : Subgroup F) ≤ V → FactorsThroughCuspQuotient f → KillsInterCuspSubgroup V fun v : V => c i v)) ∧
        ∀ y, dy p V f y - ∑ i, c i y • M i ∈ BidegreeSpan p ρ V D

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
def FallingFactorialKillsBidegree (T : Module.End ℂ_[p] (F → ℂ_[p])) (D : Set (ℕ × ℕ)) (n : ℕ) : Prop :=
  ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → (ClosedNormalSubgroupData.N : Subgroup F) ≤ V → ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V D, PP T n f = 0
def FallingFactorialKillsQuotientBidegree (T : Module.End ℂ_[p] (F → ℂ_[p])) (D : Set (ℕ × ℕ)) (n : ℕ) : Prop :=
  ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → (ClosedNormalSubgroupData.N : Subgroup F) ≤ V → ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V D, FactorsThroughCuspQuotient f → PP T n f = 0
def Tgt (T : Module.End ℂ_[p] (F → ℂ_[p])) : Prop :=
  ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → (ClosedNormalSubgroupData.N : Subgroup F) ≤ V → ∀ (q : F) (a : ℕ),
    (∀ m ∈ Mon p ρ V (a, 0), T (xt p V q m) = 0) ∧ ∀ m ∈ Mon p ρ V (a, 1), PP T 2 (xt p V q m) = 0
end

def LevelGainExceedsBound : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ (D : Set (ℕ × ℕ)) (t : ℕ × ℕ) (n : ℕ), D.Finite → IsLowerSet D → (∀ d, d < t → d ∈ D) → n ≤ t.1 + t.2 →
      FallingFactorialKillsBidegree p ρ T D n → (∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → (ClosedNormalSubgroupData.N : Subgroup F) ≤ V → ∀ q : F,
        ∀ m ∈ Mon p ρ V t, PP T n (xt p V q m) = 0) → FallingFactorialKillsQuotientBidegree p ρ T (insert t D) n
def DerivativeOnTarget : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T → FallingFactorialKillsQuotientBidegree p ρ T (TotalDegreeBelow 1) 2 → Tgt p ρ T
def P3_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T → ∀ j : ℕ,
    FallingFactorialKillsBidegree p ρ T (TotalAndWeightOneDegreeBelow j 1) 2 → FallingFactorialKillsBidegree p ρ T (TotalAndWeightOneDegreeBelow j 2) 3 → FallingFactorialKillsBidegree p ρ T (TotalDegreeBelow j) (j + 1)
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
