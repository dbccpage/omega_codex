import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorBound.Statement

namespace AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SenOperatorOnFunctionsExistsAtEveryPrime : Prop := 2 ≤ p → ∀ (X : Type) (a : padicInertiaSubgroup p → X → X), ∃ T, IsSen p a T

def SenOperatorDerivationOfFiniteFunctionsAtEveryPrime : Prop := 2 ≤ p → ∀ (X : Type) (a : padicInertiaSubgroup p → X → X) (T : Module.End ℂ_[p] (X → ℂ_[p])),
    IsSen p a T → (∃ A : Subalgebra ℂ_[p] (X → ℂ_[p]), (A : Set (X → ℂ_[p])) = Fn p a) ∧
      (∀ f ∈ Fn p a, T f ∈ Fn p a) ∧ ∀ f ∈ Fn p a, ∀ g ∈ Fn p a, T (f * g) = T f * g + f * T g

def WeightVectorIsEigenvectorAtEveryPrime : Prop := 2 ≤ p → ∀ (X : Type) (a : padicInertiaSubgroup p → X → X) (T : Module.End ℂ_[p] (X → ℂ_[p])),
    IsSen p a T → ∀ f ∈ Fn p a, ∀ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ), IsOpen (H : Set (padicInertiaSubgroup p)) →
      WtA p a H k f → T f = (k : ℂ_[p]) • f

def SenOperatorEquivarianceAtEveryPrime : Prop := 2 ≤ p → ∀ (X X' : Type) (a : padicInertiaSubgroup p → X → X) (a' : padicInertiaSubgroup p → X' → X')
    (T : Module.End ℂ_[p] (X → ℂ_[p])) (T' : Module.End ℂ_[p] (X' → ℂ_[p])) (ι : X' → X)
    (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) → (∀ σ ∈ H, ∀ y, ι (a' σ y) = a σ (ι y)) →
    IsSen p a T → IsSen p a' T' → ∀ f ∈ Fn p a, f ∘ ι ∈ Fn p a' ∧ T' (f ∘ ι) = T f ∘ ι

def EigenSpanSpannedByWeightVectorsAtEveryPrime : Prop := 2 ≤ p → ∀ (X : Type) (a : padicInertiaSubgroup p → X → X) (T : Module.End ℂ_[p] (X → ℂ_[p])),
    IsSen p a T → ∀ (S : Submodule ℂ_[p] (X → ℂ_[p])) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) →
      FiniteDimensional ℂ_[p] S → (S : Set (X → ℂ_[p])) ⊆ Fn p a →
      (∀ σ ∈ H, ∀ f ∈ S, (fun y => σ⁻¹ • f (a σ y)) ∈ S) → S ≤ IntegerEigenvectorSpan T (S : Set (X → ℂ_[p])) →
      ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H ∧
        ∀ f ∈ S, f ∈ Submodule.span ℂ_[p] {f' | f' ∈ S ∧ ∃ k, WtA p a H' k f'}

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

def CtxAtEveryPrime : Prop := FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ ∧ OnlyWeightsZeroOne p ρ ∧ ∀ V : Subgroup F, IsOpen (V : Set F) →
  ProP p V ∧ ∃ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]),
    IsFreeProPBasis p ⊤ R b ∧ IsMagnusSeries₂ p b μ

end

def CappedGroupContextAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → CtxAtEveryPrime p ρ

def CompletedGroupRingCoordinatesAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ (V : Subgroup F) [V.Normal] [Fintype (F ⧸ V)] [DecidableEq (F ⧸ V)], IsOpen (V : Set F) →
    ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]), IsFreeProPBasis p ⊤ R b → IsMagnusSeries₂ p b μ →
    ∀ j : ℕ, ∃ (ν : F → (F ⧸ V) × W0 R j → ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (B : padicInertiaSubgroup p → Matrix _ _ ℤ_[p]),
      (∀ (v : V) (q q' : F ⧸ V) w, ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0) ∧
      H ≤ H0 ∧ Dat p (ac p ρ) H ν B ∧ (∀ d, co p d ν ∈ Pol p V (j + 1)) ∧
      ∀ f ∈ Pol p V (j + 1), ∃ d, f = co p d ν ∧ ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ i, ‖d i‖ ≤ C

def PolyDifferenceFiniteDimAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ,
      (∀ f ∈ Pol p V j, f ∈ Fn p (ac p ρ) ∧ T f ∈ Pol p V j ∧ (f 1 = 0 → T f 1 = 0)) ∧
      ∃ S : Submodule ℂ_[p] (F → ℂ_[p]), FiniteDimensional ℂ_[p] S ∧ (S : Set (F → ℂ_[p])) = Pol p V j

def FunctionNormBoundAtEveryPrime : Prop := BoundStatementAtEveryPrime p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∃ c : ℝ, ∀ k : ℕ, ∃ N : Subgroup F, N.Normal ∧ IsOpen (N : Set F) ∧ N ≤ V ∧
      (∀ v ∈ N, ∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v) ∧
      ∀ h ∈ Pol p N j, ∀ C : ℝ, (∀ y, ‖h y‖ ≤ C) → ∀ y, ‖T h y‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * C

def HomSmallOnLevelAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V),
      (∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v) → ‖φ v‖ ≤ C * (p : ℝ) ^ (-(k : ℝ))

def FrameExistsAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∃ (H : Subgroup (padicInertiaSubgroup p)) (R : ℕ) (x : Fin R → V → ℂ_[p]) (w : Fin R → ℕ), Frame p ρ V H x w

def BidegreeSpaceBasicPropertiesAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) →
      (∀ D : Set (ℕ × ℕ), D.Finite → FiniteDimensional ℂ_[p] (BidegreeProductSpan p ρ V D)) ∧
      (∀ D, ∀ h ∈ BidegreeProductSpan p ρ V D, Continuous h) ∧
      (∀ D D', BidegreeProductSpan p ρ V D ⊓ BidegreeProductSpan p ρ V D' = BidegreeProductSpan p ρ V (D ∩ D')) ∧
      (∀ D, IsLowerSet D → ∀ h ∈ BidegreeProductSpan p ρ V D, ∀ u : V, (fun v => h (v * u)) ∈ BidegreeProductSpan p ρ V D) ∧
      (∀ d, ∀ h ∈ Mon p ρ V d, ∀ u : V, (fun v => h (v * u) - h v) ∈ BidegreeProductSpan p ρ V {d' | d' < d}) ∧
      (∀ (N : Subgroup F) (hN : N ≤ V) d, ∀ h ∈ Mon p ρ V d, (fun v : N => h ⟨v, hN v.2⟩) ∈ Mon p ρ N d) ∧
      (∀ j, ∀ h ∈ BidegreeProductSpan p ρ V (TotalDegreeBelow j), ∀ l : List V, l.length = j → dif l h = 0) ∧
      (∀ j, ∀ h ∈ BidegreeProductSpan p ρ V (TotalDegreeBelow j), ∀ q, xt p V q h ∈ Pol p V j) ∧
      (∀ j, BidegreeFunctionals p ρ V (TotalDegreeBelow j) ⊆ Pol p V (j + 1)) ∧
      ∀ D, ∃ S : Submodule ℂ_[p] (F → ℂ_[p]), (S : Set (F → ℂ_[p])) = BidegreeFunctionals p ρ V D

def GaloisActionStepAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ D, ∀ σ ∈ H, ∀ f ∈ BidegreeFunctionals p ρ V D, (fun y => σ⁻¹ • f (ac p ρ σ y)) ∈ BidegreeFunctionals p ρ V D

def PolynomialFunctionStatementAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ (j : ℕ) (f : F → ℂ_[p]),
      (IsJetFunctional p V j f ↔ f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j)) ∧ (IsJetFunctional p V j f ∧ KillsWeightOneIdeal p ρ V f ↔ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 1)) ∧
      (IsJetFunctional p V j f ∧ KillsWeightOneIdealSq p ρ V f ↔ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 2))

def FreeOnDifferentialsAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)), IsFreeProPBasis p ⊤ R b →
    ∀ D : Set (ℕ × ℕ), D.Finite → IsLowerSet D →
      (∀ e : F → ℂ_[p], Continuous e → e 1 = 0 → (∀ r, dy p V e ((b r : V) : F) ∈ BidegreeProductSpan p ρ V D) →
        (∀ q : F ⧸ V, q.out ∉ V → dy p V e q.out ∈ BidegreeProductSpan p ρ V D) → e ∈ BidegreeFunctionals p ρ V D) ∧
      ∀ (u : Fin R → V → ℂ_[p]) (u' : F ⧸ V → V → ℂ_[p]), (∀ r, u r ∈ BidegreeProductSpan p ρ V D) → (∀ q, u' q ∈ BidegreeProductSpan p ρ V D) →
        ∃ h ∈ BidegreeFunctionals p ρ V D, (∀ r, dy p V h ((b r : V) : F) = u r) ∧
          (∀ q : F ⧸ V, q.out ∉ V → dy p V h q.out = u' q) ∧
          ∀ C : ℝ, 0 ≤ C → (∀ r v, ‖u r v‖ ≤ C) → (∀ q v, ‖u' q v‖ ≤ C) → ∀ y, ‖h y‖ ≤ C

def DirectionalLeibnizRuleAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∃ (R : ℕ) (w : Fin R → ℕ) (L : Fin R → Module.End ℂ_[p] (F → ℂ_[p])), (∀ i, w i ≤ 1) ∧
      (∀ D ⊆ TotalDegreeBelow j, ∀ f ∈ BidegreeFunctionals p ρ V D, T f ∈ BidegreeFunctionals p ρ V D ∧ ∀ i, L i f ∈ BidegreeFunctionals p ρ V (auxiliaryTransform (w i) D)) ∧
      (∀ f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j), ∀ i, L i (T f) = T (L i f) + (w i : ℂ_[p]) • L i f) ∧
      ∀ (A : Set ℕ) (D : Set (ℕ × ℕ)), ∀ f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j),
        (∀ i, w i ∈ A → L i f ∈ BidegreeFunctionals p ρ V (auxiliaryTransform (w i) D)) →
        (∀ d ∈ TotalDegreeBelow j, (0 ∈ A → d.1 = 0) → (1 ∈ A → d.2 = 0) → d ∈ D) → f ∈ BidegreeFunctionals p ρ V D

def BaseStep₂AtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ f ∈ Pol p V 3, f ∈ IntegerEigenvectorSpan T Set.univ

def OrderTwoFirstStepAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 2 1), PP T 2 f = 0

def DerivativeOnTargetAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ (q : F) (a : ℕ), (∀ m ∈ Mon p ρ V (a, 0), T (xt p V q m) = 0) ∧
      ∀ m ∈ Mon p ρ V (a, 1), PP T 2 (xt p V q m) = 0

def TopBidegreeCoeffHomAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ (D : Set (ℕ × ℕ)) (t : ℕ × ℕ), D.Finite → IsLowerSet D → (∀ d, d < t → d ∈ D) →
      ∀ f ∈ BidegreeFunctionals p ρ V (insert t D), ∃ (m : ℕ) (M : Fin m → V → ℂ_[p]) (c : Fin m → F → ℂ_[p]),
        (∀ i, M i ∈ Mon p ρ V t ∧ isContinuousHomToCp p V fun v => c i v) ∧
        ∀ y, dy p V f y - ∑ i, c i y • M i ∈ BidegreeProductSpan p ρ V D

def LevelGainExceedsBoundAtEveryPrime : Prop := BoundStatementAtEveryPrime p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), CtxAtEveryPrime p ρ → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ (D : Set (ℕ × ℕ)) (t : ℕ × ℕ) (n : ℕ), D.Finite → IsLowerSet D → (∀ d, d < t → d ∈ D) → n ≤ t.1 + t.2 →
      (∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ f ∈ BidegreeFunctionals p ρ V D, PP T n f = 0) →
      (∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ q : F, ∀ m ∈ Mon p ρ V t, PP T n (xt p V q m) = 0) →
      ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ f ∈ BidegreeFunctionals p ρ V (insert t D), PP T n f = 0

def P1_Cut_atEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∀ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 1), PP T 2 f = 0

def OrderTwoSecondStepAtEveryPrime : Prop := DepthFourStatementAtEveryPrime p → P1_Cut_atEveryPrime p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∀ f ∈ BidegreeFunctionals p ρ V (D2 j 2), PP T 3 f = 0

def P2_Cut_atEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∀ f ∈ BidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j 2), PP T 3 f = 0

def P3_Cut_atEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c : Fin n, AtCusp p ρ (x c) → ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T →
    ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ, ∀ f ∈ BidegreeFunctionals p ρ V (TotalDegreeBelow j), PP T (j + 1) f = 0

end

end AbsoluteGrothendieck.SenOperatorOnFunctions
