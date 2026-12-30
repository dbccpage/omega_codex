import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Statement

namespace AbsoluteGrothendieck.InnerNilpotentPart
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {p}
variable {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B)

def taAtEveryPrime (i : Fin c.g) : (⊤ : Subgroup c.F) := ⟨c.α i, Subgroup.mem_top _⟩

def tbAtEveryPrime (i : Fin c.g) : (⊤ : Subgroup c.F) := ⟨c.β i, Subgroup.mem_top _⟩

def OneAtEveryPrime : Prop := c.n = 1 ∧ ∀ i, AtCusp p c.ρ (c.x i)

def IsOpenNormalOverCuspsAtEveryPrime (V : Subgroup c.F) : Prop := V.Normal ∧ IsOpen (V : Set c.F) ∧ (ClosedNormalSubgroupData.N : Subgroup c.F) ≤ V

def LevAtEveryPrime (k : ℕ) (M : Subgroup c.F) : Prop :=
  IsOpenNormalOverCuspsAtEveryPrime c M ∧ (∀ u v : c.F, u * v * u⁻¹ * v⁻¹ ∈ M) ∧ ∀ u : c.F, u ^ p ^ k ∈ M

def TwistedClassWeightsAtEveryPrime : Prop := ∀ ψ : (⊤ : Subgroup c.F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → ψ ≠ 1 →
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ B.H0 ∧ PreservesSubgroupChar p c.ρ H ⊤ ψ ∧
      ∃ (φ : Fin (2 * c.g - 2) → (⊤ : Subgroup c.F) → ℂ_[p]) (k : Fin (2 * c.g - 2) → ℤ),
        (∀ j, φ j ∈ crossedHomSubmodule p ⊤ ψ ∧ (∀ i, φ j ⟨c.x i, Subgroup.mem_top _⟩ = 0) ∧ (k j = 0 ∨ k j = 1)) ∧
        (∀ a : Fin (2 * c.g - 2) → ℂ_[p], (∑ j, a j • φ j) ∈ coboundarySubmodule p ⊤ ψ → a = 0) ∧
        (∀ σ : B.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ j, twistedEquivarianceDefect p c.ρ ⊤ σ (k j) (φ j) ∈ coboundarySubmodule p ⊤ ψ) ∧
        c.g - 1 ≤ (Finset.univ.filter fun j => k j = 1).card

def RankLeTwoAtEveryPrime (T : Module.End ℂ_[p] (c.F → ℂ_[p])) : Prop := ∃ w ∈ WeightHomSpan p c.ρ ⊤ 1, ∀ φ ∈ WeightHomSpan p c.ρ ⊤ 0,
    ∃ n1 n2 : (⊤ : Subgroup c.F) → ℂ_[p], ∀ κ ∈ WeightHomSpan p c.ρ ⊤ 1, ∀ f : c.F → ℂ_[p], HasBilinearPart p ⊤ ![φ] ![κ] f →
      ∃ a b : ℂ_[p], ∀ v : (⊤ : Subgroup c.F), NN p T f v - om p (taAtEveryPrime c) (tbAtEveryPrime c) φ κ * w v +
        om p (taAtEveryPrime c) (tbAtEveryPrime c) φ w * κ v = a * n1 v + b * n2 v

def QuadraticFunctionsCyclicIdentityAtEveryPrime (T : Module.End ℂ_[p] (c.F → ℂ_[p])) : Prop :=
  (∀ φ : (⊤ : Subgroup c.F) → ℂ_[p], isContinuousHomToCp p ⊤ φ → φ ∈ HomsKillingCusps p ⊤) ∧
  (∀ (n : ℕ) (φ ψ : Fin n → (⊤ : Subgroup c.F) → ℂ_[p]), (∀ i, φ i ∈ HomsKillingCusps p ⊤ ∧ ψ i ∈ HomsKillingCusps p ⊤) →
    ∃ f : c.F → ℂ_[p], HasBilinearPart p ⊤ φ ψ f) ∧
  ∀ φ ∈ WeightHomSpan p c.ρ ⊤ 0, ∀ ψ ∈ WeightHomSpan p c.ρ ⊤ 0, ∀ κ ∈ WeightHomSpan p c.ρ ⊤ 1, ∀ f1 f2 : c.F → ℂ_[p],
    HasBilinearPart p ⊤ ![φ] ![ψ] f1 → HasBilinearPart p ⊤ ![ψ] ![κ] f2 →
      om p (taAtEveryPrime c) (tbAtEveryPrime c) φ (fun v => T f2 v - f2 v) + om p (taAtEveryPrime c) (tbAtEveryPrime c) (fun v => T f1 v) κ = 0

structure ClosedQuotientCorrespondenceAtEveryPrime (T : Module.End ℂ_[p] (c.F → ℂ_[p])) (V : Subgroup c.F) {B1 : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c1 : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B1)
    (T1 : Module.End ℂ_[p] (c1.F → ℂ_[p])) (r : V → (⊤ : Subgroup c1.F) → Prop) : Prop where
  one : OneAtEveryPrime c1
  sen : IsSen p (ac p c1.ρ) T1
  lft : ∀ v, ∃ y, r v y
  rgt : ∀ y, ∃ v, r v y
  e : r 1 1
  mul : ∀ v v' y y', r v y → r v' y' → r (v * v') (y * y')
  hom : ∀ φ ∈ HomsKillingCusps p V, ∃ φ1 ∈ HomsKillingCusps p (⊤ : Subgroup c1.F), ∀ v y, r v y → φ v = φ1 y
  hom' : ∀ φ1 ∈ HomsKillingCusps p (⊤ : Subgroup c1.F), ∃ φ ∈ HomsKillingCusps p V, ∀ v y, r v y → φ v = φ1 y
  wt : ∀ (k : ℤ) (φ : V → ℂ_[p]) (φ1 : (⊤ : Subgroup c1.F) → ℂ_[p]), φ ∈ HomsKillingCusps p V → φ1 ∈ HomsKillingCusps p ⊤ →
    (∀ v y, r v y → φ v = φ1 y) → (φ ∈ WeightHomSpan p c.ρ V k ↔ φ1 ∈ WeightHomSpan p c1.ρ ⊤ k)
  pol : ∀ j : ℕ, ∀ f ∈ Pol p V j, FactorsThroughCuspQuotient f → ∃ f1 ∈ Pol p (⊤ : Subgroup c1.F) j, FactorsThroughCuspQuotient f1 ∧ ∀ v y, r v y → f v = f1 y
  pol' : ∀ j : ℕ, ∀ f1 ∈ Pol p (⊤ : Subgroup c1.F) j, FactorsThroughCuspQuotient f1 → ∃ f ∈ Pol p V j, FactorsThroughCuspQuotient f ∧ (∀ v y, r v y → f v = f1 y) ∧
    ∀ z : c.F, z ∉ V → f z = 0
  homZ : ∀ l1 : c1.F → ℤ_[p], IsHom p ⊤ l1 → ∃ l : c.F → ℤ_[p], IsHom p V l ∧ KillsInterCuspSubgroup V (fun v : V => l v) ∧
    ∀ v y, r v y → l v = l1 y
  gen : ∀ α β : Fin c1.g → V, (∀ i, r (α i) (taAtEveryPrime c1 i) ∧ r (β i) (tbAtEveryPrime c1 i)) → ∀ W : Subgroup c.F, IsClosed (W : Set c.F) →
    (ClosedNormalSubgroupData.N : Subgroup c.F) ≤ W → (∀ i, (α i : c.F) ∈ W ∧ (β i : c.F) ∈ W) → V ≤ W
  idx : V.index + 1 ≤ c1.g
  nat : ∀ j : ℕ, ∀ f ∈ Pol p V j, ∀ f1 ∈ Pol p (⊤ : Subgroup c1.F) j, (∀ v y, r v y → f v = f1 y) →
    ∀ v y, r v y → T f v = T1 f1 y

end
local notation "Sen" c:max T:max => IsSen p (ac p (ClosedSurfaceGroupGalois.L0.CapAtEveryPrime.ρ c)) T

def BasicProperties₂AtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    ∀ V : Subgroup c.F, IsOpenNormalOverCuspsAtEveryPrime c V → Bas p c.ρ T V

def OpenSubgroupSurfaceQuotientAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B),
    (∀ V : Subgroup c.F, IsOpenNormalOverCuspsAtEveryPrime c V → ∃ (g : ℕ) (α β : Fin g → V), IsSurfaceGroupQuotient p c.ρ V g α β ∧ V.index + 1 ≤ g) ∧
    (OneAtEveryPrime c → IsSurfaceGroupQuotient p c.ρ ⊤ c.g (taAtEveryPrime c) (tbAtEveryPrime c))

def LevelPropertiesAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B),
    (OneAtEveryPrime c → ∀ k : ℕ, ∃ M : Subgroup c.F, LevAtEveryPrime c k M ∧ M.index = p ^ (2 * c.g * k)) ∧
    ∀ V : Subgroup c.F, IsOpenNormalOverCuspsAtEveryPrime c V → ∀ d : ℕ, ∃ V' : Subgroup c.F, IsOpenNormalOverCuspsAtEveryPrime c V' ∧ V' ≤ V ∧ d ≤ V'.index

def TransportStatementAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    ∀ V : Subgroup c.F, IsOpenNormalOverCuspsAtEveryPrime c V → ∃ (B1 : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c1 : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B1) (T1 : Module.End ℂ_[p] (c1.F → ℂ_[p]))
      (r : V → (⊤ : Subgroup c1.F) → Prop), ClosedQuotientCorrespondenceAtEveryPrime c T V c1 T1 r ∧ (UniformSymmetricWeightsAtEveryPrime p B → UniformSymmetricWeightsAtEveryPrime p B1)

def TwistedClassesClosedGroupAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B), OneAtEveryPrime c → UniformSymmetricWeightsAtEveryPrime p B → TwistedClassWeightsAtEveryPrime c

def NilpotentPartRankLeTwoAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    OneAtEveryPrime c → TwistedClassWeightsAtEveryPrime c → RankLeTwoAtEveryPrime c T

def SenOperatorCyclicRelationAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    OneAtEveryPrime c → QuadraticFunctionsCyclicIdentityAtEveryPrime c T

def Q1_Cut_atEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    OneAtEveryPrime c → RankLeTwoAtEveryPrime c T → ∃ l K, Gd p c.ρ T ⊤ l K

def Q12_Cut_atEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    UniformSymmetricWeightsAtEveryPrime p B → ∀ V : Subgroup c.F, IsOpenNormalOverCuspsAtEveryPrime c V → ∃ l K, Gd p c.ρ T V l K

def ConjugationShiftsByInnerDerivationAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    ∀ (V : Subgroup c.F) (hV : IsOpenNormalOverCuspsAtEveryPrime c V) (q : c.F),
      (∀ k : ℤ, ∀ φ ∈ WeightHomSpan p c.ρ V k, cj p hV.1 q φ ∈ WeightHomSpan p c.ρ V k) ∧
      ∃ a : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ (n : ℕ) (φ κ : Fin n → V → ℂ_[p]) (f : c.F → ℂ_[p]),
        (∀ i, φ i ∈ WeightHomSpan p c.ρ V 0) → (∀ i, κ i ∈ WeightHomSpan p c.ρ V 1) → HasBilinearPart p V φ κ f → FactorsThroughCuspQuotient f →
        HasBilinearPart p V (fun i => cj p hV.1 q (φ i)) (fun i => cj p hV.1 q (κ i)) (fun y => f (q⁻¹ * y * q)) ∧
        FactorsThroughCuspQuotient (fun y => f (q⁻¹ * y * q)) ∧ ∀ v : V, NN p T (fun y => f (q⁻¹ * y * q)) v =
          NN p T f (q⁻¹ * v * q) + ∑ i, a (φ i) * cj p hV.1 q (κ i) v

def StabilityStepAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    ∀ (V : Subgroup c.F) (hV : IsOpenNormalOverCuspsAtEveryPrime c V) (g : ℕ) (α β : Fin g → V), IsSurfaceGroupQuotient p c.ρ V g α β → 8 ≤ g →
      (∃ l K, Gd p c.ρ T V l K) → ∃ l K, Gd p c.ρ T V l K ∧ ∀ q : c.F, ∀ κ ∈ K, cj p hV.1 q κ ∈ K

def TransferPropertiesAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (k : ℕ) (M : Subgroup c.F) (hM : LevAtEveryPrime c k M)
    (g : ℕ) (α β : Fin g → M), IsSurfaceGroupQuotient p c.ρ M g α β →
      (∀ q : c.F, ∀ φ ∈ HomsKillingCusps p M, ∀ ψ ∈ HomsKillingCusps p M, om p α β (cj p hM.1.1 q φ) (cj p hM.1.1 q ψ) = om p α β φ ψ) ∧
      ∀ V0 : Subgroup c.F, M ≤ V0 → ∃ t : Fin (M.relIndex V0) → c.F, (∀ i, t i ∈ V0) ∧
        ∀ κ ∈ HomsKillingCusps p (⊤ : Subgroup c.F), ∀ C : ℝ, (∀ v, ‖κ v‖ ≤ C) → ∃ b ∈ HomsKillingCusps p M,
          (∀ v, ‖b v‖ ≤ (p : ℝ) ^ k * C) ∧ ∀ v : M, ∑ i, cj p hM.1.1 (t i) b v = κ ⟨v, Subgroup.mem_top _⟩

def NormBoundOnLevelAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ (k : ℕ) (M : Subgroup c.F), LevAtEveryPrime c k M → ∀ f ∈ Pol p M 3, ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) →
      ∀ y, ‖T f y‖ ≤ C0 * (p : ℝ) ^ k * C

def OrthogonalWeightOneEigenvectorsAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    OneAtEveryPrime c → UniformSymmetricWeightsAtEveryPrime p B → 5 ≤ c.g → OrthogonalWeightOneEigen p c.ρ T

def AlgebraicStepAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    OneAtEveryPrime c → 3 ≤ c.g → OrthogonalWeightOneEigen p c.ρ T → ∃ l, IsInnerNilpotentPart p c.ρ T ⊤ l

end

end AbsoluteGrothendieck.InnerNilpotentPart
