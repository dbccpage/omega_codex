import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AnalyticStatements

namespace AbsoluteGrothendieck.InnerNilpotentPart
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
def WeightHomSpan (V : Subgroup F) (k : ℤ) : Submodule ℂ_[p] (V → ℂ_[p]) := Submodule.span ℂ_[p] (FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V k)
omit [ClosedNormalSubgroupData F] in
def HasBilinearPart (V : Subgroup F) {n : ℕ} (φ ψ : Fin n → V → ℂ_[p]) (f : F → ℂ_[p]) : Prop :=
  f ∈ Pol p V 3 ∧ f 1 = 0 ∧ ∀ u v : V, f (u * v) - f u - f v = ∑ i, φ i u * ψ i v
omit [TopologicalSpace F] [ClosedNormalSubgroupData F] in
def NN (T : Module.End ℂ_[p] (F → ℂ_[p])) (f : F → ℂ_[p]) : F → ℂ_[p] := T (T f - f)
omit [TopologicalSpace F] [ClosedNormalSubgroupData F] in
def om {V : Subgroup F} {g : ℕ} (α β : Fin g → V) (φ ψ : V → ℂ_[p]) : ℂ_[p] :=
  ∑ i, (φ (α i) * ψ (β i) - φ (β i) * ψ (α i))
omit [TopologicalSpace F] [ClosedNormalSubgroupData F] in
def cj {V : Subgroup F} (hV : V.Normal) (q : F) (φ : V → ℂ_[p]) : V → ℂ_[p] :=
  fun v => φ ⟨q⁻¹ * v * q, by simpa using hV.conj_mem v v.2 q⁻¹⟩
def Gd (T : Module.End ℂ_[p] (F → ℂ_[p])) (V : Subgroup F) (l : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
    (K : Submodule ℂ_[p] (V → ℂ_[p])) : Prop :=
  K ≤ WeightHomSpan p ρ V 1 ∧
    Module.finrank ℂ_[p] (WeightHomSpan p ρ V 1) ≤ Module.finrank ℂ_[p] K + 3 ∧
    ∀ (n : ℕ) (φ κ : Fin n → V → ℂ_[p]) (f : F → ℂ_[p]), (∀ i, φ i ∈ WeightHomSpan p ρ V 0) → (∀ i, κ i ∈ K) →
      HasBilinearPart p V φ κ f → FactorsThroughCuspQuotient f → ∀ v : V, NN p T f v = ∑ i, l (φ i) * κ i v
structure IsSurfaceGroupQuotient (V : Subgroup F) (g : ℕ) (α β : Fin g → V) : Prop where
  ex : ∀ a b : Fin g → ℤ_[p], ∃ l : F → ℤ_[p], IsHom p V l ∧ KillsInterCuspSubgroup V (fun v : V => l v) ∧
    ∀ i, l (α i) = a i ∧ l (β i) = b i
  gen : ∀ W : Subgroup F, IsClosed (W : Set F) → (ClosedNormalSubgroupData.N : Subgroup F) ≤ W → (∀ i, (α i : F) ∈ W ∧ (β i : F) ∈ W) → V ≤ W
  exC : ∀ a b : Fin g → ℂ_[p], ∃ φ ∈ HomsKillingCusps p V, ∀ i, φ (α i) = a i ∧ φ (β i) = b i
  bd : ∀ φ ∈ HomsKillingCusps p V, ∀ C : ℝ, 0 ≤ C → (∀ i, ‖φ (α i)‖ ≤ C ∧ ‖φ (β i)‖ ≤ C) → ∀ v, ‖φ v‖ ≤ C
  int : ∀ (n : ℕ) (φ ψ : Fin n → V → ℂ_[p]), (∀ i, φ i ∈ HomsKillingCusps p V ∧ ψ i ∈ HomsKillingCusps p V) → ∑ i, om p α β (φ i) (ψ i) = 0 →
    ∃ f : F → ℂ_[p], HasBilinearPart p V φ ψ f ∧ FactorsThroughCuspQuotient f ∧
      ∀ C : ℝ, 0 ≤ C → (∀ i u v, ‖φ i u * ψ i v‖ ≤ C) → ∀ y, ‖f y‖ ≤ C
  nec : ∀ (n : ℕ) (φ ψ : Fin n → V → ℂ_[p]) (f : F → ℂ_[p]), (∀ i, φ i ∈ HomsKillingCusps p V ∧ ψ i ∈ HomsKillingCusps p V) →
    HasBilinearPart p V φ ψ f → FactorsThroughCuspQuotient f → ∑ i, om p α β (φ i) (ψ i) = 0
  iso : ∀ k : ℤ, k = 0 ∨ k = 1 → (∀ φ ∈ WeightHomSpan p ρ V k, ∀ ψ ∈ WeightHomSpan p ρ V k, om p α β φ ψ = 0) ∧
    Module.finrank ℂ_[p] (WeightHomSpan p ρ V k) = g
structure Bas (T : Module.End ℂ_[p] (F → ℂ_[p])) (V : Subgroup F) : Prop where
  sub : ∀ k : ℤ, FiniteDimensional ℂ_[p] (WeightHomSpan p ρ V k) ∧ ∀ φ ∈ WeightHomSpan p ρ V k, φ ∈ HomsKillingCusps p V
  dec : ∀ φ ∈ HomsKillingCusps p V, ∃ φ0 ∈ WeightHomSpan p ρ V 0, ∃ φ1 ∈ WeightHomSpan p ρ V 1, φ = φ0 + φ1
  ext : ∀ φ ∈ HomsKillingCusps p V, xt p V 1 φ ∈ Pol p V 2 ∧ FactorsThroughCuspQuotient (xt p V 1 φ)
  mono : ∀ j : ℕ, Pol p V j ⊆ Pol p V (j + 1)
  st : ∀ j : ℕ, ∀ f ∈ Pol p V j, T f ∈ Pol p V j ∧ (f 1 = 0 → T f 1 = 0) ∧ (FactorsThroughCuspQuotient f → FactorsThroughCuspQuotient (T f))
  loc : ∀ (j : ℕ) (V' : Subgroup F), IsOpen (V' : Set F) → ∀ f ∈ Pol p V j, (∀ v ∈ V', f v = 0) → ∀ v ∈ V', T f v = 0
  one : ∀ v : F, T (fun _ => 1) v = 0
  wt : ∀ (j : ℕ) (k : ℤ), ∀ φ ∈ WeightHomSpan p ρ V k, ∀ f ∈ Pol p V j, (∀ v : V, f v = φ v) → ∀ v : V, T f v = k * φ v
  tw : ∀ (j : ℕ) (k : ℤ), ∀ φ ∈ HomsKillingCusps p V, ∀ f ∈ Pol p V j, (∀ v : V, f v = φ v) → (∀ v : V, T f v = k * φ v) →
    φ ∈ WeightHomSpan p ρ V k
  hom : ∀ (a b : ℤ) (n : ℕ) (φ ψ : Fin n → V → ℂ_[p]) (f : F → ℂ_[p]), (∀ i, φ i ∈ WeightHomSpan p ρ V a) →
    (∀ i, ψ i ∈ WeightHomSpan p ρ V b) → HasBilinearPart p V φ ψ f → isContinuousHomToCp p V fun v : V => T f v - (a + b) * f v
  hom2 : ∀ (n : ℕ) (a b : Fin n → ℤ) (φ ψ : Fin n → V → ℂ_[p]) (f : F → ℂ_[p]), (∀ i, φ i ∈ WeightHomSpan p ρ V (a i)) →
    (∀ i, ψ i ∈ WeightHomSpan p ρ V (b i)) → HasBilinearPart p V φ ψ f → HasBilinearPart p V (fun i => ((a i + b i : ℤ) : ℂ_[p]) • φ i) ψ (T f)
  mul : ∀ a b : ℤ, ∀ φ ∈ WeightHomSpan p ρ V a, ∀ ψ ∈ WeightHomSpan p ρ V b, ∃ f ∈ Pol p V 3, FactorsThroughCuspQuotient f ∧ (∀ v : V, f v = φ v * ψ v) ∧
    ∀ v : V, T f v = (a + b) * (φ v * ψ v)
  top : ∀ f ∈ Pol p V 3, f 1 = 0 → FactorsThroughCuspQuotient f → (ClosedNormalSubgroupData.N : Subgroup F) ≤ V →
    ∃ (n : ℕ) (φ ψ : Fin n → V → ℂ_[p]), (∀ i, φ i ∈ HomsKillingCusps p V ∧ ψ i ∈ HomsKillingCusps p V) ∧ HasBilinearPart p V φ ψ f
def OrthogonalWeightOneEigen (T : Module.End ℂ_[p] (F → ℂ_[p])) : Prop :=
  ∀ φ ∈ WeightHomSpan p ρ ⊤ 0, ∀ κ ∈ WeightHomSpan p ρ ⊤ 1, ∀ f : F → ℂ_[p], HasBilinearPart p ⊤ ![φ] ![κ] f → FactorsThroughCuspQuotient f →
    ∃ a : ℂ_[p], ∀ v : (⊤ : Subgroup F), NN p T f v = a * κ v
end

section
variable {p}
variable {B : ClosedSurfaceGroupGalois.L0.Base p} (c : ClosedSurfaceGroupGalois.L0.Cap p B)
def ta (i : Fin c.g) : (⊤ : Subgroup c.F) := ⟨c.α i, Subgroup.mem_top _⟩
def tb (i : Fin c.g) : (⊤ : Subgroup c.F) := ⟨c.β i, Subgroup.mem_top _⟩
def One : Prop := c.n = 1 ∧ ∀ i, AtCusp p c.ρ (c.x i)
def IsOpenNormalOverCusps (V : Subgroup c.F) : Prop := V.Normal ∧ IsOpen (V : Set c.F) ∧ (ClosedNormalSubgroupData.N : Subgroup c.F) ≤ V
def Lev (k : ℕ) (M : Subgroup c.F) : Prop :=
  IsOpenNormalOverCusps c M ∧ (∀ u v : c.F, u * v * u⁻¹ * v⁻¹ ∈ M) ∧ ∀ u : c.F, u ^ p ^ k ∈ M
def TwistedClassWeights : Prop := ∀ ψ : (⊤ : Subgroup c.F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → ψ ≠ 1 →
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ B.H0 ∧ PreservesSubgroupChar p c.ρ H ⊤ ψ ∧
      ∃ (φ : Fin (2 * c.g - 2) → (⊤ : Subgroup c.F) → ℂ_[p]) (k : Fin (2 * c.g - 2) → ℤ),
        (∀ j, φ j ∈ crossedHomSubmodule p ⊤ ψ ∧ (∀ i, φ j ⟨c.x i, Subgroup.mem_top _⟩ = 0) ∧ (k j = 0 ∨ k j = 1)) ∧
        (∀ a : Fin (2 * c.g - 2) → ℂ_[p], (∑ j, a j • φ j) ∈ coboundarySubmodule p ⊤ ψ → a = 0) ∧
        (∀ σ : B.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ j, twistedEquivarianceDefect p c.ρ ⊤ σ (k j) (φ j) ∈ coboundarySubmodule p ⊤ ψ) ∧
        c.g - 1 ≤ (Finset.univ.filter fun j => k j = 1).card
def RankLeTwo (T : Module.End ℂ_[p] (c.F → ℂ_[p])) : Prop := ∃ w ∈ WeightHomSpan p c.ρ ⊤ 1, ∀ φ ∈ WeightHomSpan p c.ρ ⊤ 0,
    ∃ n1 n2 : (⊤ : Subgroup c.F) → ℂ_[p], ∀ κ ∈ WeightHomSpan p c.ρ ⊤ 1, ∀ f : c.F → ℂ_[p], HasBilinearPart p ⊤ ![φ] ![κ] f →
      ∃ a b : ℂ_[p], ∀ v : (⊤ : Subgroup c.F), NN p T f v - om p (ta c) (tb c) φ κ * w v +
        om p (ta c) (tb c) φ w * κ v = a * n1 v + b * n2 v
def QuadraticFunctionsCyclicIdentity (T : Module.End ℂ_[p] (c.F → ℂ_[p])) : Prop :=
  (∀ φ : (⊤ : Subgroup c.F) → ℂ_[p], isContinuousHomToCp p ⊤ φ → φ ∈ HomsKillingCusps p ⊤) ∧
  (∀ (n : ℕ) (φ ψ : Fin n → (⊤ : Subgroup c.F) → ℂ_[p]), (∀ i, φ i ∈ HomsKillingCusps p ⊤ ∧ ψ i ∈ HomsKillingCusps p ⊤) →
    ∃ f : c.F → ℂ_[p], HasBilinearPart p ⊤ φ ψ f) ∧
  ∀ φ ∈ WeightHomSpan p c.ρ ⊤ 0, ∀ ψ ∈ WeightHomSpan p c.ρ ⊤ 0, ∀ κ ∈ WeightHomSpan p c.ρ ⊤ 1, ∀ f1 f2 : c.F → ℂ_[p],
    HasBilinearPart p ⊤ ![φ] ![ψ] f1 → HasBilinearPart p ⊤ ![ψ] ![κ] f2 →
      om p (ta c) (tb c) φ (fun v => T f2 v - f2 v) + om p (ta c) (tb c) (fun v => T f1 v) κ = 0
structure ClosedQuotientCorrespondence (T : Module.End ℂ_[p] (c.F → ℂ_[p])) (V : Subgroup c.F) {B1 : ClosedSurfaceGroupGalois.L0.Base p} (c1 : ClosedSurfaceGroupGalois.L0.Cap p B1)
    (T1 : Module.End ℂ_[p] (c1.F → ℂ_[p])) (r : V → (⊤ : Subgroup c1.F) → Prop) : Prop where
  one : One c1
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
  gen : ∀ α β : Fin c1.g → V, (∀ i, r (α i) (ta c1 i) ∧ r (β i) (tb c1 i)) → ∀ W : Subgroup c.F, IsClosed (W : Set c.F) →
    (ClosedNormalSubgroupData.N : Subgroup c.F) ≤ W → (∀ i, (α i : c.F) ∈ W ∧ (β i : c.F) ∈ W) → V ≤ W
  idx : V.index + 1 ≤ c1.g
  nat : ∀ j : ℕ, ∀ f ∈ Pol p V j, ∀ f1 ∈ Pol p (⊤ : Subgroup c1.F) j, (∀ v y, r v y → f v = f1 y) →
    ∀ v y, r v y → T f v = T1 f1 y
end

local notation "Sen" c:max T:max => IsSen p (ac p (ClosedSurfaceGroupGalois.L0.Cap.ρ c)) T

def BasicProperties₂ : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    ∀ V : Subgroup c.F, IsOpenNormalOverCusps c V → Bas p c.ρ T V
def OpenSubgroupSurfaceQuotient : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B),
    (∀ V : Subgroup c.F, IsOpenNormalOverCusps c V → ∃ (g : ℕ) (α β : Fin g → V), IsSurfaceGroupQuotient p c.ρ V g α β ∧ V.index + 1 ≤ g) ∧
    (One c → IsSurfaceGroupQuotient p c.ρ ⊤ c.g (ta c) (tb c))
def LevelProperties : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B),
    (One c → ∀ k : ℕ, ∃ M : Subgroup c.F, Lev c k M ∧ M.index = p ^ (2 * c.g * k)) ∧
    ∀ V : Subgroup c.F, IsOpenNormalOverCusps c V → ∀ d : ℕ, ∃ V' : Subgroup c.F, IsOpenNormalOverCusps c V' ∧ V' ≤ V ∧ d ≤ V'.index
def TransportStatement : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    ∀ V : Subgroup c.F, IsOpenNormalOverCusps c V → ∃ (B1 : ClosedSurfaceGroupGalois.L0.Base p) (c1 : ClosedSurfaceGroupGalois.L0.Cap p B1) (T1 : Module.End ℂ_[p] (c1.F → ℂ_[p]))
      (r : V → (⊤ : Subgroup c1.F) → Prop), ClosedQuotientCorrespondence c T V c1 T1 r ∧ (UniformSymmetricWeights p B → UniformSymmetricWeights p B1)
def TwistedClassesClosedGroup : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), One c → UniformSymmetricWeights p B → TwistedClassWeights c
def NilpotentPartRankLeTwo : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    One c → TwistedClassWeights c → RankLeTwo c T
def SenOperatorCyclicRelation : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    One c → QuadraticFunctionsCyclicIdentity c T
def Q1_Cut : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    One c → RankLeTwo c T → ∃ l K, Gd p c.ρ T ⊤ l K
def Q12_Cut : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    UniformSymmetricWeights p B → ∀ V : Subgroup c.F, IsOpenNormalOverCusps c V → ∃ l K, Gd p c.ρ T V l K
def ConjugationShiftsByInnerDerivation : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    ∀ (V : Subgroup c.F) (hV : IsOpenNormalOverCusps c V) (q : c.F),
      (∀ k : ℤ, ∀ φ ∈ WeightHomSpan p c.ρ V k, cj p hV.1 q φ ∈ WeightHomSpan p c.ρ V k) ∧
      ∃ a : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ (n : ℕ) (φ κ : Fin n → V → ℂ_[p]) (f : c.F → ℂ_[p]),
        (∀ i, φ i ∈ WeightHomSpan p c.ρ V 0) → (∀ i, κ i ∈ WeightHomSpan p c.ρ V 1) → HasBilinearPart p V φ κ f → FactorsThroughCuspQuotient f →
        HasBilinearPart p V (fun i => cj p hV.1 q (φ i)) (fun i => cj p hV.1 q (κ i)) (fun y => f (q⁻¹ * y * q)) ∧
        FactorsThroughCuspQuotient (fun y => f (q⁻¹ * y * q)) ∧ ∀ v : V, NN p T (fun y => f (q⁻¹ * y * q)) v =
          NN p T f (q⁻¹ * v * q) + ∑ i, a (φ i) * cj p hV.1 q (κ i) v
def StabilityStep : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    ∀ (V : Subgroup c.F) (hV : IsOpenNormalOverCusps c V) (g : ℕ) (α β : Fin g → V), IsSurfaceGroupQuotient p c.ρ V g α β → 8 ≤ g →
      (∃ l K, Gd p c.ρ T V l K) → ∃ l K, Gd p c.ρ T V l K ∧ ∀ q : c.F, ∀ κ ∈ K, cj p hV.1 q κ ∈ K
def TransferProperties : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (k : ℕ) (M : Subgroup c.F) (hM : Lev c k M)
    (g : ℕ) (α β : Fin g → M), IsSurfaceGroupQuotient p c.ρ M g α β →
      (∀ q : c.F, ∀ φ ∈ HomsKillingCusps p M, ∀ ψ ∈ HomsKillingCusps p M, om p α β (cj p hM.1.1 q φ) (cj p hM.1.1 q ψ) = om p α β φ ψ) ∧
      ∀ V0 : Subgroup c.F, M ≤ V0 → ∃ t : Fin (M.relIndex V0) → c.F, (∀ i, t i ∈ V0) ∧
        ∀ κ ∈ HomsKillingCusps p (⊤ : Subgroup c.F), ∀ C : ℝ, (∀ v, ‖κ v‖ ≤ C) → ∃ b ∈ HomsKillingCusps p M,
          (∀ v, ‖b v‖ ≤ (p : ℝ) ^ k * C) ∧ ∀ v : M, ∑ i, cj p hM.1.1 (t i) b v = κ ⟨v, Subgroup.mem_top _⟩
def NormBoundOnLevel : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ (k : ℕ) (M : Subgroup c.F), Lev c k M → ∀ f ∈ Pol p M 3, ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) →
      ∀ y, ‖T f y‖ ≤ C0 * (p : ℝ) ^ k * C
def OrthogonalWeightOneEigenvectors : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    One c → UniformSymmetricWeights p B → 5 ≤ c.g → OrthogonalWeightOneEigen p c.ρ T
def AlgebraicStep : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), Sen c T →
    One c → 3 ≤ c.g → OrthogonalWeightOneEigen p c.ρ T → ∃ l, IsInnerNilpotentPart p c.ρ T ⊤ l
end
end AbsoluteGrothendieck.InnerNilpotentPart
