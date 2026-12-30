import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

instance D_neZero_pow (n : ℕ) : NeZero (p ^ n) :=
  ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩

def D1_Cut : Prop := ∃ e : ℚ_[p] → ℂ_[p], IsAddCharWithIntegerKernel p e

def AddCharIntegerKernelFacts : Prop :=
  ∀ e : ℚ_[p] → ℂ_[p], IsAddCharWithIntegerKernel p e →
    e 0 = 1 ∧ (∀ x, e x ≠ 0) ∧ (∀ x, ‖e x‖ = 1) ∧ (∀ x, e (-x) = (e x)⁻¹) ∧
    ∀ (n : ℕ) (x : ℚ_[p]), ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 →
      ∑ j ∈ Finset.range (p ^ n), e ((j : ℚ_[p]) * x) =
        if ‖x‖ ≤ 1 then ((p ^ n : ℕ) : ℂ_[p]) else 0

def TopologicalExistenceClaim : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (S : Set X), IsClopen S →
    ∃ f : LocallyConstant X ℂ_[p], IsInd p f S

def LocallyConstantHasLevel : Prop :=
  ∀ (ι : Type) [Fintype ι] (Y : Type) (f : LocallyConstant (Lat p ι) Y), ∃ n, Lev p f n

def D2_Cut : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Dist p (Lat p ι)) (n : ℕ) (f : LocallyConstant (Lat p ι) ℂ_[p]),
    Lev p f n → ∀ g : (ι → ZMod (p ^ n)) → LocallyConstant (Lat p ι) ℂ_[p],
    (∀ a, IsInd p (g a) (cell p n fun i => (((a i).val : ℕ) : ℤ_[p]))) →
    μ f = ∑ a, f (fun i => (((a i).val : ℕ) : ℤ_[p])) * μ (g a)

def ExistsLevelCharacters : Prop :=
  ∀ e : ℚ_[p] → ℂ_[p], IsAddCharWithIntegerKernel p e → ∀ (ι : Type) [Fintype ι] (n : ℕ) (δ : ι → ZMod (p ^ n)),
    ∃ χ : LocallyConstant (Lat p ι) ℂ_[p], (∀ x, χ x =
      e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n)) ∧
      χ 0 = 1 ∧ ∀ x y, χ (x + y) = χ x * χ y

def LevelFourierExpansion : Prop :=
  ∀ e : ℚ_[p] → ℂ_[p], IsAddCharWithIntegerKernel p e → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Dist p (Lat p ι)) (n : ℕ)
    (g : LocallyConstant (Lat p ι) ℂ_[p]), Lev p g n →
    ∀ χ : (ι → ZMod (p ^ n)) → LocallyConstant (Lat p ι) ℂ_[p],
    (∀ δ x, χ δ x =
      e ((∑ i, (((δ i).val : ℕ) : ℚ_[p]) * ((x i : ℤ_[p]) : ℚ_[p])) / (p : ℚ_[p]) ^ n)) →
    μ g = ∑ δ, (((p : ℂ_[p]) ^ (Fintype.card ι * n))⁻¹ *
      ∑ y : ι → ZMod (p ^ n), g (fun i => (((y i).val : ℕ) : ℤ_[p])) *
        e (-(∑ i, (((δ i).val : ℕ) : ℚ_[p]) * (((y i).val : ℕ) : ℚ_[p])) / (p : ℚ_[p]) ^ n)) *
      μ (χ δ)

def OrderTwoGrowthRestriction : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (g : LocallyConstant (Lat p ι) ℂ_[p])
    (S : Set (Lat p ι)), IsInd p g S → HasOrderTwoGrowth p μ → HasOrderTwoGrowth p (res p μ g)

def RationalValuesRestriction : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (μ : Dist p X) (g : LocallyConstant X ℂ_[p]) (S : Set X),
    IsInd p g S → Rat p μ → Rat p (res p μ g)

def FourierBoundCellRestriction : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (B : ℝ) (N : ℕ) (a : Lat p ι)
    (g : LocallyConstant (Lat p ι) ℂ_[p]), IsInd p g (cell p N a) → FT p μ B →
    FT p (res p μ g) ((p : ℝ) ^ (Fintype.card ι * N) * B)

def InvarianceRestriction : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (μ : Dist p X) (g : LocallyConstant X ℂ_[p]) (S : Set X)
    (T : X → X), IsInd p g S → (∀ x, T x ∈ S ↔ x ∈ S) → Inv p μ T → Inv p (res p μ g) T

def OrderTwoGrowthPushforward : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (μ : Dist p (Lat p ι))
    (g : LocallyConstant (Lat p ι) ℂ_[p]) (S : Set (Lat p ι)) (T : C(Lat p ι, Lat p ι')) (k : ℕ),
    IsInd p g S →
    (∀ x ∈ S, ∀ y ∈ S, ∀ m : ℕ, (∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p (m + k)) →
      ∀ j, ‖T x j - T y j‖ ≤ InvPrimePow₂ p m) →
    HasOrderTwoGrowth p μ → HasOrderTwoGrowth p (push p (res p μ g) T)

def FourierBoundPushforward : Prop :=
  ∀ (ι ι' : Type) (μ : Dist p (Lat p ι)) (T : C(Lat p ι, Lat p ι')) (B : ℝ),
    (∀ x y, T (x + y) = T x + T y) → FT p μ B → FT p (push p μ T) B

def LocalProperty : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (μ : Dist p X) (S : Set X), IsClopen S →
    (∀ x ∈ S, ∃ W : Set X, IsClopen W ∧ x ∈ W ∧
      ∀ f : LocallyConstant X ℂ_[p], (∀ y ∉ W, f y = 0) → μ f = 0) →
    ∀ f : LocallyConstant X ℂ_[p], (∀ y ∉ S, f y = 0) → μ f = 0

def VanishingOfCellVanishing : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (W : Set (Lat p ι)), IsClopen W →
    (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a ∈ W, ∀ g, IsInd p g (cell p n a) → μ g = 0) →
    ∀ f : LocallyConstant (Lat p ι) ℂ_[p], (∀ y ∉ W, f y = 0) → μ f = 0

def BoundFromIndicatorBound : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (ν : Dist p X) (R : ℝ), BddInd p ν R →
    ∀ f : LocallyConstant X ℂ_[p], (∀ x, ‖f x‖ ≤ 1) → ‖ν f‖ ≤ R

end
end AbsoluteGrothendieck.SecondMomentDistributions
