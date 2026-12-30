import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def isFreeProPOnPair (F : Type) [Group F] [TopologicalSpace F] (x y : F) : Prop :=
  (∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ n : ℕ, N.index = p ^ n) ∧
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ a b : P,
    ∃! f : F →* P, IsLocallyConstant f ∧ f x = a ∧ f y = b

def isJointlyContinuousAction (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) : Prop :=
  Continuous fun q : H0 × F => ρ q.1 q.2

def threeCusps {F : Type} [Group F] (x y : F) : Fin 3 → F :=
  ![x, y, (x * y)⁻¹]

def isCuspMarkedAction (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (x y : F) : Prop :=
  ∀ i : Fin 3, ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧
    e (Multiplicative.ofAdd 1) = threeCusps x y i ∧
    ∀ σ : H0, ∃ g : F, ρ σ (threeCusps x y i) =
      g * e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * g⁻¹

def isContinuousHomToCp {F : Type} [Group F] [TopologicalSpace F] (U : Subgroup F) (φ : U → ℂ_[p]) :
    Prop :=
  Continuous φ ∧ ∀ u v : U, φ (u * v) = φ u + φ v

def actionPreservesSubgroup {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] (ρ : H0 →* MulAut F)
    (H : Subgroup (padicInertiaSubgroup p)) (U : Subgroup F) : Prop :=
  ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ u : F, ρ σ u ∈ U ↔ u ∈ U

def isCyclotomicEigenHom {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (U : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : U → ℂ_[p]) :
    Prop :=
  isContinuousHomToCp p U φ ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ u : U, ∀ h : ρ σ (u : F) ∈ U,
    φ ⟨ρ σ (u : F), h⟩ =
      (rankOneBaseCp p).ι ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) ^ k : ℤ_[p]ˣ) : ℤ_[p]) *
        ((σ : padicInertiaSubgroup p) • φ u)

def openSubgroupHomologyHodgeTate (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) : Prop :=
  ∀ U : Subgroup F, IsOpen (U : Set F) →
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H U ∧
      ∀ φ : U → ℂ_[p], isContinuousHomToCp p U φ →
        ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ : Fin n → U → ℂ_[p]) (k : Fin n → ℤ),
          (∀ i, isCyclotomicEigenHom p ρ U H (k i) (ψ i)) ∧ φ = fun u => ∑ i, c i * ψ i u

def zmodPrimePowHomKernel (F : Type) [Group F] [TopologicalSpace F] (m : ℕ) : Subgroup F :=
  ⨅ f : {f : F →* Multiplicative (ZMod (p ^ m)) // IsLocallyConstant f}, f.1.ker

def isMarkedHodgeTateFreeProPAction (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    (x y : F) (ρ : H0 →* MulAut F) : Prop :=
  IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ isFreeProPOnPair p F x y ∧ isJointlyContinuousAction p H0 F ρ ∧
    isCuspMarkedAction p H0 F ρ x y ∧ openSubgroupHomologyHodgeTate p H0 F ρ

end

def hodgeTateCoversWeightsZeroOne (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F) (ρ : H0 →* MulAut F),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ (m : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : zmodPrimePowHomKernel p F m → ℂ_[p]),
      IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → φ ≠ 0 → isCyclotomicEigenHom p ρ (zmodPrimePowHomKernel p F m) H k φ →
        k = 0 ∨ k = 1

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
