import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def isCompatiblePrimitiveRootSystem₂ (ζ : ℕ → ℂ_[p]) : Prop :=
  ∀ n : ℕ, IsPrimitiveRoot (ζ n) (p ^ n) ∧ ζ (n + 1) ^ p = ζ n

def jacobiSumWeight (n : ℕ) (h : ℤ_[p]) (a : Fin 3 → ZMod (p ^ n)) : ℤ :=
  -1 + (∑ i, (((PadicInt.toZModPow n h : ZMod (p ^ n)) * a i).val : ℤ)) / ((p : ℤ) ^ n)

def hasJacobiSumWeights {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (x y : F) (ζ : ℕ → ℂ_[p]) (h : ℤ_[p]ˣ) : Prop :=
  ∀ (n : ℕ) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (a : Fin 3 → ZMod (p ^ n)),
    IsLocallyConstant ψ → (∀ v, ψ v ^ (p ^ n) = 1) → (∀ i, a i ≠ 0) →
    (∀ i, ((ψ ⟨threeCusps x y i, Subgroup.mem_top _⟩ : ℂ_[p]ˣ) : ℂ_[p]) = ζ n ^ (a i).val) →
      HasCohomologyWeights p ρ ⊤ ψ 1 ![jacobiSumWeight p n (h : ℤ_[p]) a]

def jacobiSumWeights : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F) (ρ : H0 →* MulAut F),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ → ∀ ζ : ℕ → ℂ_[p], isCompatiblePrimitiveRootSystem₂ p ζ →
      ∃! h : ℤ_[p]ˣ, hasJacobiSumWeights p ρ x y ζ h

def secondDerivedClosure (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] : Subgroup F :=
  (derivedSeries F 2).topologicalClosure

instance w20_F2_normal (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] :
    (secondDerivedClosure F).Normal := by
  have := derivedSeries_normal F 2
  exact Subgroup.is_normal_topologicalClosure _

def conjugateModSecondDerived : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F)
    (ρ ρ' : H0 →* MulAut F),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ → isMarkedHodgeTateFreeProPAction p H0 F x y ρ' →
    ∀ (ζ : ℕ → ℂ_[p]) (h : ℤ_[p]ˣ), isCompatiblePrimitiveRootSystem₂ p ζ →
      hasJacobiSumWeights p ρ x y ζ h → hasJacobiSumWeights p ρ' x y ζ h →
      ∃ α : (F ⧸ secondDerivedClosure F) ≃* (F ⧸ secondDerivedClosure F), Continuous α ∧ Continuous α.symm ∧
        (∀ i : Fin 3, ∃ u : F ⧸ secondDerivedClosure F,
          α (threeCusps x y i : F ⧸ secondDerivedClosure F) = u * (threeCusps x y i : F ⧸ secondDerivedClosure F) * u⁻¹) ∧
        ∃ g : H0 → F, ∀ (σ : H0) (f f' : F), α (f : F ⧸ secondDerivedClosure F) = (f' : F ⧸ secondDerivedClosure F) →
          α (ρ σ f : F ⧸ secondDerivedClosure F) =
            (g σ : F ⧸ secondDerivedClosure F) * (ρ' σ f' : F ⧸ secondDerivedClosure F) * (g σ : F ⧸ secondDerivedClosure F)⁻¹

def markedExtensionSplits : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] (N : Subgroup E) [TotallyDisconnectedSpace N]
    (π : E →* H0) (x y : N),
    IsOpen (H0 : Set (padicInertiaSubgroup p)) → IsClosed (N : Set E) → Continuous π →
    Function.Surjective π → π.ker = N → isFreeProPOnPair p N x y →
    (∀ i : Fin 3, ∃ e : Multiplicative ℤ_[p] →* N, Continuous e ∧
      e (Multiplicative.ofAdd 1) = threeCusps x y i ∧
      ∀ g : E, ∃ f : N, g * (threeCusps x y i : E) * g⁻¹ =
        (f : E) * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (π g : padicInertiaSubgroup p))) : E) * (f : E)⁻¹) →
    ∃ s : H0 →* E, Continuous s ∧ ∀ σ, π (s σ) = σ

def markedExtensionFromAction : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] (N : Subgroup E) [TotallyDisconnectedSpace N]
    (π : E →* H0) (x y : N),
    IsOpen (H0 : Set (padicInertiaSubgroup p)) → IsClosed (N : Set E) → Continuous π →
    Function.Surjective π → π.ker = N → isFreeProPOnPair p N x y →
    (∀ i : Fin 3, ∃ e : Multiplicative ℤ_[p] →* N, Continuous e ∧
      e (Multiplicative.ofAdd 1) = threeCusps x y i ∧
      ∀ g : E, ∃ f : N, g * (threeCusps x y i : E) * g⁻¹ =
        (f : E) * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (π g : padicInertiaSubgroup p))) : E) * (f : E)⁻¹) →
    ∃ (s : H0 →* E) (ρ : H0 →* MulAut N), Continuous s ∧ (∀ σ, π (s σ) = σ) ∧
      (∀ σ (f : N), ((ρ σ f : N) : E) = s σ * (f : E) * (s σ)⁻¹) ∧
      isJointlyContinuousAction p H0 N ρ ∧ isCuspMarkedAction p H0 N ρ x y

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity
