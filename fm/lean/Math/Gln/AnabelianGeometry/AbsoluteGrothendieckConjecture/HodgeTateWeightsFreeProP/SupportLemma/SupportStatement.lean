import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def zmodPowHomKernelInf {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (n : ℕ) : Subgroup V :=
  ⨅ f : {f : V →* Multiplicative (ZMod (p ^ n)) // IsLocallyConstant f}, f.1.ker

def secondMomentCosetSum {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (V' : Subgroup F) (N N' : ℕ) (a : F) : ℂ_[p] :=
  open Classical in
  ∑ᶠ c : V' ⧸ zmodPowHomKernelInf p V' N',
    if ((Quotient.out c : V') : F) * a⁻¹ ∈ zmodPrimePowHomKernel p F N then weightQuadraticFourier p ρ V' N' (Quotient.out c)
    else 0

def abelianizationCoordinates : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∃ α β : F → ℤ_[p], IsContinuousPadicAddHom p α ∧ IsContinuousPadicAddHom p β ∧ α x = 1 ∧ α y = 0 ∧ β x = 0 ∧ β y = 1

def secondMomentLevelSum : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ n N : ℕ, n ≤ N → ∀ v : V,
      weightQuadraticFourier p ρ V n v =
        ∑ᶠ c : zmodPowHomKernelInf p V n ⧸ (zmodPowHomKernelInf p V N).subgroupOf (zmodPowHomKernelInf p V n),
          weightQuadraticFourier p ρ V N (v * ((Quotient.out c : zmodPowHomKernelInf p V n) : V))

def secondMomentSubgroupAverage : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ δ : F →* Multiplicative ℤ_[p], Continuous δ →
      (IsUnit (Multiplicative.toAdd (δ x)) ∨ IsUnit (Multiplicative.toAdd (δ y))) →
      ∀ m N N' : ℕ, m ≤ N → N ≤ N' → ∀ a : F, a ∈ kerModPPow p δ N →
        weightQuadraticFourier p ρ ⊤ N ⟨a, Subgroup.mem_top a⟩ =
          ((p : ℂ_[p]) ^ m)⁻¹ * secondMomentCosetSum p ρ (kerModPPow p δ m) N N' a

def secondMomentCosetSumDecay : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ α : F → ℤ_[p], IsContinuousPadicAddHom p α → α x = 1 → α y = 0 →
    ∀ δ : F →* Multiplicative ℤ_[p], Continuous δ →
      (IsUnit (Multiplicative.toAdd (δ x)) ∨ IsUnit (Multiplicative.toAdd (δ y))) →
      ∀ n : ℕ, 1 ≤ n →
      (∀ i : Fin 3, ¬ (p : ℤ_[p]) ^ n ∣ Multiplicative.toAdd (δ (threeCusps x y i))) →
      ∀ a : F, a ∈ kerModPPow p δ (3 * n) → ¬ (p : ℤ_[p]) ^ n ∣ α a →
        ∃ C : ℝ, ∀ N' : ℕ, 3 * n ≤ N' →
          ‖secondMomentCosetSum p ρ (kerModPPow p δ (2 * n)) (3 * n) N' a‖ ≤ (p : ℝ) ^ (C - (N' : ℝ))

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
