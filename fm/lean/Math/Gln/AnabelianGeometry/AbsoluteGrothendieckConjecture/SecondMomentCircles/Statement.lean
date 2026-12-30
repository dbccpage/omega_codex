import Mathlib

namespace AbsoluteGrothendieck.SecondMomentDistributions
open Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev Dist (X : Type) [TopologicalSpace X] := LocallyConstant X ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p]
abbrev Lat (ι : Type) := ι → ℤ_[p]

def IsInd {X : Type} [TopologicalSpace X] (f : LocallyConstant X ℂ_[p]) (S : Set X) : Prop :=
  ∀ x, (x ∈ S → f x = 1) ∧ (x ∉ S → f x = 0)

def U2 : Set ℤ_[p] := {u | ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)}

def cell {ι : Type} (n : ℕ) (a : Lat p ι) : Set (Lat p ι) :=
  {x | ∀ i, ‖x i - a i‖ ≤ (p : ℝ) ^ (-(n : ℤ))}

def HasOrderTwoGrowth {ι : Type} (μ : Dist p (Lat p ι)) : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ) (a : Lat p ι) f, IsInd p f (cell p n a) → ‖μ f‖ ≤ (p : ℝ) ^ (2 * n + c)

def FT {ι : Type} (μ : Dist p (Lat p ι)) (B : ℝ) : Prop :=
  ∀ ψ : LocallyConstant (Lat p ι) ℂ_[p], ψ 0 = 1 → (∀ x y, ψ (x + y) = ψ x * ψ y) → ‖μ ψ‖ ≤ B

def Rat {X : Type} [TopologicalSpace X] (μ : Dist p X) : Prop :=
  ∀ f S, IsInd p f S → μ f ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])

def Inv {X : Type} [TopologicalSpace X] (μ : Dist p X) (T : X → X) : Prop :=
  ∀ f g : LocallyConstant X ℂ_[p], (∀ x, g x = f (T x)) → μ g = μ f

def Sc {ι : Type} (μ : Dist p (Lat p ι)) : Prop := ∀ b ∈ U2 p, Inv p μ (fun x => b • x)

def VanishingOfOrderTwoGrowth : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (B : ℝ) (Φ : Lat p ι →ₗ[ℤ_[p]] Lat p ι)
    (lam : Fin 3 → Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (u : Fin 3 → ℤ_[p]),
    (∀ x i, ‖Φ x i - x i‖ < 1) → (∀ j x, lam j (Φ x) = u j * lam j x) → (∀ j, u j ∈ U2 p) →
    Function.Injective u → HasOrderTwoGrowth p μ → FT p μ B → Rat p μ → Inv p μ Φ → Sc p μ →
    ∀ f : LocallyConstant (Lat p ι) ℂ_[p], (∀ x, (∃ j, lam j x = 0) → f x = 0) → μ f = 0

def SharpPrincipalUnitMassBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (Φ : Module.End ℤ_[p] (Lat p ι))
    (S : Finset ℤ_[p]) (u u' : ℤ_[p]) (K κ : ℕ) (s s' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (G : Type) [Group G] [Finite G] (ρ : G →* Module.End ℤ_[p] (Lat p ι)),
    (∀ v ∈ S, v ∈ U2 p) → aeval Φ (∏ v ∈ S, (X - C v)) = 0 → u ∈ S → u' ∈ S →
    ‖u - u'‖ = (p : ℝ) ^ (-(K : ℤ)) → 2 ≤ κ → κ ≤ K →
    (∀ x, s (Φ x) = u * s x) → (∀ x, s' (Φ x) = u' * s' x) →
    (∀ x, ‖s x - s' x‖ ≤ (p : ℝ) ^ (-(κ : ℤ))) →
    (∀ g, ρ g * Φ = Φ * ρ g) → (∀ g x, s (ρ g x) = s x) → (∀ g x, s' (ρ g x) = s' x) →
    (∀ g, Inv p μ (ρ g)) →
    (∀ g x, s' x ∈ U2 p → aeval Φ ((X - C u) * (X - C u')) x = 0 → ρ g x = x → g = 1) →
    HasOrderTwoGrowth p μ → FT p μ 1 → Rat p μ → Inv p μ Φ → Sc p μ →
    ∀ f, IsInd p f {x | s' x ∈ U2 p} →
      ‖μ f‖ ≤ (p : ℝ) ^ (3 + K - κ) * ‖((Nat.card G : ℕ) : ℚ_[p])‖

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def IsHom (U : Subgroup F) (lam : F → ℤ_[p]) : Prop :=
  ContinuousOn lam U ∧ ∀ x ∈ U, ∀ y ∈ U, lam (x * y) = lam x + lam y

def NN (n : ℕ) (V : Subgroup F) : Set F :=
  {x | x ∈ V ∧ ∀ lam, IsHom p V lam → ‖lam x‖ ≤ (p : ℝ) ^ (-(n : ℤ))}

def LevelKernelClosure (n : ℕ) (V : Subgroup F) : Subgroup F := Subgroup.closure (NN p n V)

def Keeps (T : F → F) (V : Subgroup F) : Prop := ∀ x, T x ∈ V ↔ x ∈ V

def ProP (F : Type) [Group F] [TopologicalSpace F] : Prop :=
  ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ n : ℕ, N.index = p ^ n

def HasAbelianisationCoordinates (V : Subgroup F) : Prop :=
  (∃ (h : ℕ) (π : Fin h → F → ℤ_[p]), (∀ i, IsHom p V (π i)) ∧
    (∀ a : Fin h → ℤ_[p], ∃ x ∈ V, ∀ i, π i x = a i) ∧
    ∀ lam, IsHom p V lam → ∃ c : Fin h → ℤ_[p], ∀ x ∈ V, lam x = ∑ i, c i * π i x) ∧
  ∀ (n : ℕ) (t : V →* Multiplicative (ZMod (p ^ n))), IsLocallyConstant t →
    ∀ x : V, (x : F) ∈ NN p n V → t x = 1

def Fr (V : Subgroup F) : Prop :=
  ∀ (k : ℕ), ∀ x ∈ V, x ∉ NN p 1 V → ∀ g ∈ V,
    (∀ lam, IsHom p (Subgroup.closure ({x} ∪ NN p k V)) lam → lam (g * x * g⁻¹) = lam x) →
    g ∈ Subgroup.closure ({x} ∪ NN p k V)

def HasOrderTwoGrowthOnCosets (Q : Dist p F) (V : Subgroup F) : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ), ∀ d ∈ V, ∀ f, IsInd p f {x | d⁻¹ * x ∈ NN p n V} →
    ‖(V.index : ℂ_[p]) * Q f‖ ≤ (p : ℝ) ^ (2 * n + c)

def HasIntegralCharacterTransforms (Q : Dist p F) (V : Subgroup F) : Prop :=
  ∀ ψ : LocallyConstant F ℂ_[p], (∀ x ∉ V, ψ x = 0) → ψ 1 = 1 →
    (∀ x ∈ V, ∀ y ∈ V, ψ (x * y) = ψ x * ψ y) → ‖(V.index : ℂ_[p]) * Q ψ‖ ≤ 1

def HypPow (Q : Dist p F) : Prop :=
  ∀ (N : Subgroup F), IsOpen (N : Set F) → ∀ d ∈ Subgroup.normalizer (N : Set F), ∀ b : ℕ, b.Coprime p →
    ∀ f g, IsInd p f {x | d⁻¹ * x ∈ N} → IsInd p g {x | (d ^ b)⁻¹ * x ∈ N} → Q g = Q f

def HasPrincipalUnitEigenvalues (φ : MulAut F) (V : Subgroup F) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, Keeps (φ ^ p ^ (n + c) : MulAut F) V ∧
    ∃ S : Finset ℤ_[p], (∀ v ∈ S, v ∈ U2 p) ∧ ∀ lam, IsHom p (LevelKernelClosure p n V) lam → ∀ x ∈ NN p n V,
      (aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] (φ ^ p ^ (n + c) : MulAut F) :
        Module.End ℤ_[p] (F → ℤ_[p])) (∏ v ∈ S, (X - C v))) lam x = 0

def EigenclassElements (φ : MulAut F) : Set F :=
  {d | ∀ V : Subgroup F, IsOpen (V : Set F) → d ∈ V → ∃ (j : ℕ) (u : ℤ_[p]),
    Keeps (φ ^ p ^ j : MulAut F) V ∧ ∀ lam, IsHom p V lam → lam ((φ ^ p ^ j) d) = u * lam d}

def SurfSys (V : Subgroup F) (g : ℕ) (a b : Fin g → V) : Prop :=
  2 ≤ g ∧ (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1 ∧
    ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α β : Fin g → P,
      (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1 →
      ∃! t : V →* P, IsLocallyConstant t ∧ (∀ i, t (a i) = α i) ∧ ∀ i, t (b i) = β i

def Surf (V : Subgroup F) : Prop := ∃ (g : ℕ) (a b : Fin g → V), SurfSys p V g a b

def FreeSys (V : Subgroup F) (h : ℕ) (a : Fin h → V) : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : Fin h → P,
    ∃! t : V →* P, IsLocallyConstant t ∧ ∀ i, t (a i) = α i

def IsFreeProP (V : Subgroup F) : Prop := ∃ (h : ℕ) (a : Fin h → V), FreeSys p V h a
end Group

def SecondMomentOnCircles : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (Q : Dist p F), Continuous φ → ProP p F →
    (∀ V : Subgroup F, IsOpen (V : Set F) →
      HasAbelianisationCoordinates p V ∧ Fr p V ∧ HasOrderTwoGrowthOnCosets p Q V ∧ HasIntegralCharacterTransforms p Q V ∧ HasPrincipalUnitEigenvalues p φ V) →
    Rat p Q → HypPow p Q → Inv p Q φ → (∀ g : F, Inv p Q fun x => g * x * g⁻¹) →
    ∀ f : LocallyConstant F ℂ_[p], (∀ d ∈ EigenclassElements p φ, f d = 0) → Q f = 0

def SurfaceGroupSecondMoment : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], (∀ V : Subgroup F, IsOpen (V : Set F) → Surf p V) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Fr p V

def FreenessStatement : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], (∀ V : Subgroup F, IsOpen (V : Set F) → IsFreeProP p V) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Fr p V

def PresentationImpHypotheses : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], (∀ V : Subgroup F, IsOpen (V : Set F) → Surf p V ∨ IsFreeProP p V) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Fr p V

def SecondMomentProPSurfaceGroup : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (Q : Dist p F), Continuous φ → ProP p F →
    (∀ V : Subgroup F, IsOpen (V : Set F) → Surf p V ∧ HasOrderTwoGrowthOnCosets p Q V ∧ HasIntegralCharacterTransforms p Q V ∧ HasPrincipalUnitEigenvalues p φ V) →
    Rat p Q → HypPow p Q → Inv p Q φ → (∀ g : F, Inv p Q fun x => g * x * g⁻¹) →
    ∀ f : LocallyConstant F ℂ_[p], (∀ d ∈ EigenclassElements p φ, f d = 0) → Q f = 0

def OrderTwoGrowthExample : Prop :=
  ∃ (μ : Dist p (Lat p (Fin 3))) (B : ℝ) (Φ : Lat p (Fin 3) →ₗ[ℤ_[p]] Lat p (Fin 3))
    (lam : Fin 3 → Lat p (Fin 3) →ₗ[ℤ_[p]] ℤ_[p]) (u : Fin 3 → ℤ_[p]),
    (∀ x i, ‖Φ x i - x i‖ < 1) ∧ (∀ j x, lam j (Φ x) = u j * lam j x) ∧ (∀ j, u j ∈ U2 p) ∧
    Function.Injective u ∧ HasOrderTwoGrowth p μ ∧ FT p μ B ∧ Rat p μ ∧ Inv p μ Φ ∧ Sc p μ ∧ (∀ j, lam j ≠ 0) ∧
    ∃ f : LocallyConstant (Lat p (Fin 3)) ℂ_[p], (∀ x, (lam 0 x = 0 ∨ lam 1 x = 0) → f x = 0) ∧
      μ f ≠ 0

def CounterexampleWithoutOrderTwoGrowth : Prop :=
  ∃ (μ : Dist p (Lat p (Fin 3))) (B : ℝ) (Φ : Lat p (Fin 3) →ₗ[ℤ_[p]] Lat p (Fin 3))
    (lam : Fin 3 → Lat p (Fin 3) →ₗ[ℤ_[p]] ℤ_[p]) (u : Fin 3 → ℤ_[p]),
    (∀ x i, ‖Φ x i - x i‖ < 1) ∧ (∀ j x, lam j (Φ x) = u j * lam j x) ∧ (∀ j, u j ∈ U2 p) ∧
    Function.Injective u ∧ FT p μ B ∧ Rat p μ ∧ Inv p μ Φ ∧ Sc p μ ∧
    ∃ f : LocallyConstant (Lat p (Fin 3)) ℂ_[p], (∀ x, (∃ j, lam j x = 0) → f x = 0) ∧ μ f ≠ 0

def SharpMassBoundExample : Prop :=
  ∀ K κ : ℕ, 2 ≤ κ → κ < K →
  ∃ (μ : Dist p (Lat p (Fin 2))) (Φ : Module.End ℤ_[p] (Lat p (Fin 2)))
    (S : Finset ℤ_[p]) (u u' : ℤ_[p]) (s s' : Lat p (Fin 2) →ₗ[ℤ_[p]] ℤ_[p]),
    (∀ v ∈ S, v ∈ U2 p) ∧ aeval Φ (∏ v ∈ S, (X - C v)) = 0 ∧ u ∈ S ∧ u' ∈ S ∧
    ‖u - u'‖ = (p : ℝ) ^ (-(K : ℤ)) ∧
    (∀ x, s (Φ x) = u * s x) ∧ (∀ x, s' (Φ x) = u' * s' x) ∧
    (∀ x, ‖s x - s' x‖ ≤ (p : ℝ) ^ (-(κ : ℤ))) ∧
    HasOrderTwoGrowth p μ ∧ FT p μ 1 ∧ Rat p μ ∧ Inv p μ Φ ∧ Sc p μ ∧
    ∃ f, IsInd p f {x | s' x ∈ U2 p} ∧ ‖μ f‖ = (p : ℝ) ^ 2

def SharpMassBoundFailsWithoutFreeness : Prop :=
  ∀ K κ N : ℕ, 2 ≤ κ → κ < K → 1 + K - κ < N →
  ∃ (μ : Dist p (Lat p (Fin 2))) (Φ : Module.End ℤ_[p] (Lat p (Fin 2)))
    (S : Finset ℤ_[p]) (u u' : ℤ_[p]) (s s' : Lat p (Fin 2) →ₗ[ℤ_[p]] ℤ_[p]),
    (∀ v ∈ S, v ∈ U2 p) ∧ aeval Φ (∏ v ∈ S, (X - C v)) = 0 ∧ u ∈ S ∧ u' ∈ S ∧
    ‖u - u'‖ = (p : ℝ) ^ (-(K : ℤ)) ∧
    (∀ x, s (Φ x) = u * s x) ∧ (∀ x, s' (Φ x) = u' * s' x) ∧
    (∀ x, ‖s x - s' x‖ ≤ (p : ℝ) ^ (-(κ : ℤ))) ∧
    (∀ g : Multiplicative (ZMod (p ^ N)),
      ((1 : Multiplicative (ZMod (p ^ N)) →* Module.End ℤ_[p] (Lat p (Fin 2))) g) * Φ =
        Φ * (1 : Multiplicative (ZMod (p ^ N)) →* Module.End ℤ_[p] (Lat p (Fin 2))) g) ∧
    HasOrderTwoGrowth p μ ∧ FT p μ 1 ∧ Rat p μ ∧ Inv p μ Φ ∧ Sc p μ ∧
    ∃ f, IsInd p f {x | s' x ∈ U2 p} ∧
      (p : ℝ) ^ (3 + K - κ) * ‖((Nat.card (Multiplicative (ZMod (p ^ N))) : ℕ) : ℚ_[p])‖ < ‖μ f‖

end
end AbsoluteGrothendieck.SecondMomentDistributions
