import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Statement
namespace AbsoluteGrothendieck.InertiaProjectiveLifting
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def FromExt {H0 : Subgroup (padicInertiaSubgroup p)} {E : Type} [Group E] [TopologicalSpace E] (π : E →* H0)
    (ρ : H0 →* MulAut π.ker) : Prop :=
  ∃ s : H0 →* E, Continuous s ∧ (∀ σ, π (s σ) = σ) ∧
    ∀ σ (f : π.ker), ((ρ σ f : π.ker) : E) = s σ * f * (s σ)⁻¹

def MarkedE {H0 : Subgroup (padicInertiaSubgroup p)} {E : Type} [Group E] [TopologicalSpace E] (π : E →* H0)
    {n : ℕ} (x : Fin n → π.ker) : Prop :=
  ∀ c, ∃ e : Multiplicative ℤ_[p] →* π.ker, Continuous e ∧ e (Multiplicative.ofAdd 1) = x c ∧
    ∀ g : E, ∃ f : π.ker, g * (x c : E) * g⁻¹ =
      f * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (π g : padicInertiaSubgroup p))) : E) * (f : E)⁻¹

def SecAuxiliaryStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* H0)
    (n : ℕ) (x : Fin n → π.ker),
    IsOpen (H0 : Set (padicInertiaSubgroup p)) → Continuous π → Function.Surjective π → ProP p π.ker →
    MarkedE p π x → ∀ c, ∃ ρ, FromExt p π ρ ∧ isJointlyContinuousAction p H0 π.ker ρ ∧
      Marked p ρ x ∧ AtCusp p ρ (x c)
def IndependenceStatement₂ : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* H0) (ρ ρ' : H0 →* MulAut π.ker),
    IsOpen (H0 : Set (padicInertiaSubgroup p)) → Continuous π → FromExt p π ρ → FromExt p π ρ' →
    (openSubgroupHomologyHodgeTate p H0 π.ker ρ → openSubgroupHomologyHodgeTate p H0 π.ker ρ') ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ') ∧ GaloisEigenclassElements p ρ = GaloisEigenclassElements p ρ'

def ActsOnFormByCyclotomicChar {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F)
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) : Prop :=
  ∀ (σ : H0) l l', IsHom p ⊤ l → IsHom p ⊤ l' →
    om p a b (fun z => l (ρ σ z)) (fun z => l' (ρ σ z)) = cyclotomicCharPadicInt₃ p σ * om p a b l l'

def LiftingStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), IsOpen (H0 : Set (padicInertiaSubgroup p)) → ProP p F →
    SurfSys p ⊤ g a b → isJointlyContinuousAction p H0 F ρ → ActsOnFormByCyclotomicChar p ρ a b →
    ∃ (Ph : Type) (_ : Group Ph) (_ : TopologicalSpace Ph) (_ : IsTopologicalGroup Ph)
      (_ : CompactSpace Ph) (_ : T2Space Ph) (_ : TotallyDisconnectedSpace Ph)
      (gen : Fin g × Fin 2 → Ph) (pr : Ph →* F) (ρt : H0 →* MulAut Ph)
      (e : Multiplicative ℤ_[p] →* Ph), IsSpecialLift p ρ Ph g gen pr ρt e

def ClosedCaseCyclotomicH2 : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (f : Polynomial ℤ) (d : F)
      (Th c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)), ThSpec p ρ N Th → CSpecC p N d c →
      (∀ n ∈ N, d * n ∉ GaloisEigenclassElements p ρ) → LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (Polynomial.aeval Th f * c) =
        ((f.eval 0 + f.eval 1 : ℤ) : ℂ_[p])

def UnderNoStableClassCyclotomicH2 : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    NoStableMaximalProcyclicClass p ρ → (∀ d ∈ GaloisEigenclassElements p ρ, d = 1) ∧ ∃ s : ℤ → ℕ, {k | s k ≠ 0}.Finite ∧ (∀ k, s k = s (1 - k)) ∧
      (∑ᶠ k, s k) + 2 = 2 * g ∧
      ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ Th, ThSpec p ρ N Th → ∀ k : ℤ,
        mult p N Th k = N.index * s k + (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)
def MarkedExtensionGenusZero : Prop := p ≠ 2 → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* H0)
    (n : ℕ) (x : Fin n → π.ker), IsOpen (H0 : Set (padicInertiaSubgroup p)) → Continuous π → Function.Surjective π →
    ProP p π.ker → MarkSys p (Fin.elim0 : Fin 0 → π.ker) Fin.elim0 x → MarkedE p π x →
    (∃ ρ, FromExt p π ρ) ∧ ∀ ρ, FromExt p π ρ → openSubgroupHomologyHodgeTate p H0 π.ker ρ → OnlyWeightsZeroOne p ρ ∧
      (n = 3 → ∀ c, ∃ ρ', FromExt p π ρ' ∧ AtCusp p ρ' (x c) ∧ DepthAll p ρ')
end
end AbsoluteGrothendieck.InertiaProjectiveLifting
