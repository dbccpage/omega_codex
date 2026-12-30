import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Statement

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SchreierFreeProP : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → IsFreeProP p (⊤ : Subgroup F) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → IsFreeProP p V

def SchreierSurfaceProP : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → Surf p (⊤ : Subgroup F) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → Surf p V

def ActsOnSurfaceFormBy {F : Type} [Group F] [TopologicalSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p])
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) : Prop :=
  ∀ l l', IsHom p (⊤ : Subgroup F) l → IsHom p (⊤ : Subgroup F) l' →
    om p a b (fun x => l (φ x)) (fun x => l' (φ x)) = E m * om p a b l l'

def H2ConditionOpenSubgroup : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup F)), ProP p F → Continuous φ → IsExp p E →
    SurfSys p ⊤ g a b → ActsOnSurfaceFormBy p φ E m a b →
    ∀ V : Subgroup F, IsOpen (V : Set F) → SurfH2 p φ E m V

def SurfaceProPTraceVanishing : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]),
    Core p φ E → (∃ (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfSys p ⊤ g a b ∧ ActsOnSurfaceFormBy p φ E m a b) →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (j : ℕ) (W : Finset ℤ_[p]) (d : F),
      Triv (φ ^ p ^ j : MulAut F) N → Kills p φ E N j W →
      ∀ D c : Module.End ℚ_[p] (ContinuousPadicHoms p N), IsWeightEndomorphism p φ E N j D → IsConjugationEndomorphism p N d c →
        (∀ n ∈ N, d * n ∉ EigenclassElements p φ) →
        FiniteDimensional ℚ_[p] (ContinuousPadicHoms p N) ∧
          LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * c) = 0

def FreeProPTraceVanishing : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (m : ℤ_[p]),
    Core p φ E → IsFreeProP p (⊤ : Subgroup F) →
    ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ (j : ℕ) (W : Finset ℤ_[p]) (d : F),
      Triv (φ ^ p ^ j : MulAut F) N → Kills p φ E N j W →
      ∀ D c : Module.End ℚ_[p] (ContinuousPadicHoms p N), IsWeightEndomorphism p φ E N j D → IsConjugationEndomorphism p N d c →
        (∀ n ∈ N, d * n ∉ EigenclassElements p φ) →
        FiniteDimensional ℚ_[p] (ContinuousPadicHoms p N) ∧
          LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N) (D * (D - (m : ℚ_[p]) • 1) * c) = 0

def FreeProPGroupExists : Prop :=
  ∀ h : ℕ, ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
    (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
    (x : Fin h → (⊤ : Subgroup F)), ProP p F ∧ FreeSys p ⊤ h x

def SurfaceProPGroupExists : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
    (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
    (a b : Fin g → (⊤ : Subgroup F)), ProP p F ∧ SurfSys p ⊤ g a b

def ExistsCompleteCurveInstance : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a < b →
  ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
    (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
    (x : Fin 2 → (⊤ : Subgroup F)) (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]),
    ProP p F ∧ FreeSys p ⊤ 2 x ∧
    φ (x 0) = (x 0 : F) ^ ((1 + p ^ 2) ^ a) ∧ φ (x 1) = (x 1 : F) ^ ((1 + p ^ 2) ^ b) ∧
    E 1 = 1 + (p : ℤ_[p]) ^ 2 ∧ Core p φ E ∧
    (∀ V : Subgroup F, IsOpen (V : Set F) → IsFreeProP p V) ∧
    ∃ N : Subgroup F, N.Normal ∧ IsOpen (N : Set F) ∧ ∀ n ∈ N, (x 0 : F) * x 1 * n ∉ EigenclassElements p φ

def PoincareDualityInstanceExists : Prop :=
  ∃ (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ) (_ : IsTopologicalGroup Φ)
    (_ : CompactSpace Φ) (_ : T2Space Φ) (_ : TotallyDisconnectedSpace Φ)
    (x : Fin 2 → (⊤ : Subgroup Φ)), ProP p Φ ∧ FreeSys p ⊤ 2 x ∧
      ∃ β₀ : Φ → ZMod p,
        β₀ ((x 0 : Φ) * x 1 * (x 0 : Φ)⁻¹ * (x 1 : Φ)⁻¹) ≠ 0 ∧
        ∀ (U : Subgroup Φ) [U.Normal], IsOpen (U : Set Φ) →
          (Subgroup.normalClosure {(x 0 : Φ) * x 1 * (x 0 : Φ)⁻¹ * (x 1 : Φ)⁻¹}).topologicalClosure
            ≤ U →
          AbsoluteGrothendieck.DualityKoszulLatticeNorm.HasPoincareDualityClassAtLevel p (Subgroup.normalClosure
            {(x 0 : Φ) * x 1 * (x 0 : Φ)⁻¹ * (x 1 : Φ)⁻¹}).topologicalClosure β₀ U

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
