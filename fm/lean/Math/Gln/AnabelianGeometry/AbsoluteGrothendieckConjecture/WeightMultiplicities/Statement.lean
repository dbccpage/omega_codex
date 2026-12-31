import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Statement
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Unif {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) (s : ℤ → ℕ) : Prop := by
  classical exact
  ∀ V M : Subgroup F, IsOpen (V : Set F) → IsOpen (M : Set F) → M.Normal → M ≤ V →
    ∀ ψ : V →* ℂ_[p]ˣ, (∀ m : V, (m : F) ∈ M → ψ m = 1) → ∀ Th, ThSpec p ρ M Th → ∀ k : ℤ,
      Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) =
        V.index * s k + (if ψ = 1 then (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) else 0)

def ZerosStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    ∀ s : ℤ → ℕ, {k | s k ≠ 0}.Finite → Unif p ρ s → 1 ≤ s 0

def WeightTheoremNoStableClass : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    NoStableMaximalProcyclicClass p ρ → (∀ d ∈ GaloisEigenclassElements p ρ, d = 1) ∧ (∃ s : ℤ → ℕ, {k | s k ≠ 0}.Finite ∧ (∀ k, s k = s (1 - k)) ∧
      (∑ᶠ k, s k) + 2 = 2 * g ∧ 1 ≤ s 0 ∧ Unif p ρ s) ∧ (g = 2 → OnlyWeightsZeroOne p ρ) ∧
      ∀ V : Subgroup F, IsOpen (V : Set F) → (∀ Th, ThSpec p ρ V Th → ∀ k : ℤ, k ≠ 0 → k ≠ 1 →
        mult p V Th k = 0) → OnlyWeightsZeroOne p ρ

def MayerVietorisWeights : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (k r : ℕ) (z : Fin k → F) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (a a' : Fin k → F)
      (gv nv : Fin r → ℕ) (α' β' : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v),
      GraphOf p x z D o t a a' gv nv α' β' y → (∀ s, MaxCyc (z s) ∧ WtC p ρ (z s) 1) →
      (∀ v, ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut (D v)),
        TwistOn p ρ (D v) H1 h f ρ1 ∧ MarkedGaloisHypotheses p H1 (D v) ρ1 (α' v) (β' v) (y v) ∧ (gv v = 0 ∨ OnlyWeightsZeroOne p ρ1)) →
      OnlyWeightsZeroOne p ρ

def NonzeroWeightsAtLeastThreeCusps : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → 3 ≤ n → ∀ (m : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ m) → ∀ k : ℤ, k ≠ 0 →
    ∃ ν : Fin n → ZMod (p ^ m) → ℤ, (∀ c, ν c 0 = 0) ∧
      ∀ (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (τ : Fin n → ZMod (p ^ m)) (M : Subgroup F),
        IsOpen (M : Set F) → M.Normal → (∀ v : (⊤ : Subgroup F), (v : F) ∈ M → ψ v = 1) →
        (∀ c, (ψ ⟨x c, Subgroup.mem_top _⟩ : ℂ_[p]) = ζ ^ (τ c).val) →
        ∀ Th Th1, ThSpec p ρ M Th → ThSpec p ρ ⊤ Th1 →
          (p : ℤ) ^ m * Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M ⊤ ψ :
            Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) = (p : ℤ) ^ m * mult p (⊤ : Subgroup F) Th1 k + ∑ c, ν c (τ c)

def NondegenerateOneRelatorIsSurfaceGroup : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (d : ℕ) (v : Fin d → (⊤ : Subgroup F)) (r : F)
    (ε₁ : Fin d → F → ZMod p) (ε₂ : Fin d → Fin d → F → ZMod p), ProP p F → FreeSys p ⊤ d v → 2 ≤ d →
    AbsoluteGrothendieck.DualityKoszulLatticeNorm.IsDualCharacterFamily p d v ε₁ → AbsoluteGrothendieck.DualityKoszulLatticeNorm.IsUnitriangularCoordFamily p d v ε₁ ε₂ → (∀ l, IsHom p ⊤ l → l r = 0) →
    IsUnit (Matrix.of fun i j => ε₂ i j r).det →
    ∃ (g : ℕ) (α β : Fin g → F), MarkSys p α β ![r⁻¹]
end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups
