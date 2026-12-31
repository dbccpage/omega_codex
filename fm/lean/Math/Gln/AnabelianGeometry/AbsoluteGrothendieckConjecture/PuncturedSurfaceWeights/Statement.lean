import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.TraceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.Defs
namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def rel {G : Type} [Group G] {g n : ℕ} (α β : Fin g → G) (x : Fin n → G) : G :=
  (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod * (List.ofFn x).prod

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g n : ℕ}
def MarkSys (α β : Fin g → F) (x : Fin n → F) : Prop :=
  1 ≤ n ∧ 3 ≤ 2 * g + n ∧ rel α β x = 1 ∧
    ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ (a b : Fin g → P) (ξ : Fin n → P),
      rel a b ξ = 1 → ∃! t : F →* P, IsLocallyConstant t ∧ (∀ i, t (α i) = a i) ∧
        (∀ i, t (β i) = b i) ∧ ∀ c, t (x c) = ξ c
def Cusp (x : Fin n → F) : Set F := {d | ∃ c t, d ∈ Cyc (t * x c * t⁻¹)}
variable {H0 : Subgroup (padicInertiaSubgroup p)}
def Marked (ρ : H0 →* MulAut F) (x : Fin n → F) : Prop :=
  ∀ c, ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = x c ∧
    ∀ σ : H0, ∃ t : F, ρ σ (x c) = t * e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * t⁻¹
def NoStableNoncuspidalClass (ρ : H0 →* MulAut F) (x : Fin n → F) : Prop :=
  ∀ c : F, MaxCyc c → c ∉ Cusp x → ¬ ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
    H ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc c (ρ σ c)
def OnlyWeightsZeroOne (ρ : H0 →* MulAut F) : Prop :=
  ∀ (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : V → ℂ_[p]), IsOpen (V : Set F) →
    IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → φ ≠ 0 → isCyclotomicEigenHom p ρ V H k φ → k = 0 ∨ k = 1
end

def MarkedGaloisHypotheses (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ρ : H0 →* MulAut F) {g n : ℕ} (α β : Fin g → F) (x : Fin n → F) : Prop :=
  GalHyp p H0 F ρ ∧ MarkSys p α β x ∧ Marked p ρ x

def OrthogonalProcyclicSharpCount : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.orthogonalProcyclicHypotheses p g a b c → k + 3 ≤ 3 * g

def TreeReducedNoFixedVertex : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.orthogonalProcyclicHypotheses p g a b c →
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : CompactSpace V) (_ : T2Space V)
      (_ : TotallyDisconnectedSpace V) (_ : MulAction F V) (_ : ContinuousSMul F V)
      (o t : AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.procyclicCosetSpace c → V), AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.isProfiniteTreeModP p c V o t ∧ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.isReducedTree c V o t ∧
        ∀ v : V, ∃ z : F, z • v ≠ v

def SupportFinitelyManyProcyclic : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∃ (k : ℕ) (c : Fin k → F), k + 6 ≤ 6 * (2 * g + n - 1) ∧ (∀ i, MaxCyc (c i) ∧
      ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
        ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc (c i) (ρ σ (c i))) ∧ GaloisEigenclassElements p ρ ⊆ Cusp c ∪ {1}
def CuspSupportOfNoStableClass : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    NoStableNoncuspidalClass p ρ x → GaloisEigenclassElements p ρ ⊆ Cusp x
def CuspSupportTripod : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    g = 0 → n = 3 → GaloisEigenclassElements p ρ ⊆ Cusp x

def pj {F : Type} [Group F] [TopologicalSpace F] (M V : Subgroup F) (ψ : V →* ℂ_[p]ˣ)
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (j : ℕ) : ℂ_[p] :=
  ∑ᶠ k : ℤ, (k : ℂ_[p]) ^ j * (Module.finrank ℂ_[p]
    (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) : ℂ_[p])

open scoped Classical in
def OneDistributionPerCusp (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ρ : H0 →* MulAut F) {n : ℕ} (x : Fin n → F) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ e : Fin n → Multiplicative ℤ_[p] →* F, (∀ c, Continuous (e c)) →
    (∀ c, e c (Multiplicative.ofAdd 1) = x c) → ∃ κ : Fin n → Dist p ℤ_[p],
    ∀ V M : Subgroup F, IsOpen (V : Set F) → IsOpen (M : Set F) → M.Normal → M ≤ V →
      ∀ ψ : V →* ℂ_[p]ˣ, (∀ m : V, (m : F) ∈ M → ψ m = 1) → ∀ Th, ThSpec p ρ M Th →
      ∀ h : Fin n → LocallyConstant ℤ_[p] ℂ_[p],
        (∀ c a, h c a = ∑ᶠ q : F ⧸ V,
          if hv : (Quotient.out q)⁻¹ * e c (Multiplicative.ofAdd a) * Quotient.out q ∈ V then
            (((ψ ⟨_, hv⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) - 1 else 0) →
        pj p M V ψ Th j = pj p M V 1 Th j + ∑ c, κ c (h c)

def UniformWeightsOpenGroups (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ρ : H0 →* MulAut F) {n : ℕ} (x : Fin n → F) : Prop :=
  ∀ V N : Subgroup F, IsOpen (V : Set F) → IsOpen (N : Set F) → N ≤ V →
    (∀ d ∈ Cusp x, d ∈ V → d ∈ N) → ∀ ThV ThN, ThSpec p ρ V ThV → ThSpec p ρ N ThN → ∀ k : ℤ,
      mult p N ThN k + (if k = 0 then N.relIndex V else 0) =
        N.relIndex V * mult p V ThV k + (if k = 0 then 1 else 0)

def UniformWeightsOfCuspSupport : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → OneDistributionPerCusp p H0 F ρ x ∧ UniformWeightsOpenGroups p H0 F ρ x ∧ (g = 0 → OnlyWeightsZeroOne p ρ)
def UniformWeightsOfNoStableClass : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    NoStableNoncuspidalClass p ρ x → OneDistributionPerCusp p H0 F ρ x ∧ UniformWeightsOpenGroups p H0 F ρ x ∧ (g = 0 → OnlyWeightsZeroOne p ρ)
def TripodWeightsZeroOne : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (x y : F) (ρ : H0 →* MulAut F),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ → OnlyWeightsZeroOne p ρ
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights
