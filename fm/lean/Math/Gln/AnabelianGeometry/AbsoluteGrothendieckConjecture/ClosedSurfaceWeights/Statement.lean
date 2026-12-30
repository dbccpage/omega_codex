import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
noncomputable section
variable (p : ℕ) [Fact p.Prime]
section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def Cyc (c : F) : Subgroup F := (Subgroup.zpowers c).topologicalClosure
def MaxCyc (c : F) : Prop := c ≠ 1 ∧ ∀ c' : F, Cyc c ≤ Cyc c' → Cyc c' ≤ Cyc c
def ConjCyc (c c' : F) : Prop := ∃ t : F, Cyc c' = Cyc (t * c * t⁻¹)
def IsLift (W : Subgroup F) (c y : F) : Prop := ∃ t : F, Cyc y = Cyc (t * c * t⁻¹) ⊓ W
def Orth {W : Subgroup F} {g : ℕ} (a b : Fin g → W) (y y' : F) : Prop :=
  ∀ l, IsHom p W l → (∀ l', IsHom p W l' → om p a b l l' = l' y) → l y' = 0
end

def OrthogonalProcyclicFiniteness : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    ProP p F → SurfSys p ⊤ g a b → (∀ i, MaxCyc (c i)) → (∀ i j, i ≠ j → ¬ ConjCyc (c i) (c j)) →
    (∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → ∀ (g' : ℕ) (a' b' : Fin g' → W),
      SurfSys p W g' a' b' → ∀ i j y y', IsLift W (c i) y → IsLift W (c j) y' → Orth p a' b' y y') →
    k + 2 ≤ 4 * g

def ExistsOrthogonalFamily : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → ∀ (W : Subgroup F), IsOpen (W : Set F) →
    ∀ (g : ℕ) (a b : Fin g → W), SurfSys p W g a b → ∀ y ∈ W,
      ∃ l, IsHom p W l ∧ ∀ l', IsHom p W l' → om p a b l l' = l' y

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def NoStableMaximalProcyclicClass (ρ : H0 →* MulAut F) : Prop :=
  ∀ c : F, MaxCyc c → ¬ ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
    ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc c (ρ σ c)
def mult (N : Subgroup F) (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (k : ℤ) : ℕ :=
  Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]))
end

def U0core : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
      [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
      (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph),
      IsSpecialLift p ρ Ph g gen pr ρt e → NoStableMaximalProcyclicClass p ρ →
    (∀ d ∈ GaloisEigenclassElements p ρ, d = 1) ∧ ∃ s : ℤ → ℕ, {k | s k ≠ 0}.Finite ∧ (∀ k, s k = s (1 - k)) ∧
      ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∀ Th, ThSpec p ρ N Th → ∀ k : ℤ,
        mult p N Th k = N.index * s k + (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)

def UniformWeightsOfFiniteness : Prop := OrthogonalProcyclicFiniteness p → U0core p

def UniformNonzeroWeights : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHyp p H0 F ρ →
    ∀ V N : Subgroup F, IsOpen (V : Set F) → IsOpen (N : Set F) → N ≤ V → (∀ d ∈ GaloisEigenclassElements p ρ, d ∈ V → d ∈ N) →
      ∀ ThV ThN, ThSpec p ρ V ThV → ThSpec p ρ N ThN → ∀ k : ℤ, k ≠ 0 →
        mult p N ThN k = N.relIndex V * mult p V ThV k

def Iso {F : Type} [Group F] [TopologicalSpace F] (M V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) :
    Submodule ℂ_[p] (ContinuousPadicComplexHoms p M) where
  carrier := {φ | ∀ (v : V) (x y : M), (y : F) = v * x * (v : F)⁻¹ →
    (φ : M → ℂ_[p]) y = (ψ v : ℂ_[p]) * (φ : M → ℂ_[p]) x}
  add_mem' := by
    intro f g hf hg v x y h
    simp only [Submodule.coe_add, Pi.add_apply, hf v x y h, hg v x y h]
    ring
  zero_mem' := by intro v x y h; simp
  smul_mem' := by
    intro c f hf v x y h
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hf v x y h]
    ring

def TwistKeepsWeightMultiplicity : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHyp p H0 F ρ →
    ∀ V M : Subgroup F, IsOpen (V : Set F) → IsOpen (M : Set F) → M.Normal → M ≤ V →
      ∀ ψ ψ' : V →* ℂ_[p]ˣ, (∀ m : V, (m : F) ∈ M → ψ m = 1) → (∀ m : V, (m : F) ∈ M → ψ' m = 1) →
      (∀ d : V, (d : F) ∈ GaloisEigenclassElements p ρ → ψ' d = 1) →
      ∀ Th, ThSpec p ρ M Th → ∀ k : ℤ, k ≠ 0 →
        Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V (ψ * ψ') : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) =
          Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M))

def GaloisMomentDistributionClopenVanishing : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHyp p H0 F ρ →
    ∀ (j : ℕ) (Q : Dist p F), 1 ≤ j → IsMomentDistribution p ρ j Q →
      ∀ f : LocallyConstant F ℂ_[p], (∀ d ∈ GaloisEigenclassElements p ρ, f d = 0) → Q f = 0
end
end AbsoluteGrothendieck.ProcyclicUniformWeights
