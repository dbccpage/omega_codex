import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProducts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AnyGenus.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement02

namespace AbsoluteGrothendieck.CrossedProductExtension
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb chi Ctx Good)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
def IsMarkedExtension (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) : Prop :=
  ∀ c : Fin n, ∃ u : Multiplicative ℤ_[p] →* π.ker, Continuous u ∧ u (Multiplicative.ofAdd 1) = x c ∧
    ∀ e : E, ∃ t : π.ker, e * (x c : E) * e⁻¹ =
      ((t * u (Multiplicative.ofAdd ((padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ : π.ker) : E)
def KernelHomologyHodgeTateZeroOne (π : E →* Γ) : Prop :=
  ∀ V : Subgroup π.ker, IsOpen (V : Set π.ker) → ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p]
    {ψ : V → ℂ_[p] | isContinuousHomToCp p V ψ ∧ ∃ (k : ℤ) (U : Subgroup E), (k = 0 ∨ k = 1) ∧ IsOpen (U : Set E) ∧
      ∀ e ∈ U, ∀ (u : V) (y : π.ker), (y : E) = e * ((u : π.ker) : E) * e⁻¹ →
        ∃ hy : y ∈ V, ψ ⟨y, hy⟩ = chi p (π e) ^ k * (π e : padicAbsGaloisGroup p) • ψ u}

abbrev Fx {M F : Type} [Field M] [Group F] (π : GaM M →* F) : IntermediateField M (AlgebraicClosure M) :=
  IntermediateField.fixedField π.ker

def IsCurveE {F : Type} [Group F] [TopologicalSpace F] (ι : F →* E) (pr : E →* Γ) {n : ℕ} (x : Fin n → F)
    (g : ℕ) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc (Qb p)) M) (_ : FiniteDimensional (RatFunc (Qb p)) M)
    (_ : Algebra (Qb p) M) (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : Γ →* RingAut M) (ε : ℕ → Qb p)
    (Φ : E →* RingAut (Fx π)),
  FunctionFieldAdelesRiemannRoch.gen (Qb p) M = g ∧ Function.Injective b ∧ (∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin n, b c = V) ∧
  Continuous π ∧ Function.Surjective π ∧ (∀ γ : GaM M, π γ = 1 ↔ FixesMaxProPUnramifiedOutside p S γ) ∧
  (∀ σ : Γ, (∀ s : Qb p, a σ (algebraMap (Qb p) M s) = algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) s)) ∧
    ∀ (c : Fin n) (z : M), z ∈ (b c).1 ↔ a σ z ∈ (b c).1) ∧
  Function.Injective Φ ∧ (∀ z : Fx π, IsOpen {e : E | Φ e z = z}) ∧
  (∀ (γ : GaM M) (z : Fx π), ((Φ (ι (π γ)) z : Fx π) : AlgebraicClosure M) = γ z) ∧
  (∀ (e : E) (z : M), Φ e (algebraMap M (Fx π) z) = algebraMap M (Fx π) (a (pr e) z)) ∧
  (∀ T : RingAut (Fx π), (∀ z : M, (∀ σ : Γ, a σ z = z) → T (algebraMap M (Fx π) z) = algebraMap M (Fx π) z) →
    ∃ e : E, Φ e = T) ∧
  (∀ k : ℕ, IsPrimitiveRoot (ε k) (p ^ k) ∧ ε (k + 1) ^ p = ε k) ∧
  ∀ c : Fin n, ∃ (O : ValuationSubring (AlgebraicClosure M)) (γ : GaM M),
    O.comap (algebraMap M (AlgebraicClosure M)) = (b c).1 ∧ (∀ z : AlgebraicClosure M, z ∈ O ↔ γ z ∈ O) ∧
    IsConj (π γ) (x c) ∧ ∀ (t : M) (k : ℕ) (r : AlgebraicClosure M), IsUnif (b c) t →
      r ^ p ^ k = algebraMap M (AlgebraicClosure M) t →
      γ r = algebraMap M (AlgebraicClosure M) (algebraMap (Qb p) M (ε k)) * r
end

def NonsplitLocalTheoremAtLeastOneCusp : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsMarkedExtension p π x → KernelHomologyHodgeTateZeroOne p π → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x →
    IsCurveE p π.ker.subtype π x g
def NonsplitLocalTheoremAtLeastTwoCusps : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsMarkedExtension p π x → KernelHomologyHodgeTateZeroOne p π → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x → 2 ≤ n →
    IsCurveE p π.ker.subtype π x g

def CrossedProductLocalTheorem (m : ℕ) : Prop := ∀ (X : Ctx p) (A : L0.Arith X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → m ≤ X.n →
    NoStableNoncuspidalClass p X.ρ X.x → IsCurveE p (CrossedProductTowers.GroupCrossedProduct.inl : X.F →* CrossedProductTowers.GroupCrossedProduct A) CrossedProductTowers.GroupCrossedProduct.rightHom X.x X.g

def Sec_Cut : Prop := ∀ (E G : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (π : E →* G) (C : Set G) (s0 : C → E), Continuous π →
    Function.Surjective π → IsClosed C → Continuous s0 → (∀ c : C, π (s0 c) = c) →
    ∃ s : G → E, Continuous s ∧ (∀ g : G, π (s g) = g) ∧ ∀ c : C, s c = s0 c
def Art_Cut : Prop := ∀ (G L : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Field L]
    (Φ : G →* RingAut L), (∀ z : L, IsOpen {e : G | Φ e z = z}) →
    ∀ T : RingAut L, (∀ z : L, (∀ e : G, Φ e z = z) → T z = z) → ∃ e : G, Φ e = T
def Ctx_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (c0 : Fin n), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsMarkedExtension p π x → KernelHomologyHodgeTateZeroOne p π → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x →
    ∃ ρ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ →* MulAut π.ker, ClosedSurfaceGroups.IsSectionConjOverInertia p π ρ ∧ MarkedGaloisHypotheses p (ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ) π.ker ρ α β x ∧ OnlyWeightsZeroOne p ρ ∧
      Good p ρ ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) ∧ NoStableNoncuspidalClass p ρ x
def Red_Cut : Prop := Sec_Cut → Ctx_Cut p → (CrossedProductLocalTheorem p 2 → NonsplitLocalTheoremAtLeastTwoCusps p) ∧ (CrossedProductLocalTheorem p 1 → NonsplitLocalTheoremAtLeastOneCusp p)

end
end AbsoluteGrothendieck.CrossedProductExtension
