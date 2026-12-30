import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.Statement
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

variable (k n) in
abbrev Lie : Type := Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace k)
def atInf : (Lie k n)ˣ →* G k n := emb
  { toFun := fun x => ((InfiniteAdeleRing.ringEquiv_mixedSpace k).symm x, 0)
    map_zero' := Prod.ext (map_zero _) rfl
    map_add' := fun x y => Prod.ext (map_add _ x y) (add_zero _).symm
    map_mul' := fun x y => Prod.ext (map_mul _ x y) (mul_zero _).symm }
def infPart : G k n →* (Lie k n)ˣ := GeneralLinearGroup.map ((InfiniteAdeleRing.ringEquiv_mixedSpace k).toRingHom.comp (RingHom.fst _ _))
def maximalCompactInclusion (κ : unitary (Lie k n)) : G k n := atInf (Unitary.toUnits κ)
def ex (X : Lie k n) : G k n := atInf (Matrix.isUnit_exp X).unit
def R (y : G k n) (φ : G k n → ℂ) : G k n → ℂ := fun g => φ (g * y)
def D (X : Lie k n) (φ : G k n → ℂ) : G k n → ℂ := fun g => deriv (fun t : ℝ => φ (g * ex (t • X))) 0
def act (p : List (Lie k n) →₀ ℝ) (φ : G k n → ℂ) : G k n → ℂ := p.sum fun w c => c • w.foldr D φ
def InCentre (p : List (Lie k n) →₀ ℝ) : Prop :=
  (p.sum fun w c => c • (w.map (UniversalEnvelopingAlgebra.ι ℝ)).prod) ∈ Subalgebra.center ℝ (UniversalEnvelopingAlgebra ℝ (Lie k n))
def FiniteSpan (A : Set (G k n → ℂ)) : Prop := FiniteDimensional ℂ (Submodule.span ℂ A)
def IsSmooth (φ : G k n → ℂ) : Prop := ∀ g, ∃ Φ : Lie k n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x} ∧ ∀ h, φ (g * atInf h) = Φ h.val
def FixedBy (N : Set (G k n)) (φ : G k n → ℂ) : Prop := ∀ y ∈ N, infPart y = 1 → R y φ = φ
def HasLevel (φ : G k n → ℂ) : Prop := ∃ N ∈ 𝓝 (1 : G k n), FixedBy N φ
def IsKFinite (φ : G k n → ℂ) : Prop := FiniteSpan (Set.range fun κ => R (maximalCompactInclusion κ) φ)
def IsCentreFinite (φ : G k n → ℂ) : Prop := FiniteSpan {ψ | ∃ p, InCentre p ∧ ψ = act p φ}
variable (η : (Ad k)ˣ →* ℂ)
structure IsAutomorphicCusp (φ : G k n → ℂ) : Prop where
  inv : ∀ (γ : GL (Fin n) k) g, φ (GeneralLinearGroup.map (algebraMap k (Ad k)) γ * g) = φ g
  central : Central η φ
  smooth : IsSmooth φ
  level : HasLevel φ
  kFinite : IsKFinite φ
  zFinite : IsCentreFinite φ
  moderate : ∀ x : G k n, ∃ (C : ℝ) (r : ℕ), ∀ y : (Lie k n)ˣ, ‖φ (atInf y * x)‖ ≤ C * (‖y.val‖ + ‖y.inv‖) ^ r
  cusp : ∀ i, 0 < i → i < n → ∀ (ν : Measure (Blk n i → Ad k)) E, IsCell ν E → ∀ g, ∫ x in E, φ (uni x * g) ∂ν = 0
def IsModule (N : Submodule ℂ (G k n → ℂ)) : Prop := ∀ φ ∈ N, IsAutomorphicCusp η φ ∧ (∀ X, D X φ ∈ N) ∧ ∀ y, (infPart y).val ∈ unitary (Lie k n) → R y φ ∈ N
def IsSimple (N : Submodule ℂ (G k n → ℂ)) : Prop := IsModule η N ∧ N ≠ ⊥ ∧ ∀ N' ≤ N, IsModule η N' → N' = ⊥ ∨ N' = N
def Admissible (S : Submodule ℂ (G k n → ℂ)) : Prop := ∀ N ∈ 𝓝 (1 : G k n), ∀ d (ρ : unitary (Lie k n) →* Matrix (Fin d) (Fin d) ℂ),
  FiniteSpan {φ | ∃ f : Fin d → G k n → ℂ, φ ∈ Set.range f ∧ ∀ a, f a ∈ S ∧ FixedBy N (f a) ∧ ∀ κ, R (maximalCompactInclusion κ) (f a) = ∑ b, ρ κ b a • f b}
structure Matches (S : Reps n η → Submodule ℂ (G k n → ℂ)) : Prop where
  vectors : ∀ π φ, φ ∈ S π ↔ φ = 0 ∨ φ ∈ π.1.1 ∧ HasLevel φ ∧ IsKFinite φ
  directSum : iSupIndep S ∧ ∀ φ, IsAutomorphicCusp η φ ↔ φ ∈ ⨆ π, S π
  simple : Function.Injective S ∧ ∀ N, IsSimple η N ↔ ∃ π, S π = N
  submodule : ∀ N, IsModule η N → ⨆ π, ⨆ _ : S π ≤ N, S π = N
  admissible : ∀ π, Admissible (S π)
def End : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (η : (Ad k)ˣ →* ℂ), 0 < n → IsUnitary η →
  (∀ φ : G k n → ℂ, IsAutomorphicCusp η φ → φ ≠ 0 → IsCuspForm φ) ∧ ∃ S : Reps n η → Submodule ℂ (G k n → ℂ), Matches η S

end GeneralLinearForms.BorelJacquet
