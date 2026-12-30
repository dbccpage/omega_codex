import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.InducedModule.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Defs
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {𝔰 : Stage Q K F} {A₀ R B : Type} [CommRing A₀] [Algebra Λ A₀] [CommRing R] [Ring B] [Algebra R B] {u : P}

variable (Λ 𝔰 A₀ u) in
structure Off where
  nil : IsNilpotent (p : A₀)
  ψ : (Af K)ˣ →* A₀ˣ
  bd : ∀ v ≠ u, ∃ 𝔟 : Op.Bd Λ A₀ (𝒦 v), ∀ x : (𝒦 v)ˣ, ‖(x : 𝒦 v)‖ = 1 → ψ (𝔰.X.inc v x) = 𝔟.char x

variable (τ₀ : Off Λ 𝔰 A₀ u)

def Off.χ : Kˣ →* A₀ := (Units.coeHom A₀).comp (τ₀.ψ⁻¹.comp ((part (wild p K)).comp princ))

variable (Λ) in
def ContinuousOnFG {M : Type} [Zero M] (ℓ : A₀ → M) : Prop := ∀ C : Submodule Λ A₀, C.FG → ∃ n : ℕ, ∀ a ∈ maximalIdeal Λ ^ n • C, ℓ a = 0

variable (j : Z2 p →+* R) (J : Subgroup (GL (Fin N) (𝒦 u))) (σ : GL (Fin N) (𝒦 u) → B) (t : A₀ → Pole p ((F u).Idx N) → B)

structure Off.IsVec : Prop where
  vec : An.IsVec (F u) ((algebraMap R B).comp j) (fun x => (τ₀.ψ (𝔰.X.inc u x)).val) J σ t
  add : ∀ a b, t (a + b) = t a + t b
  smul : ∀ (z : Z2 p) a, t (algebraMap _ Λ (toW ((z : PadicAlgCl p) : ℂ_[p])) • a) = j z • t a
  cts : ContinuousOnFG Λ t
  null : ∀ C : Submodule Λ A₀, C.FG → ∀ᶠ α in .cofinite, ∀ a ∈ C, t a α = 0

abbrev Off.conv (H : GL (Fin N) (𝒦 u) → B) := An.conv (F u) ((algebraMap R B).comp j) (fun x => (τ₀.ψ (𝔰.X.inc u x)).val) J H t

variable (A₀) in
def muVec {A : Type} [CommRing A] [Algebra Λ A] [Algebra A₀ A] (τ : 𝔰.Twist Λ A) (ℓ : A →+ R) (a : A₀) (α : Pole p ((F u).Idx N)) : B :=
  integ (fun U => ℓ (a • (τ.𝔟 u).mu (F u) τ.s (τ.ψ ∘ 𝔰.X.inc u) (U.indicator fun _ => (1 : A)) α)) (Set.indicator J σ)

end ArtinAllFields.EF.Op.TestVectors₂
