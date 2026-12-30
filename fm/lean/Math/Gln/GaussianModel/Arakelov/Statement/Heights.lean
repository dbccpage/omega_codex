import Gln.GaussianModel.Varieties.Statement.WeilCohomology
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RingHom.Smooth

noncomputable section
namespace Arakelov.Statement
open MvPolynomial Filter Topology GaussianVarieties GaussianVarieties.Statement NumberField
open scoped Classical ContDiff

section
variable {σ ι A : Type} (b : σ → ι) [CommRing A] {k : Type} [Field k]

abbrev forms (A : Type) [CommRing A] (a : ι → ℤ) := weightedHomogeneousSubmodule A (fun s => Pi.single (b s) 1) a

def zeros (k : Type) [Field k] [Algebra A k] (S : Set (MvPolynomial σ A)) : Set (σ → k) :=
  {v | (∀ i, ∃ s, b s = i ∧ v s ≠ 0) ∧ ∀ f ∈ S, aeval v f = 0}

variable [Algebra A k]

def value {m n : ℕ} {a} (M : Matrix (Fin n) (Fin m) (forms b A a)) (v : σ → k) := (M.map (aeval v ·.1)).mulVecLin

variable (A)

def IsBundle {Y : Set (σ → k)} {n} (E : Y → Submodule k (Fin n → k)) : Prop :=
  ∃ (m r : ℕ) (a : ι → ℤ) (M : Matrix (Fin n) (Fin m) (forms b A a)), ∀ v, E v = (value b M v.1).range ∧ Module.finrank k (E v) = r

def IsAdditive (Y : Set (σ → k)) (ν : (ι → ℤ) → ∀ n, (Y → Submodule k (Fin n → k)) → ℝ) : Prop :=
  ∀ m n a a' E (M : Matrix (Fin n) (Fin m) (forms b A a')), let E' (v : Y) := Submodule.map (value b M v.1) (E v)
    IsBundle A b E → IsBundle A b E' → ν a m E = ν a m (fun v => E v ⊓ (value b M v.1).ker) + ν (a + a') n E'

variable [Fintype ι]

def chern (a : ι → ℤ) : MvPolynomial ι ℝ := ∑ i, a i • X i

def power (r : ℕ) (c : (ι → ℤ) →₀ ℝ) : MvPolynomial ι ℝ := c.sum fun a x => x • chern a ^ r

def Relation (Y : Set (σ → k)) (P : MvPolynomial ι ℝ) : Prop :=
  ∃ r c, P = power r c ∧ ∀ ν, IsAdditive A b Y ν → (c.sum fun a x => x * ν a 1 ⊤) = 0

def Trivial (Y : Set (σ → k)) (P : MvPolynomial ι ℝ) : Prop := ∃ (n : ℕ) (S : Set (MvPolynomial (σ ⊕ Fin n) k)),
  let b' := Sum.map b fun _ : Fin n => ()
  (∀ f ∈ S, ∃ a, f ∈ forms b' k a) ∧ Y ⊆ (· ∘ .inl) '' zeros b' k S ∧ Relation k b' (zeros b' k S) (rename .inl P)
end

structure Model (X : Factor) where
  {ι : Type}
  [fintype : Fintype ι]
  target : ι → Factor
  map (i) : Morphism X (target i)
  embeds : ∃ (i : ι) (g : Morphism (target i) X), ∀ x, g (map i x) = x
  norm (i) : Seminorm ℂ ((target i).Var → ℂ)
  smooth (i) : ContDiffOn ℝ ∞ (norm i) {0}ᶜ
  norm_star (i v) : norm i (star v) = norm i v
  lt_norm (i v) : v ≠ 0 → ‖v‖ < norm i v

attribute [instance] Model.fintype

def wirtinger {r : ℕ} (u : ℂ) (j : Fin r) (f : (Fin r → ℂ) → ℂ) (z : Fin r → ℂ) : ℂ :=
  fderiv ℝ f z (Pi.single j 1) + u * fderiv ℝ f z (Pi.single j .I)

namespace Model
variable {X : Factor} (𝒳 : Model X)

abbrev Var := Σ i, (𝒳.target i).Var

def ideal : Ideal (MvPolynomial 𝒳.Var ℤ) := ⨅ (x) (t : 𝒳.ι → Qbar), RingHom.ker (aeval fun s : 𝒳.Var => t s.1 * (𝒳.map s.1 x).1.rep s.2)

def points (k : Type) [Field k] : Set (𝒳.Var → k) := zeros Sigma.fst k (𝒳.ideal : Set (MvPolynomial 𝒳.Var ℤ))

def weight (a : 𝒳.ι → ℤ) (v : 𝒳.Var → ℂ) : ℝ := ∑ i, a i * Real.log (𝒳.norm i (v ⟨i, ·⟩))

def small (a : 𝒳.ι → ℤ) : Set (MvPolynomial 𝒳.Var ℤ ⧸ 𝒳.ideal) :=
  Ideal.Quotient.mk _ '' {f ∈ forms Sigma.fst ℤ a | ∀ v ∈ 𝒳.points ℂ, ‖aeval v f‖ ≤ Real.exp (𝒳.weight a v)}

def IsDegree (deg : MvPolynomial 𝒳.ι ℝ →ₗ[ℝ] ℝ) : Prop := ∀ a : 𝒳.ι → ℤ, (∀ i, 0 < a i) →
  Tendsto (fun n : ℕ => Real.log (𝒳.small (n • a)).ncard / n ^ (X.d + 1)) atTop (𝓝 (deg (chern a ^ (X.d + 1)) / (X.d + 1).factorial))

def IsNull (r : ℕ) (P : MvPolynomial 𝒳.ι ℝ) : Prop := ∃ c, P = power r c ∧
  ∀ φ : (Fin r → ℂ) → 𝒳.Var → ℂ, AnalyticAt ℂ φ 0 → (∀ᶠ z in 𝓝 0, φ z ∈ 𝒳.points ℂ) →
    (c.sum fun a x => x * Matrix.det (.of fun j l => wirtinger (-.I) j (wirtinger .I l (𝒳.weight a <| φ ·)) 0)) = 0

def SmoothAt {k : Type} [Field k] (v : 𝒳.Var → k) : Prop := ∃ (s : MvPolynomial 𝒳.Var ℤ) (K : Type) (_ : Field K) (_ : NumberField K)
  (φ : 𝓞 K →+* Localization.Away (Ideal.Quotient.mk 𝒳.ideal s)), aeval v s ≠ 0 ∧ φ.Smooth

def IsFlat (P : MvPolynomial 𝒳.ι ℝ) : Prop := ∀ (p : ℕ) [Fact p.Prime], letI k := AlgebraicClosure (ZMod p)
  ∃ S T : Set (MvPolynomial 𝒳.Var k), let Y := zeros Sigma.fst k S; let Y' := zeros Sigma.fst k T
    𝒳.points k = Y ∪ Y' ∧ Disjoint Y Y' ∧ Trivial Sigma.fst Y P ∧ ∀ v ∈ Y', 𝒳.SmoothAt v

end Model
end Arakelov.Statement
