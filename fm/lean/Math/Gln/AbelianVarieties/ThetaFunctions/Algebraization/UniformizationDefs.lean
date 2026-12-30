import Gln.AbelianVarieties.ThetaFunctions.Algebraization.Defs
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ExponentialMap

namespace ThetaAlgebraization

open CategoryTheory AlgebraicGeometry MvPolynomial Five ThetaGeometricPoints Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

end

variable {K : Type} [Field K]

structure PSet (k : Fld) {G ι : Type} [MulAction (Gal k) G] (x : G → ι → Qb) : Prop where
  nonempty : Nonempty G
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : Qb), x a = c • x b → a = b
  smul : ∀ (g : Gal k) a, ∃ c : Qb, (fun i => g.1 (x a i)) = c • x (g • a)
  closed : ∀ y : ι → Qb, y ≠ 0 → (∀ p : MvPolynomial ι Qb,
    (∀ a (c : Qb), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : Qb), y = c • x a
  irr : ∀ p q : MvPolynomial ι Qb, (∀ a (c : Qb), eval (c • x a) (p * q) = 0) →
    (∀ a (c : Qb), eval (c • x a) p = 0) ∨ ∀ a (c : Qb), eval (c • x a) q = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Tor (e : Qb →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι] (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  uniformizationImmersion : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  cpt : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → Qb), f z = c • fun i => e (y i)

def Via {Λ : AddSubgroup E} {ι : Type} (f : E → ι → ℂ) (σ : RingAut ℂ)
    (φ : E ⧸ Λ →+ E ⧸ Λ) : Prop :=
  ∀ z w : E, φ z = w → ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

structure IsUniformization₂ (e : Qb →+* ℂ) {k : Fld} (A : AbVar k) {ι : Type} (c : Coord A.X ι)
    (Λ : AddSubgroup E) (f : E → ι → ℂ) (u : E →+ AdditiveValuedPoints A (e.comp (algebraMap k Qb))) : Prop where
  surj : Function.Surjective u
  ker : u.ker = Λ
  co : ∀ z, c.IsCoordinateVector (u z).mor (f z)

end ThetaAlgebraization
