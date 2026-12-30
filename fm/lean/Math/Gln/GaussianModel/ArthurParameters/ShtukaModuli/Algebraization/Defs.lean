import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps
import Gln.GaussianModel.Ramanujan.Variety.Cohomology

noncomputable section
namespace ArthurParameters.Carrier
open RamanujanBound Variety MvPowerSeries
variable {k : Type} [Field k] {P X : Variety k} {d : ℕ}

variable (X d) in
structure Germ where
  eval : X.A →ₐ[k] MvPowerSeries (Fin d) k
  relevant : ∃ a ∈ X.irr, constantCoeff (eval a) ≠ 0
  immersion (v : Fin d → k) :
    (∀ s : X.Form, constantCoeff (eval s.val) = 0 → ∑ j, v j * coeff (.single j 1) (eval s.val) = 0) → v = 0

def Germ.coords (γ : Germ X d) : X.Coords k :=
  ⟨AlgHom.comp ⟨constantCoeff, by simp [MvPowerSeries.algebraMap_apply]⟩ γ.eval, fun h => γ.relevant.elim fun _ p => p.2 (h p.1)⟩

abbrev Germ.pt (γ : Germ X d) : X.Point := γ.coords.pt

namespace Germs
variable {Z : Type} (T : Z → Germ P d)

def IsFormal (g : P.G) (f : Z → MvPowerSeries (Fin d) k) : Prop :=
  ∀ z (n : ℕ), ∃ s : P.Form, s.val ∉ (T z).pt.ideal ∧ ∃ a ∈ P.deg (g + s.deg), ∀ y, n ≤ ((T y).eval s.val * f y - (T y).eval a).order

def IsFamily (S : Set Z) {A : Type} [CommRing A] [Algebra k A] (F : P.A →ₐ[k] MvPowerSeries (Fin d) A) : Prop :=
  Algebra.FiniteType k A ∧ ∀ a : A →ₐ[k] k, ∃ z ∈ S, ∀ f, map a.toRingHom (F f) = (T z).eval f

def IsProper (S : Set Z) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (F : P.A →ₐ[k] MvPowerSeries (Fin d) A), IsFamily T S F ∧
    (∀ z ∈ S, ∃ a : A →ₐ[k] k, ∀ s : P.Form, a (constantCoeff (F s.val)) = 0 ↔ s.val ∈ (T z).pt.ideal) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (α : A →ₐ[k] Ω) (V : ValuationSubring Ω), (∀ c, algebraMap k Ω c ∈ V) →
      ∃ (B : Subalgebra k Ω) (F' : P.A →ₐ[k] MvPowerSeries (Fin d) B) (χ : AddChar P.G Ω), (∀ b ∈ B, b ∈ V) ∧ IsFamily T S F' ∧
        ∀ s : P.Form, (constantCoeff (F' s.val)).1 = χ s.deg * α (constantCoeff (F s.val))

structure IsTube : Prop where
  nonempty : Nonempty Z
  unique {y z : Z} : (T y).pt = (T z).pt → ∀ s : P.Form, ((T y).eval s.val).order = ((T z).eval s.val).order
  proper : ∃ 𝒮 : Finset (Set Z), (∀ S ∈ 𝒮, IsProper T S) ∧ ∀ z, ∃ S ∈ 𝒮, ∃ y ∈ S, (T y).pt = (T z).pt
  identity {g f} : IsFormal T g f → ∀ y z, f y = 0 → f z = 0
  siegel : ∃ S : Finset Z, ∀ g, ∃ C : ℕ, ∀ (m : ℕ) f, IsFormal T (m • g) f → (∀ z ∈ S, (C * m : ℕ) < (f z).order) → f = 0

structure Model where
  X : Variety k
  [projective : X.Projective]
  [integral : X.Integral]
  [domain : IsDomain X.A]
  map : Map X P
  [linear : map.Linear]
  bijective : Function.Bijective map.deg
  irr_eq : X.irr = P.irr.map map.ring
  germ : Z → Germ X d
  germ_map (z a) : (germ z).eval (map.ring a) = (T z).eval a
  injective (z) (s : X.Form) : (germ z).eval s.val = 0 → s.val = 0
  mem_of_germ {y : X.Point} {z} {a : X.Form} : y ≤ (germ z).pt → (germ z).eval a.val ∈ y.ideal.map (germ z).eval → a.val ∈ y.ideal
  formal {g a} : a ∈ X.deg (map.deg g) → IsFormal T g fun z => (germ z).eval a
  I : Ideal X.A
  [homog : X.Homog I]
  mem_I (s : X.Form) : s.val ∈ I ↔ ∀ z, s.val ∈ (germ z).pt.ideal
  exists_pt {x} : x ∈ X.zeros I → IsMax x → ∃ z, (germ z).pt = x
  closed {S} : IsProper T S → ∃ W, IsClosed W ∧ ∀ x, IsMax x → (x ∈ W ↔ ∃ z ∈ S, (germ z).pt = x)
  dim_eq : X.dim = d
  smooth : X.SmoothAlong I
  weakLef : X.WeakLefschetz₃ I

attribute [instance] Model.projective Model.integral Model.domain Model.linear Model.homog

end Germs
end ArthurParameters.Carrier
