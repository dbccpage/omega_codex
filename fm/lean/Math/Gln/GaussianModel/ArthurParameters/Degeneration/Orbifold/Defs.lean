import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Defs
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Defs

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety
variable {k : Type} [Field k] {X W : Variety k} {Γ H : Type} [Group Γ] [AddCommGroup H] [Module ℂ H]

structure Orbifold (W : Variety k) (θ : W.G) : Prop where
  fg_zero : (W.deg 0).FG
  fg_group : AddGroup.FG W.G
  free (y : W.Point) : ∃ n : ℕ, 0 < n ∧ n • θ ∈ y.cone
  ample (y : W.Point) (g : W.G) : ∃ m n : ℕ, 0 < m ∧ m • g + n • θ ∈ y.cone
  irrelevant {n : ℕ} {a : W.A} : 0 < n → a ∈ W.deg (n • θ) → a ∈ W.irr.radical

variable (W X) in
structure Rational where
  ring : X.A →ₐ[k] W.A
  deg : X.G →+ W.G
  map_mem {g : X.G} {a : X.A} : a ∈ X.deg g → ring a ∈ W.deg (deg g)
  injective : Function.Injective ring

def Rational.Rel (r : Rational X W) (y : W.Point) (x : X.Point) : Prop :=
  ∀ (a b : X.Form) (a' b' : W.Form), a.deg = b.deg → a'.deg = b'.deg → a'.val * r.ring b.val = b'.val * r.ring a.val →
    a'.val ∉ y.ideal → b.val ∉ x.ideal → a.val ∉ x.ideal ∧ b'.val ∉ y.ideal

structure Rational.Covers (r : Rational X W) (C : X.Covering Γ) (D : W.Covering Γ) : Prop where
  mem_Z {y x} : r.Rel y x → (y ∈ D.Z ↔ x ∈ C.Z)
  gauge : ∃ γ : W.Point → X.Point → Γ, ∀ y y' x x', r.Rel y x → r.Rel y' x' → y ∈ D.Z → y ≤ y' → x ≤ x' →
    D.move y y' * γ y' x' = γ y x * C.move x x'

def Lefschetz (C : X.Covering Γ) (ρ : Representation ℂ Γ H) : Prop :=
  ∀ (W : Variety k) [Algebra.FiniteType k W.A] [IsDomain W.A] (θ : W.G), Orbifold W θ →
    ∀ (D : W.Covering Γ) [D.Smooth] [D.Small] (r : Rational X W), r.Covers C D →
    ∀ ω : W.G, (∀ y ∈ D.Z, ω ∈ y.cone) →
    (∃ a : Fin 2 → W.A, (∀ i, a i ∈ W.deg ω) ∧ ∀ G : MvPolynomial (Fin 2) X.A, G.eval₂ r.ring a = 0 → G = 0) →
    ∀ z ∈ D.Z, ∀ [(W.cut z.ideal).Projective], (W.cut z.ideal).SmoothAlong ⊥ →
    (∃ w ∈ W.deg ω, w ∈ z.ideal ∧ ∀ y, z ≤ y → IsMax y → ∀ b ∉ y.ideal, b * w ∉ y.ideal * z.ideal) →
    ∀ φ : D.Test ρ, Test.twist ω φ = φ → (D.hom (W.cutMap z.ideal)).pull φ ∈ Covering.below _ ρ 1 →
      (D.comap (W.cutMap z.ideal)).degreeOn ρ (W.cut z.ideal).generic ((D.hom (W.cutMap z.ideal)).pull φ) = 0

end ArthurParameters.Cut
