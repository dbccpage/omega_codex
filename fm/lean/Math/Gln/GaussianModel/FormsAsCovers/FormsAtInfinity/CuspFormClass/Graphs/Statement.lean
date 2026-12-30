import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.PolynomialLimit

namespace FormsAsCovers.Infinity.True.Single

open Tests Filter Topology Near.Arch
open MvPolynomial (X)

noncomputable section

variable {P : Type} {Y : Space P}

def inner (z υ : P → ℝ) : P → ℝ := (2 : ℝ) • z - (3 : ℝ) • υ

def outer (z υ : P → ℝ) : P → ℝ := (3 : ℝ) • υ - z

structure IsGraph (T : Sheaves P) (z υ S : P → ℝ) (ζ ξ : ℕ → Tests.Poly P) (χ t : T.Ob → ℝ) : Prop where
  additive : T.Additive (T.LiesOn (z ⊓ S)) t
  inner {M : T.Ob} : T.LiesOn (z ⊓ (S ⊓ inner z υ)) M → t M = nearTest T ζ χ M + nearTest T ξ χ M
  outer {M : T.Ob} : T.LiesOn (z ⊓ (S ⊓ outer z υ)) M → t M = 0

def IsFactor (Y : Space P) (z Z g : P → ℝ) : Prop := ∃ R ≥ (1 : ℝ), (∀ p, |g p| ≤ R) ∧ Y.Dominates (R • Z) (z * g) ∧ Y.Dominates (R • Z) (z * g ^ 2)

abbrev Series (P : Type) := ℕ → List ((P → ℝ) × Tests.Poly P)

def onCone (G : Series P) (Γ : P → ℝ) (i : ℕ) : Tests.Poly P := ((G i).map fun a => X (Γ * a.1) * a.2).sum

structure Data (Y : Space P) where
  (z υ : P → ℝ)
  (V E τ : P → ℝ)
  Z : P → ℝ
  Det : P → ℂ → ℝ → Prop
  Strip : ℂ → (P → ℝ) → Prop
  ζ : ℕ → Tests.Poly P
  theories : Filter (Sheaves P × ℝ)

namespace Data

variable (d : Data Y)

def D : P → ℝ := (d.υ ⊓ d.E) ⊔ 0

def Holds (Q : ∀ T : Sheaves P, ℝ → (T.Ob → ℝ) → Prop) : Prop := ∀ᶠ x in d.theories, ∀ χ, x.1.IsTest (fun _ => True) 1 χ → Q x.1 x.2 χ

def layer (L : ℕ) : P → ℝ := d.z ⊓ (d.V ⊓ ((L : ℝ) • d.z - d.τ))

structure IsCut (b : ℂ) (Γ : P → ℝ) : Prop where
  base : ∃ g, IsFactor Y d.z d.Z g ∧ d.z * g = Γ
  near (p : P) (w : ℂ) (y : ℝ) : d.Det p w y → Γ p ≠ 0 → ∃ c, c ^ 4 = b ^ 4 ∧ ‖w - c‖ ≤ ‖b‖ / 16

structure HasTest (b : ℂ) (S : P → ℝ) (ξ : ℕ → Tests.Poly P) : Prop where
  strip : d.Strip b S
  exact : ∃ B, d.Holds fun T s χ => ∃ t, IsGraph T d.z d.υ S d.ζ ξ χ t ∧ T.IsTest (T.LiesOn (d.z ⊓ S)) (B * s) t
  close : ∀ ε > 0, ∃ S' ≤ S, d.Strip b S' ∧ d.Holds fun T s χ => ∀ t, IsGraph T d.z d.υ S d.ζ ξ χ t →
    T.IsTest (T.LiesOn (d.z ⊓ (S' ⊓ (d.E - d.υ - d.z)))) (ε * s) (t - nearTest T d.ζ χ)

structure HasCones (b : ℂ) (S : P → ℝ) (ξ : ℕ → Tests.Poly P) (G : Series P) : Prop where
  exact (Γ : P → ℝ) : d.IsCut b Γ → ∃ B, d.Holds fun T s χ => ∀ L, T.IsTest (T.LiesOn (d.layer L)) (B * s) (nearTest T (onCone G Γ) χ) ∧
    ∀ M, T.LiesOn (d.layer L) M → Tendsto (fun i => T.op (onCone G Γ i) χ M) (hyperfilter ℕ) (𝓝 (nearTest T (onCone G Γ) χ M))
  flat (Γ C : P → ℝ) : d.IsCut b Γ → -C ∈ Y.Convex → Y.FlatOn {p | 0 < d.z p ∧ 0 < C p + d.z p} Γ →
    d.Holds fun T _ χ => ∀ L M, T.LiesOn (d.layer L ⊓ C) M → nearTest T (onCone G Γ) χ M = 0
  symm (Γ Γ' : P → ℝ) : d.IsCut b Γ → d.IsCut b Γ' → d.Holds fun T _ χ => ∀ L M, T.LiesOn (d.layer L) M →
    T.op (X Γ') (nearTest T (onCone G Γ) χ) M = T.op (X Γ) (nearTest T (onCone G Γ') χ) M
  agrees (Γ : P → ℝ) : d.IsCut b Γ → d.Holds fun T _ χ => ∀ t, IsGraph T d.z d.υ S d.ζ ξ χ t → ∀ L M, T.LiesOn (d.layer L ⊓ (S ⊓ inner d.z d.υ)) M →
    T.op (X d.D) (nearTest T (onCone G Γ) χ) M = T.op (X Γ) t M

def IsSum (G : ℂ → Series P) : Prop := ∀ L, ∀ ε > 0, ∃ (I : Type) (_ : Fintype I) (b : I → ℂ) (Γ : I → P → ℝ), (∀ i, 2⁻¹ < ‖b i‖ ∧ d.IsCut (b i) (Γ i)) ∧
  d.Holds fun T s χ => ∀ M, T.LiesOn (d.layer L) M → |nearTest T d.ζ χ M - ∑ i, nearTest T (onCone (G (b i)) (Γ i)) χ M| ≤ ε * s * T.mass M

def IsFiltered (S : ℂ → P → ℝ) (ξ : ℂ → ℕ → Tests.Poly P) : Prop := ∀ ε > 0, ∃ (l : ℝ) (B : Finset ℂ), (∀ b ∈ B, 2⁻¹ < ‖b‖) ∧
  d.Holds fun T s χ => ∀ M, T.LiesOn (d.z ⊓ ((d.E - l • d.z) ⊓ (d.E - d.υ - d.z))) M → T.Built (fun N => nearTest T d.ζ χ N = 0 ∨
    ∃ b ∈ B, T.LiesOn (d.z ⊓ S b) N ∧ ∀ t, IsGraph T d.z d.υ (S b) d.ζ (ξ b) χ t → |t N - nearTest T d.ζ χ N| ≤ ε * s * T.mass N) (T.cost 1 ^ 2 * T.mass M) M

def HasGraphs : Prop := ∃ S ξ G, d.IsSum G ∧ d.IsFiltered S ξ ∧ ∀ b, 2⁻¹ < ‖b‖ → d.HasTest b (S b) (ξ b) ∧ d.HasCones b (S b) (ξ b) (G b)

end Data

end

end FormsAsCovers.Infinity.True.Single
