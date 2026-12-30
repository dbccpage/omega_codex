import Gln.GaussianModel.ArthurParameters.Degeneration.Defs
import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.Defs

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety
variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {T : Bool → Cone k}

def Stable (y : X.Point) (g : X.G) : Prop := ∃ n : ℕ, 0 < n ∧ n • g ∈ y.cone

namespace Carrier
variable (𝒦 : Carrier C T)

abbrev Sites : Type := Σ i, 𝒦.Site i

instance : DecidableEq 𝒦.Sites := Classical.decEq _

abbrev Deg : Type := X.G × (𝒦.Sites → ℤ)

def side (A : ℕ) (e w : Bool → ℕ) (i : Bool) : 𝒦.Deg := (A • 𝒦.L i, fun c => if c.1 = i then e c.1 else -w c.1)

structure Graded where
  A : Type
  [commRing : CommRing A]
  [algebra : Algebra k A]
  [domain : IsDomain A]
  [finiteType : Algebra.FiniteType k A]
  deg : 𝒦.Deg → Submodule k A
  [graded : GradedAlgebra deg]
  irr : Ideal A
  irr_homog : irr.IsHomogeneous deg
  fg_zero : (deg 0).FG

attribute [instance] Graded.commRing Graded.algebra Graded.graded

@[instance_reducible] def Graded.M {𝒦 : Carrier C T} (S : 𝒦.Graded) : Variety k where
  G := 𝒦.Deg
  A := S.A
  deg := S.deg
  irr := S.irr
  irr_fg := have := S.finiteType; (Algebra.FiniteType.isNoetherianRing k S.A).noetherian _
  irr_homog := S.irr_homog

instance (S : 𝒦.Graded) : IsDomain S.M.A := S.domain
instance (S : 𝒦.Graded) : Algebra.FiniteType k S.M.A := S.finiteType
instance (S : 𝒦.Graded) : IsNoetherianRing S.M.A := Algebra.FiniteType.isNoetherianRing k _

structure Rees extends 𝒦.Graded where
  ring : X.A →ₐ[k] toGraded.M.A
  injective : Function.Injective ring
  low : X.G →+ 𝒦.Sites → ℤ
  map_mem {g : X.G} {a : X.A} : a ∈ X.deg g → ring a ∈ toGraded.M.deg (g, low g)
  t : 𝒦.Sites → toGraded.M.A
  t_mem (c : 𝒦.Sites) : t c ∈ toGraded.M.deg (0, -Pi.single c 1)
  t_ne (c : 𝒦.Sites) : t c ≠ 0
  clear {g : 𝒦.Deg} {f : toGraded.M.A} (s : X.Form) : f ∈ toGraded.M.deg g → s.val ∈ X.irr →
    ∃ (n : ℕ) (α β : 𝒦.Sites → ℕ), ∃ a ∈ X.deg (n • s.deg + g.1), ring s.val ^ n * (∏ c, t c ^ α c) * f = ring a * ∏ c, t c ^ β c

namespace Rees
variable {𝒦} (R : 𝒦.Rees)

@[simps] def rational : Rational X R.M := ⟨R.ring, (AddMonoidHom.id X.G).prod R.low, R.map_mem, R.injective⟩

@[simps] def form (c : 𝒦.Sites) : R.M.Form := ⟨_, R.t c, R.t_mem c⟩

def D (c : 𝒦.Sites) : Set R.M.Point := {y | R.t c ∈ y.ideal}

structure Over (y : R.M.Point) (x : X.Point) : Prop where
  off (c : 𝒦.Sites) : R.t c ∉ y.ideal
  mem (a : X.A) : R.ring a ∈ y.ideal ↔ a ∈ x.ideal

def Z : Set R.M.Point := {y | (∃ c, y ∈ R.D c) ∨ ∃ x ∈ C.Z, R.Over y x}

structure Good : Prop where
  apart {y : R.M.Point} {c d : 𝒦.Sites} : y ∈ R.D c → y ∈ R.D d → c = d
  smooth {y : R.M.Point} {c : 𝒦.Sites} : y ∈ R.D c → Algebra.IsSmoothAt k y.ideal
  down (y : R.M.Point) : (∀ c, y ∉ R.D c) → ∃ x, R.Over y x
  up (x : X.Point) : ∃ y, R.Over y x
  rel {y : R.M.Point} {x : X.Point} {c : 𝒦.Sites} : y ∈ R.D c → R.rational.Rel y x → x ∈ (𝒦.chart c.2).core
  meets {y y' : R.M.Point} {x : X.Point} {c : 𝒦.Sites} : R.Over y x → y ≤ y' → y' ∈ R.D c → ∃ x' ∈ (𝒦.chart c.2).core, x ≤ x'
  closed (c : 𝒦.Sites) : IsUpperSet (𝒦.chart c.2).core

structure Special (c : 𝒦.Sites) where
  cls : R.M.Mod → (T c.1).K
  additive : IsAdditive (R.D c) cls
  twist {V : R.M.Mod} (g : 𝒦.Deg) : V.IsCoherentSupportedIn (R.D c) → cls (V.twist g) = KGroup.twist (((𝒦.chart c.2).deg g.1, g.2 c) : (T c.1).B.G × ℤ) (cls V)
  span : Submodule.span ℂ (cls '' {V | V.IsCoherentSupportedIn (R.D c)}) = ⊤
  universal {B : Type 1} [AddCommGroup B] [Module ℂ B] {l : R.M.Mod → B} : IsAdditive (R.D c) l →
    ∃ φ : (T c.1).K →ₗ[ℂ] B, ∀ V : R.M.Mod, V.IsCoherentSupportedIn (R.D c) → φ (cls V) = l V
  core {y : (T c.1).stack.Point} {x : R.M.Point} : (∀ l, (T c.1).π l ∈ y.ideal) → R.Over x ((𝒦.chart c.2).pt ((T c.1).point y)) →
    cls (Mod.coker (x.sheaf.mul (R.form c))) = KGroup.twist ((0, -1) : (T c.1).B.G × ℤ) (KGroup.of _ y.sheaf)
  degree {y : (T c.1).stack.Point} {x : R.M.Point} {x' : X.Point} : y ∈ (T c.1).probes → R.Over x x' →
    (T c.1).degree y (cls (Mod.coker (x.sheaf.mul (R.form c)))) = chi ((𝒦.chart c.2).pt ((T c.1).point y)) x'.sheaf

def Inner (y : R.M.Point) (g : 𝒦.Deg) : Prop :=
  ∀ (b : Bool → ℤ) (n : 𝒦.Sites → ℤ), ∀ᶠ m : ℕ in Filter.atTop, m • g + (∑ i, b i • 𝒦.L i, n) ∈ y.cone

structure Polarised (h m : Bool → 𝒦.Deg) : Prop where
  own {y : R.M.Point} {c : 𝒦.Sites} {b : Bool → ℕ} : y ∈ R.D c → ∑ i, b i • h i ∈ y.cone → b (!c.1) = 0
  proper : ∃ g, X.Ample g ∧ ∀ P : Ideal R.M.A, P.IsPrime → P.IsHomogeneous R.M.deg →
    (∃ b : Bool → ℕ, b ≠ 0 ∧ ∃ f ∈ R.M.deg (∑ i, b i • h i), f ∉ P) →
    (∃ (j : ℕ) (b : Bool → ℕ) (n : 𝒦.Sites → ℤ), 0 < j ∧ ∃ f ∈ R.M.deg (j • g + ∑ i, b i • 𝒦.L i, n), f ∉ P) → ¬ R.M.irr ≤ P
  off {y : R.M.Point} {x : X.Point} (i : Bool) : R.Over y x → Stable y (h i)
  base {y : R.M.Point} {x : X.Point} (c : 𝒦.Sites) : R.Over y x → x ∈ (𝒦.chart c.2).core → ¬ Stable y (m c.1)
  one {y : R.M.Point} {x : X.Point} (i : Bool) : R.Over y x → x ∈ C.Z → (∀ c : 𝒦.Site i, x ∉ (𝒦.chart c).core) → R.Inner y (m i)
  both {y : R.M.Point} {x : X.Point} : R.Over y x → x ∈ C.Z → R.Inner y (m false + m true)
  deep {y : R.M.Point} {i : Bool} {N : ℕ} : y ∈ R.Z → Stable y (h i) → Stable y (N • h i + m i) → Stable y (m i)
  mixed {y : R.M.Point} {c : 𝒦.Sites} : y ∈ R.D c → ∃ b : Bool → ℕ, b ≠ 0 ∧ ∑ i, b i • m i ∈ y.cone
  unit (i : Bool) : ∃ s ∈ R.M.deg (h i), ∀ (c : 𝒦.Site i) (y : R.M.Point), (y ∈ R.D ⟨i, c⟩ ∨ ∃ x ∈ (𝒦.chart c).core, R.Over y x) → s ∉ y.ideal

structure Detects (z : X.Point) : Prop where
  smooth : (X.cut z.ideal).SmoothAlong ⊥
  out : ∃ (r b : ℕ) (n n' : 𝒦.Sites → ℤ) (π : Fin r → R.M.A) (σ : Type) (_ : Fintype σ) (b' : Bool → ℕ) (η : σ → R.M.A),
    (∀ l, π l ∈ R.M.deg (b • 𝒦.L false, n) ∧ ∀ y, R.Over y z → π l ∈ y.ideal) ∧ (∀ j, η j ∈ R.M.deg (∑ i, b' i • 𝒦.L i, n')) ∧
    (∀ x y, z ≤ x → R.Over y x → ∃ j, η j ∉ y.ideal) ∧ ∀ x, z ≤ x → ∃ (d : ℕ) (U : Submodule k (Fin r → k)), d + Module.finrank k U ≤ r ∧
      (∃ (b : Bool → ℕ) (n : 𝒦.Sites → ℤ) (s : Fin (d + 1) → R.M.A), 0 < b true ∧ (∀ j, s j ∈ R.M.deg (∑ i, b i • 𝒦.L i, n)) ∧
        ∀ w y, x ≤ w → R.Over y w → ∃ j, s j ∉ y.ideal) ∧
      ∃ x', x ≤ x' ∧ IsMax x' ∧ ∀ y' w y, R.Over y' x' → z ≤ w → IsMax w → R.Over y w →
        (∀ c : σ → k, ∑ j, c j • η j ∈ y.ideal ↔ ∑ j, c j • η j ∈ y'.ideal) →
        ∀ ξ : Fin r → k, (∀ δ : Derivation k R.M.A y.ideal.ResidueField, δ (∑ l, ξ l • π l) = 0) → ξ ∈ U

end Rees

def Degenerates (z : (T false).Detector) : Prop :=
  (∀ c : 𝒦.Site false, ((𝒦.chart c).pt ((T false).point z.z)).dim ≤ ((T false).point z.z).dim) ∧
  ∀ (A : ℕ) (e w : Bool → ℕ), (∀ i, 0 < e i ∧ 50 * e i ≤ A * 𝒦.s * (T i).unit ∧ 50 * A * (𝒦.a i * (T i).spread + 𝒦.s) * (T i).unit ≤ w i) →
    ∃ᶠ N : ℕ in Filter.atTop, ∃ R : 𝒦.Rees, R.Good ∧ (∀ c, Nonempty (R.Special c)) ∧
      R.Polarised (fun i => N • 𝒦.side A 0 (w + e) i) (fun i => N • 𝒦.side A e w i + (𝒦.L false + 𝒦.L true, 0)) ∧
      ∀ c : 𝒦.Site false, R.Detects ((𝒦.chart c).pt ((T false).point z.z))

end Carrier
end ArthurParameters.Cut
