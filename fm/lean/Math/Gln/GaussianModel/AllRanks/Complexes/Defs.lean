import Gln.GaussianModel.AllRanks.Complexes.HilbertPolynomialAction
import Gln.GaussianModel.Ramanujan.Descent.ProductOfLines
import Gln.GaussianModel.Ramanujan.Descent.RoofCube
import Gln.GaussianModel.Ramanujan.Sheaf.Elements
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section
namespace Grand
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Descent

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {r r' n : ℕ}

variable (𝒜) in
abbrev selfMod : GrMod 𝒜 (ModuleCat.{0} ℤ) :=
  .mk' (fun a => .of ℤ (𝒜 a)) (fun a b x h => ModuleCat.ofHom <| AddMonoidHom.toIntLinearMap <|
      .mk' (fun y => ⟨x * y, sub_add_cancel b a ▸ SetLike.mul_mem_graded h y.2⟩) fun _ _ => Subtype.ext (mul_add ..))
    (fun _ _ _ _ _ _ => by ext; exact add_mul ..) (fun _ _ => by ext; exact one_mul _) fun _ _ _ _ _ _ _ _ => by ext; exact mul_assoc ..

theorem selfMod_act {a b : G} {x : B} (h : x ∈ 𝒜 (b - a)) (y : 𝒜 a) : ((selfMod 𝒜).act a b x y).1 = x * y := by rw [GrMod.mk'_act h]; rfl

class FineAxes (𝔸 : Axes 𝒜 r) : Prop where
  ne_zero : r ≠ 0
  central (g : G) : ∃ n : ℕ, 𝔸.NoZero {z | z ∈ 𝒜 (g + n • 𝔸.h) ∧ ∀ y, Commute z y}
  regular : ∀ᶠ n : ℕ in .atTop, 𝔸.Good (selfMod 𝒜) (n • 𝔸.h)

def GradedComplexes.IsClass (𝔸 : Axes 𝒜 r) (Z : Set (Form 𝒜)) (P : G → ℝ) : Prop :=
  ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (E : 𝔸.Large R), isFin _ E ∧ (∀ y ∈ Z, Large.Nil y E) ∧ E.chi = P

def nullOn (𝔸 : Axes 𝒜 r) (Z : Set (Form 𝒜)) : Ideal (MvPolynomial G ℝ) where
  carrier := {ζ | ∀ P : PolyFun G, GradedComplexes.IsClass 𝔸 Z P → ζ • P = 0}
  zero_mem' _ _ := zero_smul ..
  add_mem' a b P h := by rw [add_smul, a P h, b P h, add_zero]
  smul_mem' _ _ a P h := by rw [smul_eq_mul, mul_smul, a P h, smul_zero]

structure AxesMap (𝔸' : Axes 𝒜' r') (𝔸 : Axes 𝒜 r) where
  deg : G' →+ G
  ring : B' →+* B
  mem (g) : ∀ x ∈ 𝒜' g, ring x ∈ 𝒜 (deg g)
  central (i) (y : B) : Commute (ring (𝔸'.x i)) y
  noZero : 𝔸.NoZero (.range fun i => ring (𝔸'.x i))

structure SameSheaf {𝔸' : Axes 𝒜' r} {𝔸 : Axes 𝒜 r} (φ : Hom 𝔸' 𝔸) : Prop where
  inj (g) : ∀ x ∈ 𝒜' g, φ.ring x = 0 → x = 0
  onto (g) : ∃ n : ℕ, ∀ y ∈ 𝒜 (φ.deg (n • 𝔸'.h + g)), ∃ x ∈ 𝒜' (n • 𝔸'.h + g), φ.ring x = y

variable {K : Type} [Field K] {C : LenCat K}

def GoodFrom {C : Type} [SmallCategory C] [Abelian C] (𝔸 : Axes 𝒜 r) (M : GrMod 𝒜 C) (g : G) : Prop := ∀ n : ℕ, 𝔸.Good (M.map (FreydMitchellEmbedding C)) (g + n • 𝔸.h)

def HasHilbert (𝔸 : Axes 𝒜 r) (M : GrMod 𝒜 C) (P : G → ℝ) : Prop :=
  ∀ g, ∀ᶠ n : ℕ in .atTop, GoodFrom 𝔸 M (g + n • 𝔸.h) ∧ len (M.obj (g + n • 𝔸.h)) = P (g + n • 𝔸.h)

variable {𝔸 : Axes 𝒜 r}

structure Roofs (L : Fin n → 𝔸.Line) (P : G → ℝ) (g : G) (b : ℕ) (η : ℕ → ℝ) (ρ : ℕ → ℕ) (T : Fin n → Bool → Finset K)
    (N : Cube n ⥤ GrMod 𝒜 C) : Prop where
  good : GoodFrom 𝔸 (N.obj .corner) g
  hilbert : HasHilbert 𝔸 (N.obj .corner) P
  mono (v) (d : ℕ) {W : C} (f : W ⟶ (N.obj v).obj (g + d • 𝔸.h)) : (∀ i, f ≫ (N.obj v).act _ (g + d • 𝔸.h + 𝔸.h) (𝔸.x i) = 0) → f = 0
  disjoint (i) : Disjoint (T i true) (T i false)
  card (j : Fin n) (i : ℕ) : j < i → (T j true).card + (T j false).card ≤ ρ i
  ratio (v i s) : v.side i = some s → ∃ τ : End (N.obj v), Polynomial.aeval τ (∏ t ∈ T i s, (.X - .C t) : Polynomial K) = 0 ∧
    ∀ a, τ.app a ≫ (N.obj v).act a (a + (L i).deg) (L i).x = (N.obj v).act a _ (L i).y
  near (i : Fin n) (u v) (f : u ⟶ v) : Cube.Step i u v → ∀ d ≤ b, isoError ((N.map f).app (g + d • 𝔸.h)) ≤ η (ρ i)

def HasRoofs (L : Fin n → 𝔸.Line) (P : G → ℝ) : Prop :=
  ∀ b, ∃ g, ∀ η : ℕ → ℝ, (∀ l, 0 < η l) → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (C : LenCat K) (N : Cube n ⥤ GrMod 𝒜 C) (ρ : _) (T : _),
    Roofs L P g b η ρ T N

end Grand
