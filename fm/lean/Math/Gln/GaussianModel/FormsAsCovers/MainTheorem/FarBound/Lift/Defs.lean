import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.PolarisationIndependence.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.WideWindow
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.ClosureProperties
import Gln.GaussianModel.Ramanujan.LengthCategory.Operators

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology GenericFibreTheory.Rational Robustness.Ranks
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh)
open Transport.Frame (irreg IsSharp)
open scoped Grand.GradedComplexes

structure Numbers (r : ℕ) [NeZero r] where
  (b o N : ℕ)
  (C₀ C : ℝ)
  z : Fin (r + 1) → ℂ
  sum : ∑ n, z n = 1
  big : 10 ^ 12 ≤ C ∧ cost r N ≤ C
  order : 2 ≤ o ∧ o + r ≤ N
  wide : r + 1 + margin r ≤ b ∧ b < o ∧ o + margin r ≤ N ∧ r + 8 ≤ margin r
  σ (i : Frame.Case r) : i.G → Stability (i.𝔸.Mod i.c.R)
  comes : (∀ (i : Frame.Case r) (X : i.s.D), IsZero X) ∨ ∃ ρ : ℕ, ∀ (i : Frame.Case r) h, IsAmple i.A h → Same.Comes i ((ρ : ℝ)⁻¹ • h) (σ i h)
  uniform (i : Frame.Case r) (h : i.G) : IsAmple i.A h → Same.Uniform i h fun c => σ ⟨i.A, c⟩ h
  same (i : Frame.Case r) : (∀ h, IsAmple i.A h → IsSharp i.A h C₀ z (σ i h)) ∧
    ∀ ⦃h g⦄ (y : Subring.center i.B) ⦃X⦄, IsAmple i.A h → g ∈ i.A.nef → y.1 ∈ i.𝒜 g → IsIso (sec y g X) →
      ∀ θ, ((σ i (h + g)).below θ X ↔ (σ i h).below θ X) ∧ ((σ i (h + g)).above θ X ↔ (σ i h).above θ X)
  window (i : Frame.Case r) {h : i.G} {σ : Stability (i.𝔸.Mod i.c.R)} :
    Rate.Moves i.𝒜 .univ → IsSharp i.A h C₀ z σ → IsWindow i.A h (r + 1) b N C (σ.comap (tw _ _ (o • h)))

def numbers (r : ℕ) [NeZero r] : Numbers r := Nonempty.some <| by
  obtain ⟨C₀, z, σ, sum, comes, uniform, same⟩ := exists_same r
  obtain ⟨b, o, N, ⟨l, k⟩, _, w⟩ := exists_wide_window r (margin r) r.lt_add_one
  have : r + 8 ≤ margin r := ((Products.First.exists_spread r (2 * r + 12)).and (eventually_ge_atTop (r + 8))).exists.choose_spec.2
  obtain ⟨C, big, w⟩ := (((eventually_ge_atTop _).and (eventually_ge_atTop _)).and (w C₀)).exists
  exact ⟨b, o, N, C₀, C, z, sum, big, ⟨l, k⟩, by omega, σ, comes, uniform, same, fun i _ _ => w i⟩

def huge (r : ℕ) [NeZero r] : ℝ := (numbers r).C ^ 10

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] (A : Rich 𝔸)

structure Chart where
  {n : ℕ}
  u : Axes.Form 𝒜
  s : Fin n → Axes.Form 𝒜
  deg (k : Fin n) : (s k).g = u.g
  noZero : 𝔸.NoZero (.range fun k => (s k).x)
  nef : u.g ∈ A.nef

abbrev Frac := Σ c : Chart A, Fin c.n

inductive Sym | row | sec (x : B) | frac (f : Frac A)

structure Support [NeZero r] where
  h : G
  U : Set B
  charts : Set (Chart A)
  kill : Set (Axes.Form 𝒜)
  nil : Set (Axes.Form 𝒜)
  ample : IsAmple A h
  moves : Rate.Moves 𝒜 .univ
  small : ∀ y ∈ Chart.u '' charts ∪ kill, Dom A ((huge r)⁻¹ • h) y.g
  concave : ∀ y ∈ nil, ∃ u ∈ Submonoid.closure (Chart.u '' charts), u.g - y.g ∈ A.nef

variable {A}

def Inv (𝒰 : Set (Chart A)) (X : 𝔸.Mod R) : Prop := ∀ c ∈ 𝒰, IsIso (sec c.u.cen c.u.g X)

abbrev Arrows (𝒰 : Set (Chart A)) : Set (B × List (Frac A)) := {i | ∀ f ∈ i.2, f.1 ∈ 𝒰}

def wordOp {C : Type*} [Category C] {X : C} (ω : Sym A → (X ⟶ X)) (i : B × List (Frac A)) : X ⟶ X := i.2.foldr (fun f e => ω (.frac f) ≫ e) (ω (.sec i.1))

def imageInvarianceDefectLeak {C : Type*} [Category C] [Abelian C] [SemiLength C] {T X X' : C} (p : T ⟶ X) (p' : T ⟶ X') (e : X ⟶ X) (e' : X' ⟶ X') : ℝ :=
  rank (biprod.lift (p ≫ e) (p' ≫ e') ≫ cokernel.π (biprod.lift p p'))

variable [NeZero r]

def charge (h : G) (X : 𝔸.Mod R) : ℂ := ∑ n, (numbers r).z n * X.obj.chi (n.1 • h + (numbers r).o • h)

def lean (h : G) (X : 𝔸.Mod R) : ℝ := (Complex.exp .I * charge h X).re

namespace Support
variable (D : Support A)

structure Has (X : 𝔸.Mod R) : Prop where
  thick : Tendsto (fun θ : ℝ => thin D.U D.h (θ • D.h) X) (𝓝[>] 0) (𝓝 0)
  inv : Inv D.charts X
  kill : ∀ y ∈ D.kill, sec y.cen y.g X = 0
  nil : ∀ y ∈ D.nil, Nil y X.obj

structure IsTest (t : 𝔸.Mod R → ℝ) : Prop where
  add ⦃X Y Z : 𝔸.Mod R⦄ : IsExt X Y Z → D.Has X → D.Has Y → D.Has Z → t Y = t X + t Z
  le ⦃X : 𝔸.Mod R⦄ : D.Has X → huge r * |t X| ≤ size D.h X

structure Near {X : Spaces R} (ω : Sym A → (X ⟶ X)) (F : 𝔸.Mod R) (e : ℝ) where
  fst : X ⟶ (coh 0 F).obj ((r + 1) • D.h)
  snd : X ⟶ (coh 0 F).obj ((numbers r).b • D.h)
  has : D.Has F
  reg : ∀ n ∈ Finset.Icc 1 (numbers r).N, irreg F (n • D.h) ≤ e
  row : ω .row ≫ snd = snd
  sec (x : B) : ω (.sec x) ≫ snd = fst ≫ (coh 0 F).act _ _ x
  frac (f : Frac A) : f.1 ∈ D.charts → ω (.frac f) ≫ fst ≫ (coh 0 F).act _ ((r + 1) • D.h + f.1.u.g) f.1.u.x = fst ≫ (coh 0 F).act _ _ (f.1.s f.2).x
  onto : len (cokernel fst) ≤ e ∧ len (cokernel snd) ≤ e
  inj : rank (ω .row) ≤ rank snd + e

end Support
end FormsAsCovers.Summit.Far.Lift
