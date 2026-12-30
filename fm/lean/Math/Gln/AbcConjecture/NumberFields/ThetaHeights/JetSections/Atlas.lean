module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.JetSections.Minors

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Section

open MvPolynomial

structure Setting (k : Type) [Field k] where
  Base : Type
  Red : Type
  Chart : Type
  Func : Type
  Form : Type
  Frame : Type
  Coord : Type
  [baseRing : CommRing Base]
  [redRing : CommRing Red]
  [redAlgebra : Algebra k Red]
  [formFintype : Fintype Form]
  [funcFintype : Fintype Func]
  [coordFintype : Fintype Coord]
  [coordDecEq : DecidableEq Coord]
  dim : ℕ
  order : ℕ
  formOrder : ℕ
  rank : ℕ
  red : Base →+* Red
  grade : ℕ → Submodule k Red
  [graded : GradedAlgebra grade]
  frame : Frame → Coord → Base
  jacobian : Frame → Base
  jacobianDegree : ℕ
  jacobian_mem : ∀ f, red (jacobian f) ∈ grade jacobianDegree
  funcDegree : ℤ
  formDegree : ℤ
  volumeDegree : ℤ

attribute [instance] Setting.baseRing Setting.redRing Setting.redAlgebra Setting.formFintype
  Setting.funcFintype Setting.coordFintype Setting.coordDecEq Setting.graded

variable {k : Type} [Field k]

abbrev Setting.Label (𝒮 : Setting k) : Type :=
  (Fin 𝒮.rank → 𝒮.Func) × (Fin 𝒮.dim ⊕ Fin 𝒮.rank → 𝒮.Form)

def Setting.weight (𝒮 : Setting k) (p : ℕ) : ℤ :=
  𝒮.rank * 𝒮.funcDegree + (𝒮.dim + 𝒮.rank) * 𝒮.formDegree +
    p * (𝒮.volumeDegree + 𝒮.dim * 𝒮.jacobianDegree)

structure Model (𝒮 : Setting k) (R : Type) [CommRing R] [Algebra k R] where
  LiftBase : Type
  Lift : Type
  Total : Type
  [liftBaseRing : CommRing LiftBase]
  [liftRing : CommRing Lift]
  [totalRing : CommRing Total]
  [baseAlgebra : Algebra 𝒮.Base LiftBase]
  [liftAlgebra : Algebra LiftBase Lift]
  [totalAlgebra : Algebra R Total]
  datum : Datum 𝒮.dim 𝒮.order 𝒮.formOrder 𝒮.Chart LiftBase Lift R Total
  coord : 𝒮.Red →ₐ[k] R
  base_algebraMap : ∀ t, datum.base (algebraMap 𝒮.Base LiftBase t) = coord (𝒮.red t)
  smooth : Algebra.FormallySmooth ℤ LiftBase
  smooth_base : Algebra.FormallySmooth 𝒮.Base LiftBase
  weakFrame : ∀ f, WeakFrame ℤ (fun i => algebraMap 𝒮.Base LiftBase (𝒮.frame f i))
    (algebraMap 𝒮.Base LiftBase (𝒮.jacobian f))
  marking : datum.Marking 𝒮.Func 𝒮.Form
  rankBound : marking.RankBound 𝒮.rank

attribute [instance] Model.liftBaseRing Model.liftRing Model.totalRing Model.baseAlgebra
  Model.liftAlgebra Model.totalAlgebra

structure Model.Restriction {𝒮 : Setting k} {R R' : Type} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] (M : Model 𝒮 R) (M' : Model 𝒮 R')
    extends M.datum.Morphism M'.datum where
  onBase_algebraMap : ∀ t, onBase (algebraMap _ _ t) = algebraMap 𝒮.Base M'.LiftBase t
  onCoeff_coord : ∀ a, onCoeff (M.coord a) = M'.coord a
  onCoeff_injective : Function.Injective onCoeff
  compatible : M.marking.Compatible M'.marking toTargetMap 1 1
  det_matrix : matrix.det = 1

structure Model.Scaling {𝒮 : Setting k} {R : Type} [CommRing R] [Algebra k R] (M : Model 𝒮 R)
    (Γ : M.datum.Grading) (t : kˣ) extends M.datum.TargetMap M.datum where
  onRed : 𝒮.Red →ₐ[k] 𝒮.Red
  onRed_apply : ∀ d, ∀ a ∈ 𝒮.grade d, onRed a = (t : k) ^ d • a
  onCoeff_coord : ∀ a, onCoeff (M.coord a) = M.coord (onRed a)
  onFun_red : ∀ d, ∀ v ∈ Γ.degree d,
    onFun (M.datum.red v) = algebraMap k R ((t : k) ^ d) • M.datum.red v
  compatible : M.marking.Compatible M.marking toTargetMap (algebraMap k R (t ^ 𝒮.funcDegree))
    (algebraMap k R (t ^ 𝒮.formDegree))
  det_matrix : matrix.det = algebraMap k R (t ^ 𝒮.volumeDegree)

structure Atlas (𝒮 : Setting k) where
  Gen : Type
  Index : Type
  Loc : Index → Type
  [genRing : CommRing Gen]
  [genNontrivial : Nontrivial Gen]
  [genAlgebra : Algebra k Gen]
  [locRing : ∀ a, CommRing (Loc a)]
  [locAlgebra : ∀ a, Algebra k (Loc a)]
  gen : Model 𝒮 Gen
  loc : ∀ a, Model 𝒮 (Loc a)
  res : ∀ a, (loc a).Restriction gen
  coord_injective : Function.Injective gen.coord
  exists_coord : ∀ z : Gen, (∀ a, ∃ w, (res a).onCoeff w = z) → ∃ w, gen.coord w = z
  isUnit_jacobian : ∀ f, IsUnit (gen.coord (𝒮.red (𝒮.jacobian f)))
  split : ∀ a, (loc a).marking.Split
  grading : gen.datum.Grading
  frame_mem : ∀ f i, algebraMap _ gen.LiftBase (𝒮.frame f i) ∈ grading.baseDegree 1
  scaling : ∀ t, gen.Scaling grading t

attribute [instance] Atlas.genRing Atlas.genNontrivial Atlas.genAlgebra Atlas.locRing
  Atlas.locAlgebra

namespace Atlas

variable {𝒮 : Setting k} (𝒜 : Atlas 𝒮) {A : Type} [CommRing A]

def Covers (x : 𝒮.Red →+* A) : Prop :=
  ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ c ∈ s, ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* Localization.Away c),
    ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)

def Regular (x : 𝒮.Red →+* A) : Prop :=
  ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* A), (∀ w, y ((𝒜.loc a).coord w) = x w) ∧
    (∃ e : (𝒜.loc a).datum.chart (𝒜.loc a).datum.origin →+* A,
      ∀ w, e (algebraMap _ _ w) = y w) ∧
    ∃ β : Fin 𝒮.rank → 𝒮.Func, LinearIndependent A fun b => (𝒜.loc a).marking.values y
      ((𝒜.loc a).datum.differential ((𝒜.loc a).marking.func (β b)))

end Atlas

noncomputable def Setting.value (𝒮 : Setting k) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (f : 𝒮.Frame) (P : MvPolynomial 𝒮.Coord 𝒮.Red) : A :=
  eval₂ x (fun i => δ (𝒮.frame f i)) P

structure Atlas.IsSection {𝒮 : Setting k} (𝒜 : Atlas 𝒮) (p : ℕ)
    (P : 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop where
  totalDegree_le : ∀ f, (P f).totalDegree ≤ 𝒮.dim
  coeff_mem : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
    ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.weight p ∧ (P f).coeff I ∈ 𝒮.grade d
  translate : ∀ f (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
    eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P f) = eval₂ x t (P f)
  cross : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.Covers x →
    IsJet p (x.comp 𝒮.red) 1 δ → ∀ f f',
      x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.value x δ f (P f) =
        x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.value x δ f' (P f')

def SectionsExist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : Setting k)
    (𝒜 : Atlas 𝒮), ∃ P : 𝒮.Label → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red,
      (∀ l, 𝒜.IsSection p (P l)) ∧
      ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.Regular x →
        x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def SectionAtPoints : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : Setting k)
    (𝒜 : Atlas 𝒮) (D : Type) [Finite D] (A : D → Type) [∀ j, Field (A j)]
    [∀ j, Algebra k (A j)] (x : ∀ j, 𝒮.Red →ₐ[k] A j) (t : ∀ j, 𝒮.Coord → A j)
    (f : D → 𝒮.Frame), (∀ j, 𝒜.Regular (x j : 𝒮.Red →+* A j)) →
    (∀ j, x j (𝒮.red (𝒮.jacobian (f j))) ≠ 0) →
      ∃ P, 𝒜.IsSection p P ∧ ∀ j, eval₂ (x j : 𝒮.Red →+* A j) (t j) (P (f j)) ≠ 0

end AbcNumberFields.ThetaHeights.Section
