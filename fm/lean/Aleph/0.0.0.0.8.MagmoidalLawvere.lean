import Aleph.«0.0.0.0.0.MinusOne»

/-!
# Aleph.MinusOne.MagmoidalLawvere — substructural Lawvere fixed-point lemma

AuthorityEffect: None.

Instantiates `PointedMagmoidalDiag` on Lean types (`typeMagmoidalDiag`),
deriving `functionalLawvere_from_magmoidal`, its universe-polymorphic lift
`functionalLawvere_from_magmoidal_poly`, and the represented-confrontation
diagonal refusal `confrontation_lawvere_from_magmoidal` directly from
`magmoidal_lawvere_fixed_point`.

Note on generality: non-total confrontations (`confrontation_lawvere_missing_image`
in `0.0.0.0.0.MinusOne`) do not assume a total evaluation map
`E : Rows → Rows → Polarity` and therefore remain strictly more general than
the total-function specialization `typeMagmoidalDiag`.

Terms: Lean core `Init`; universes `u, v`; the `PointedMagmoidalDiag` fields
and the `weakRowSurj` hypothesis.
-/

set_option autoImplicit false

namespace Aleph.MinusOne

universe u v

set_option linter.checkUnivs false in
/-- Minimal categorical layer for Lawvere's fixed-point theorem:
    no Cartesian projections, no terminal `bang`, no monoidal coherence — ONLY
    composition, a binary magma `tensorObj`/`tensorHom`, a designated point `pt`,
    and a local diagonal `diag` natural on `pt`-points. -/
structure PointedMagmoidalDiag where
  Obj         : Type u
  Hom         : Obj → Obj → Type v
  comp        : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  comp_assoc  : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
                  comp (comp h g) f = comp h (comp g f)
  tensorObj   : Obj → Obj → Obj
  tensorHom   : {A B C D : Obj} → Hom A B → Hom C D → Hom (tensorObj A C) (tensorObj B D)
  pt          : Obj
  diag        : (A : Obj) → Hom A (tensorObj A A)
  diag_pt_nat : ∀ {A : Obj} (a : Hom pt A),
                  comp (diag A) a = comp (tensorHom a a) (diag pt)

theorem magmoidal_lawvere_fixed_point (M : PointedMagmoidalDiag.{u, v})
    {A C : M.Obj} (F : M.Hom (M.tensorObj A A) C)
    (weakRowSurj : ∀ g : M.Hom A C, ∃ a : M.Hom M.pt A,
      ∀ x : M.Hom M.pt A, M.comp F (M.comp (M.tensorHom a x) (M.diag M.pt)) = M.comp g x)
    (t : M.Hom C C) :
    ∃ y : M.Hom M.pt C, M.comp t y = y := by
  let g : M.Hom A C := M.comp t (M.comp F (M.diag A))
  cases weakRowSurj g with
  | intro a ha =>
    refine ⟨M.comp F (M.comp (M.diag A) a), ?_⟩
    have h1 : M.comp (M.comp t (M.comp F (M.diag A))) a =
        M.comp t (M.comp F (M.comp (M.diag A) a)) :=
      Eq.trans (M.comp_assoc t (M.comp F (M.diag A)) a)
        (congrArg (M.comp t) (M.comp_assoc F (M.diag A) a))
    exact Eq.trans h1.symm
      (Eq.trans (ha a).symm (congrArg (M.comp F) (M.diag_pt_nat a).symm))

#print axioms magmoidal_lawvere_fixed_point

/-! ## Instantiation on Lean types and bridge to `MinusOne` Lawvere theorems -/

/-- Cartesian `Type u` as a `PointedMagmoidalDiag`. -/
def typeMagmoidalDiag : PointedMagmoidalDiag.{u + 1, u} where
  Obj := Type u
  Hom A B := A → B
  comp g f := fun x => g (f x)
  comp_assoc _ _ _ := rfl
  tensorObj A B := A × B
  tensorHom f g p := (f p.1, g p.2)
  pt := PUnit
  diag _ a := (a, a)
  diag_pt_nat _ := rfl

/-- Functional Lawvere fixed-point theorem (same universe) derived directly
from `magmoidal_lawvere_fixed_point typeMagmoidalDiag`. -/
theorem functionalLawvere_from_magmoidal {A Y : Type u}
    (E : A → A → Y)
    (hrep : ∀ g : A → Y, ∃ a : A, ∀ x : A, E a x = g x)
    (t : Y → Y) :
    ∃ y : Y, t y = y := by
  have weak : ∀ g : typeMagmoidalDiag.{u}.Hom A Y,
      ∃ a : typeMagmoidalDiag.{u}.Hom typeMagmoidalDiag.{u}.pt A,
      ∀ x : typeMagmoidalDiag.{u}.Hom typeMagmoidalDiag.{u}.pt A,
        typeMagmoidalDiag.{u}.comp (fun p : A × A => E p.1 p.2)
          (typeMagmoidalDiag.{u}.comp (typeMagmoidalDiag.{u}.tensorHom a x)
            (typeMagmoidalDiag.{u}.diag typeMagmoidalDiag.{u}.pt)) =
          typeMagmoidalDiag.{u}.comp g x := by
    intro g
    obtain ⟨a, ha⟩ := hrep g
    exact ⟨fun _ => a, fun x => funext fun u => ha (x u)⟩
  obtain ⟨y, hy⟩ := magmoidal_lawvere_fixed_point typeMagmoidalDiag.{u}
    (A := A) (C := Y) (fun p => E p.1 p.2) weak t
  exact ⟨y PUnit.unit, congrArg (fun f : PUnit.{u + 1} → Y => f PUnit.unit) hy⟩

/-- Universe-polymorphic functional Lawvere fixed-point theorem derived from
`typeMagmoidalDiag.{max u v}` via `ULift`. -/
theorem functionalLawvere_from_magmoidal_poly {A : Type u} {Y : Type v}
    (E : A → A → Y)
    (hrep : ∀ g : A → Y, ∃ a : A, ∀ x : A, E a x = g x)
    (t : Y → Y) :
    ∃ y : Y, t y = y := by
  let E' : ULift.{max u v} A → ULift.{max u v} A → ULift.{max u v} Y :=
    fun a b => ULift.up (E a.down b.down)
  have hrep' : ∀ g' : ULift.{max u v} A → ULift.{max u v} Y,
      ∃ a' : ULift.{max u v} A, ∀ x' : ULift.{max u v} A, E' a' x' = g' x' := by
    intro g'
    obtain ⟨a, ha⟩ := hrep (fun x => (g' (ULift.up x)).down)
    exact ⟨ULift.up a, fun x' => congrArg ULift.up (ha x'.down)⟩
  obtain ⟨y', hy'⟩ := functionalLawvere_from_magmoidal E' hrep'
    (fun y => ULift.up (t y.down))
  exact ⟨y'.down, congrArg ULift.down hy'⟩

/-- Bridge to `Aleph.MinusOne.RepresentsConfrontation`: if a confrontation has
a total evaluator `E` on `Rows × Rows`, no row represents the diagonal-flipped
column (derived directly via `functionalLawvere_from_magmoidal_poly`). -/
theorem confrontation_lawvere_from_magmoidal {S : Confrontation.{u}}
    {Rows : Port S.Tok → Prop}
    {E : { a : Port S.Tok // Rows a } → { c : Port S.Tok // Rows c } → Polarity}
    (hE : RepresentsConfrontation S Rows Rows E) :
    ¬ ∃ a : { p : Port S.Tok // Rows p },
      ∀ c : { p : Port S.Tok // Rows p },
        HasVerdict S a.1 c.1 (E c c).flip := by
  rintro ⟨a, ha⟩
  have hdiag : (E a a).flip = E a a :=
    ((hE a a (E a a).flip).mpr (ha a)).symm
  exact Polarity.flip_fpf (E a a) hdiag

/-- Total surjectivity of a represented confrontation onto all `Rows → Polarity`
columns is impossible by `functionalLawvere_from_magmoidal_poly` applied to `Polarity.flip`. -/
theorem confrontation_no_total_surjection_from_magmoidal {S : Confrontation.{u}}
    {Rows : Port S.Tok → Prop}
    {E : { a : Port S.Tok // Rows a } → { c : Port S.Tok // Rows c } → Polarity}
    (_hE : RepresentsConfrontation S Rows Rows E) :
    ¬ ∀ g : { p : Port S.Tok // Rows p } → Polarity,
      ∃ a : { p : Port S.Tok // Rows p }, ∀ c, E a c = g c := by
  intro hrep
  obtain ⟨y, hy⟩ := functionalLawvere_from_magmoidal_poly E hrep Polarity.flip
  exact Polarity.flip_fpf y hy

#print axioms typeMagmoidalDiag
#print axioms functionalLawvere_from_magmoidal
#print axioms functionalLawvere_from_magmoidal_poly
#print axioms confrontation_lawvere_from_magmoidal
#print axioms confrontation_no_total_surjection_from_magmoidal

end Aleph.MinusOne

