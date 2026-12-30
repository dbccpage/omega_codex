import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
open Function SurfaceGroup

variable {G H : Type} [Group G] [Group H] {h s g n : ℕ}

def dom (R : Subgroup (G × H)) : Subgroup G := R.map (.fst G H)

theorem mem_dom {R : Subgroup (G × H)} {x : G} : x ∈ dom R ↔ ∃ y, (x, y) ∈ R := by simp [dom]

def image (R : Subgroup (G × H)) (S : Set G) : Set H := {y | ∃ x ∈ S, (x, y) ∈ R}

structure IsGraph (R : Subgroup (G × H)) : Prop where
  finiteIndex : (dom R).FiniteIndex
  eq_one : ∀ y, (1, y) ∈ R → y = 1
  surjective : ∀ y, ∃ x, (x, y) ∈ R

def loops (i : Fin n) (t : SurfaceGroup g n) : Set (SurfaceGroup g n) :=
  Set.range fun k : ℤ => t * c i ^ k * t⁻¹

def IsOld (x : SurfaceGroup g (n + 1)) : Prop := x = 1 ∨ ∃ (i : Fin n) (t : _), x ∈ loops i.castSucc t

structure IsPointedCover (R : Subgroup (SurfaceGroup h (s + 1) × SurfaceGroup g (n + 1))) : Prop
    extends IsGraph R where
  last : (c (.last s), c (.last n)) ∈ R
  off : ∀ t ∉ dom R, (t * c (.last s) * t⁻¹, 1) ∈ R
  old : ∀ x y, (x, y) ∈ R → IsOld x → IsOld y
  cusp : ∀ j : Fin n, ∃ x, IsOld x ∧ (x, c j.castSucc) ∈ R
  ker : ∀ x, (x, 1) ∈ R →
    x ∈ Subgroup.closure {x | IsOld x ∧ (x, 1) ∈ R ∨ ∃ t ∉ dom R, x = t * c (.last s) * t⁻¹}

def base (R : Subgroup (SurfaceGroup h (s + 1) × SurfaceGroup g (n + 1))) :
    Subgroup (SurfaceGroup h s × SurfaceGroup g n) :=
  R.map (.prodMap (fill (s.le_add_right 1)) (fill (n.le_add_right 1)))

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
