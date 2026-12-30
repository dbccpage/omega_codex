import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Profinite

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

variable {g n N : ℕ}

def MapsCusp (α : Aut (ProSurface g n)) (i j : Fin n) : Prop :=
  ∃ γ : ProSurface g n, α '' inertia g i = inn γ '' inertia g j

theorem keepsCusps_iff {α : Aut (ProSurface g n)} : KeepsCusps α ↔ ∀ i, MapsCusp α i i := .rfl

def PermutesCusps (α : Aut (ProSurface g n)) : Prop := ∃ e : Equiv.Perm (Fin n), ∀ i, MapsCusp α i (e i)

variable (g n) in
def cuspGroups : Set (Set (ProSurface g n)) := {I | ∃ (i : Fin n) (γ : ProSurface g n), I = inn γ '' inertia g i}

abbrev fillLast : SurfaceGroup g (n + 1) →* SurfaceGroup g n := fill (n.le_add_right 1)

def splitLast : SurfaceGroup g (n + 1) →* SurfaceGroup g (n + 2) :=
  lift a b (Fin.snoc (fun i => c i.castSucc.castSucc) (c (Fin.last n).castSucc * c (.last (n + 1))))
    (by simpa [surfaceWord_succ, mul_assoc] using relation (g := g) (n := n + 1 + 1))

variable (g) in
def braids (h : n ≤ N) : Subgroup (Aut (ProSurface g N)) := ((BraidGroup g h).map hatAut).topologicalClosure

variable (g n) in
abbrev pushes : Subgroup (Aut (ProSurface g (n + 1))) := braids g (n.le_add_right 1)

structure IsStep (α : Aut (ProSurface g n)) (β : Aut (ProSurface g (n + 1))) : Prop where
  fill_apply : ∀ x, hat fillLast (β x) = α (hat fillLast x)
  permutes : PermutesCusps β
  last : MapsCusp β (.last n) (.last n)
  normalises : ∀ p, β * p * β⁻¹ ∈ pushes g n ↔ p ∈ pushes g n

def IsTower (n : ℕ) (β : ∀ N, Aut (ProSurface g N)) : Prop := ∀ N, n ≤ N → IsStep (β N) (β (N + 1))

def Extends (α : Aut (ProSurface g n)) (φ : Aut Tripod) : Prop :=
  ∃ β, IsTower n β ∧ β n = α ∧ ∀ w, β (n + 2) (tripod w) = tripod (φ w)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
