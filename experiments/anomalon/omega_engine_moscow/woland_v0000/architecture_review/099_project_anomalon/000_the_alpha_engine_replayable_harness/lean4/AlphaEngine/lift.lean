/-
Driver B certificates (specs/SPEC_reasoning_upgrade.md §5), on this package's
own chain-complex model.

Coefficients are GF(2), modelled as `Bool` with parity. Cells are `Nat` ids. A
`Complex` assigns every cell its boundary as an indicator on cells. A chain with
explicit finite support is a `List Cell`; its boundary at a cell `j` is the
parity of the sum of its members' boundaries at `j`. Attaching a capping cell
`c` with boundary `ω` is the one new event of the reasoning upgrade.

These theorems certify the construction's contracts: B2 (the cap's boundary is
exactly ω, so ω is a boundary afterwards), B5 (no other cell changes), and B3
(if ω was a cycle, attaching the cap keeps ∂(∂ c) = ∂ ω = 0). They do not model
Python `lift.py` bit-for-bit and are not about the sealed `Derivation` package.
-/
namespace AlphaEngine.Lift

abbrev Cell := Nat
/-- A chain as an indicator on cells (GF(2) coefficients). -/
abbrev Ind := Cell → Bool
/-- A chain with explicit finite support. -/
abbrev Support := List Cell

structure Complex where
  bd : Cell → Ind

/-- The indicator of a support list. -/
def IndOf (l : Support) : Ind := fun i => decide (i ∈ l)

/-- Sum, at cell `j`, of the boundaries of the members of `l`. -/
def bsum (K : Complex) (l : Support) (j : Cell) : Nat :=
  (l.map (fun i => if K.bd i j then 1 else 0)).sum

theorem bsum_nil (K : Complex) (j : Cell) : bsum K [] j = 0 := rfl

theorem bsum_cons (K : Complex) (a : Cell) (t : Support) (j : Cell) :
    bsum K (a :: t) j = (if K.bd a j then 1 else 0) + bsum K t j := rfl

/-- ∂ of a supported chain at `j`, as parity. -/
def bdOf (K : Complex) (l : Support) (j : Cell) : Bool := bsum K l j % 2 == 1

/-- `l` is a cycle: its boundary vanishes everywhere. -/
def IsCycle (K : Complex) (l : Support) : Prop := ∀ j, bdOf K l j = false

/-- The lift event: attach cell `c` with boundary indicator `ω`. -/
def attach (K : Complex) (c : Cell) (ω : Ind) : Complex :=
  ⟨fun i => if i = c then ω else K.bd i⟩

/-- B2: the cap's boundary is exactly ω. -/
theorem attach_bd_self (K : Complex) (c : Cell) (ω : Ind) :
    (attach K c ω).bd c = ω := by
  simp [attach]

/-- B2, the exactness witness: after attachment some cell bounds ω. -/
theorem omega_is_boundary_after_attach (K : Complex) (c : Cell) (ω : Ind) :
    ∃ i, (attach K c ω).bd i = ω :=
  ⟨c, attach_bd_self K c ω⟩

/-- B5: attaching `c` changes no other cell's boundary. -/
theorem attach_bd_other (K : Complex) (c i : Cell) (ω : Ind) (h : i ≠ c) :
    (attach K c ω).bd i = K.bd i := by
  simp [attach, h]

/-- The boundary sum over a support that avoids the fresh cell is unchanged. -/
theorem bsum_attach_of_not_mem (K : Complex) (c : Cell) (ω : Ind) (l : Support)
    (h : c ∉ l) (j : Cell) : bsum (attach K c ω) l j = bsum K l j := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : a ≠ c := fun hac => h (List.mem_cons.mpr (Or.inl hac.symm))
    have ht : c ∉ t := fun hm => h (List.mem_cons.mpr (Or.inr hm))
    rw [bsum_cons, bsum_cons, attach_bd_other K c a ω ha, ih ht]

/-- B3: if `ωl` is a cycle in `K` and the cap `c` is fresh (not in `ωl`), then
`ωl` is still a cycle after attaching `c` with boundary `IndOf ωl`. Since the
cap's boundary is `ωl`, this is ∂(∂ c) = ∂ ωl = 0: the lift preserves ∂² = 0 at
the new cell. -/
theorem d2_zero_new_cell (K : Complex) (c : Cell) (ωl : Support)
    (hfresh : c ∉ ωl) (hcyc : IsCycle K ωl) :
    IsCycle (attach K c (IndOf ωl)) ωl := by
  intro j
  have h := hcyc j
  simp only [bdOf] at h ⊢
  rw [bsum_attach_of_not_mem K c (IndOf ωl) ωl hfresh j]
  exact h

/-- Events are (cell, boundary) pairs; replay folds `attach`. -/
abbrev Event := Cell × Ind

def replay : Complex → List Event → Complex
  | K, [] => K
  | K, (c, ω) :: es => replay (attach K c ω) es

/-- B4: the enlarged complex is the replay of the single lift event. -/
theorem replay_single (K : Complex) (c : Cell) (ω : Ind) :
    replay K [(c, ω)] = attach K c ω := rfl

theorem replay_nil (K : Complex) : replay K [] = K := rfl

end AlphaEngine.Lift
