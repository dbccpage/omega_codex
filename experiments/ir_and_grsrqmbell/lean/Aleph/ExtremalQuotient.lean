/-
  Aleph/Exhaustion/ExtremalQuotient.lean
  Ledger IDs: E08 (exact extremal monoid `I_*`), E09 (`I_*` is not finitely generated).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/

import Init

namespace Aleph.Exhaustion

/-- Ordered pair of natural numbers `(d_-, d_+)`. -/
structure Pt where
  a : Nat
  b : Nat
deriving DecidableEq

def Pt.zero : Pt := ⟨0, 0⟩
def Pt.add (x y : Pt) : Pt := ⟨x.a + y.a, x.b + y.b⟩

/-- The extremal exhaustion monoid `I_* = {(0,0)} ∪ {(a,b) ∈ ℕ² : 1 ≤ a ≤ b}`. -/
def Istar (p : Pt) : Prop :=
  p = Pt.zero ∨ (1 ≤ p.a ∧ p.a ≤ p.b)

theorem Istar_zero_mem : Istar Pt.zero := Or.inl rfl

theorem Istar_add_closed {x y : Pt} (hx : Istar x) (hy : Istar y) :
    Istar (Pt.add x y) := by
  rcases hx with rfl | ⟨hx1, hx2⟩
  · cases y with | mk ya yb =>
    simpa [Pt.zero, Pt.add] using hy
  · rcases hy with rfl | ⟨hy1, hy2⟩
    · cases x with | mk xa xb =>
      exact Or.inr ⟨by dsimp [Pt.add, Pt.zero]; omega, by dsimp [Pt.add, Pt.zero]; omega⟩
    · exact Or.inr ⟨by dsimp [Pt.add]; omega, by dsimp [Pt.add]; omega⟩

theorem Istar_first_zero {p : Pt} (hp : Istar p) (h0 : p.a = 0) : p = Pt.zero := by
  rcases hp with h | ⟨ha, _⟩
  · exact h
  · omega

/-- Every element `(1, m) ∈ I_*` is indecomposable. -/
theorem Istar_indecomposable {x u v : Pt}
    (hx1 : x.a = 1) (hu : Istar u) (hv : Istar v) (h : x = Pt.add u v) :
    u = x ∨ v = x := by
  have hsum : u.a + v.a = 1 := by
    have := congrArg Pt.a h
    dsimp [Pt.add] at this
    omega
  have hz : u.a = 0 ∨ v.a = 0 := by omega
  rcases hz with hu0 | hv0
  · right
    have hu00 : u = Pt.zero := Istar_first_zero hu hu0
    cases x; cases v; subst hu00
    dsimp [Pt.add, Pt.zero] at h
    injection h with h1 h2
    simp [Nat.zero_add] at h1 h2
    subst h1; subst h2; rfl
  · left
    have hv00 : v = Pt.zero := Istar_first_zero hv hv0
    subst hv00
    cases x with | mk xa xb =>
    cases u with | mk ua ub =>
    dsimp [Pt.add, Pt.zero] at h
    injection h with h1 h2
    have h1' : xa = ua := by omega
    have h2' : xb = ub := by omega
    subst h1'; subst h2'; rfl

/-- Sum of a finite word of points in `Pt`. -/
def wordSum : List Pt → Pt
  | [] => Pt.zero
  | g :: gs => Pt.add g (wordSum gs)

/-- Sum of a finite list of natural numbers. -/
def natSum : List Nat → Nat
  | [] => 0
  | n :: ns => n + natSum ns

theorem wordSum_mem_Istar {l : List Pt} (hl : ∀ g, g ∈ l → Istar g) :
    Istar (wordSum l) := by
  induction l with
  | nil => exact Istar_zero_mem
  | cons g gs ih =>
      exact Istar_add_closed (hl g (List.Mem.head _)) (ih (fun x hx => hl x (List.Mem.tail _ hx)))

theorem word_mem_of_sum_eq {l : List Pt} (hl : ∀ g, g ∈ l → Istar g)
    {m : Nat} (hsum : wordSum l = ⟨1, m⟩) : ⟨1, m⟩ ∈ l := by
  induction l with
  | nil =>
      dsimp [wordSum, Pt.zero] at hsum
      injection hsum with h1 _
      omega
  | cons g gs ih =>
      have hg : Istar g := hl g (List.Mem.head _)
      have hgs : ∀ x, x ∈ gs → Istar x := fun x hx => hl x (List.Mem.tail _ hx)
      have hw : Istar (wordSum gs) := wordSum_mem_Istar hgs
      have hind := Istar_indecomposable (x := ⟨1, m⟩) rfl hg hw hsum.symm
      rcases hind with rfl | hrest
      · exact List.Mem.head _
      · exact List.Mem.tail _ (ih hgs hrest)

theorem mem_le_natSum {G : List Pt} {g : Pt} (hg : g ∈ G) :
    g.b + 1 ≤ natSum (G.map (fun p => p.b + 1)) := by
  induction G with
  | nil => cases hg
  | cons a t ih =>
      cases hg with
      | head _ =>
          dsimp [List.map, natSum]
          omega
      | tail _ hmem =>
          have := ih hmem
          dsimp [List.map, natSum]
          omega

/-- Finite generation of `I_*` by a finite generator list `G ⊆ I_*`. -/
def GeneratedBy (G : List Pt) : Prop :=
  (∀ g, g ∈ G → Istar g) ∧
  ∀ x : Pt, Istar x → ∃ l : List Pt, (∀ g, g ∈ l → g ∈ G) ∧ wordSum l = x

/-- E09: The extremal exhaustion monoid `I_*` is not finitely generated. -/
theorem extremal_monoid_not_finitely_generated :
    ¬ ∃ G : List Pt, GeneratedBy G := by
  rintro ⟨G, hGI, hgen⟩
  let B : Nat := natSum (G.map (fun p => p.b + 1))
  have hpoint : Istar ⟨1, B + 1⟩ := Or.inr ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le B)⟩
  obtain ⟨l, hlG, hsum⟩ := hgen ⟨1, B + 1⟩ hpoint
  have hlI : ∀ g, g ∈ l → Istar g := fun g hg => hGI g (hlG g hg)
  have hmemL : ⟨1, B + 1⟩ ∈ l := word_mem_of_sum_eq hlI hsum
  have hmemG : ⟨1, B + 1⟩ ∈ G := hlG ⟨1, B + 1⟩ hmemL
  have hle : (B + 1) + 1 ≤ B := mem_le_natSum hmemG
  omega

end Aleph.Exhaustion
