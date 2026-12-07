/-
Faithful reporting: central obstruction, proved in Lean 4 with no Mathlib.

Assumptions in this file:
- A report is a function of the candidate alone.
- The decoder is given the task and the report value.
- Each task is single-valued on its domain.
- Partial domains are the predicate `dom`.
- Retaining `r` means equal report values lie in one fibre of `r`.
- No quotient identifies distinct report values.

Proved here:
- For any task family, equal report values that meet in a task carry the same answer whenever a total decoder exists (`family_decoder_necessary`, no choice). A total decoder exists from that separation condition once `A` is inhabited (`family_decoder_sufficient`, uses `Classical.choice`).
- On the 5-cycle of edge tasks, three explicit report values suffice and two are impossible.
- Each single cycle edge needs two values and does not need one.
- On two disjoint edges retained as two fibres, a fused refining report needs four values, while a side channel plus a tag needs two.

Not proved here:
- The general identity "minimum image = chromatic number" for an arbitrary finite graph. The cycle is the obstruction that shows per-task 2-colorability does not give a 2-valued joint report. The fibre sum and tag maximum are proved on the separating four-vertex example, not for every partition.
-/

def other : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

theorem eq_other {x y : Fin 2} (h : x ≠ y) : y = other x := by
  match x, y with
  | 0, 0 => exact absurd rfl h
  | 0, 1 => rfl
  | 1, 0 => rfl
  | 1, 1 => exact absurd rfl h

theorem other4 (x : Fin 2) : other (other (other (other x))) = x := by
  match x with
  | 0 => rfl
  | 1 => rfl

def col3 : Fin 5 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 2

/-- Oriented cycle edges. The task on `(a,b)` requires answer 0 at `a` and 1 at `b`. -/
def cycleEdge : Fin 5 → Fin 5 → Bool
  | 0, 1 => true
  | 1, 2 => true
  | 2, 3 => true
  | 3, 4 => true
  | 4, 0 => true
  | _, _ => false

theorem c5_three_proper :
    col3 0 ≠ col3 1 ∧ col3 1 ≠ col3 2 ∧ col3 2 ≠ col3 3 ∧
    col3 3 ≠ col3 4 ∧ col3 4 ≠ col3 0 := by
  decide

def dec3 : Fin 5 → Fin 5 → Fin 3 → Nat
  | 0, 1, 0 => 0
  | 0, 1, 1 => 1
  | 1, 2, 1 => 0
  | 1, 2, 0 => 1
  | 2, 3, 0 => 0
  | 2, 3, 1 => 1
  | 3, 4, 1 => 0
  | 3, 4, 2 => 1
  | 4, 0, 2 => 0
  | 4, 0, 0 => 1
  | _, _, _ => 0

theorem c5_decoder_ok :
    dec3 0 1 (col3 0) = 0 ∧ dec3 0 1 (col3 1) = 1 ∧
    dec3 1 2 (col3 1) = 0 ∧ dec3 1 2 (col3 2) = 1 ∧
    dec3 2 3 (col3 2) = 0 ∧ dec3 2 3 (col3 3) = 1 ∧
    dec3 3 4 (col3 3) = 0 ∧ dec3 3 4 (col3 4) = 1 ∧
    dec3 4 0 (col3 4) = 0 ∧ dec3 4 0 (col3 0) = 1 := by
  decide

theorem c5_no_two (c : Fin 5 → Fin 2)
    (h01 : c 0 ≠ c 1) (h12 : c 1 ≠ c 2) (h23 : c 2 ≠ c 3)
    (h34 : c 3 ≠ c 4) (h40 : c 4 ≠ c 0) : False := by
  have e1 : c 1 = other (c 0) := eq_other h01
  have e2 : c 2 = other (c 1) := eq_other h12
  have e3 : c 3 = other (c 2) := eq_other h23
  have e4 : c 4 = other (c 3) := eq_other h34
  have hc : c 4 = c 0 := by
    rw [e4, e3, e2, e1, other4]
  exact h40 hc

theorem fin1_eq (a b : Fin 1) : a = b := by
  match a, b with
  | 0, 0 => rfl

theorem c5_edge_not_one (c : Fin 5 → Fin 1) : ¬ (c 0 ≠ c 1) := by
  intro h
  exact h (fin1_eq (c 0) (c 1))

theorem c5_edge_two :
    (fun i : Fin 5 => if i = 0 then (0 : Fin 2) else 1) 0 ≠
    (fun i : Fin 5 => if i = 0 then (0 : Fin 2) else 1) 1 := by
  decide

/-- Necessity does not choose a preimage. Equal report values that meet in one
task carry one answer, or no total decoder exists. -/
theorem family_decoder_necessary
    {C S A T : Type}
    (dom : T → C → Prop)
    (ans : (t : T) → (c : C) → dom t c → A)
    (ρ : C → S)
    (d : T → S → A)
    (hd : ∀ t c (h : dom t c), d t (ρ c) = ans t c h)
    (t : T) (c₁ c₂ : C) (h₁ : dom t c₁) (h₂ : dom t c₂)
    (hsame : ρ c₁ = ρ c₂) :
    ans t c₁ h₁ = ans t c₂ h₂ := by
  have hleft := hd t c₁ h₁
  have hright := hd t c₂ h₂
  rw [hsame] at hleft
  exact hleft.symm.trans hright

/-- Sufficiency builds a total decoder. Unused report values use `default`.
Picking one preimage uses `Classical.choice`. -/
theorem family_decoder_sufficient
    {C S A T : Type} [Inhabited A]
    (dom : T → C → Prop)
    (ans : (t : T) → (c : C) → dom t c → A)
    (ρ : C → S)
    (hsep : ∀ t c₁ c₂ (h₁ : dom t c₁) (h₂ : dom t c₂),
      ρ c₁ = ρ c₂ → ans t c₁ h₁ = ans t c₂ h₂) :
    ∃ d : T → S → A, ∀ t c (h : dom t c), d t (ρ c) = ans t c h := by
  classical
  refine ⟨fun t s => ?val, ?ok⟩
  · by_cases hex : ∃ c, ∃ _h : dom t c, ρ c = s
    · exact ans t (Classical.choose hex) (Classical.choose_spec hex).choose
    · exact default
  · intro t c h
    have hex : ∃ c', ∃ _h' : dom t c', ρ c' = ρ c := ⟨c, h, rfl⟩
    simp only [hex, ↓reduceDIte]
    have spec := Classical.choose_spec hex
    have hc : ρ (Classical.choose hex) = ρ c := spec.choose_spec
    exact hsep t (Classical.choose hex) c spec.choose h hc

/-- Fused retention on two disjoint edges forces four report values.
Fibres `{0,1}` and `{2,3}`, edges `0—1` and `2—3`. -/
theorem two_edges_refine_four
    (c : Fin 4 → Fin 4)
    (e01 : c 0 ≠ c 1) (e23 : c 2 ≠ c 3)
    (d02 : c 0 ≠ c 2) (d03 : c 0 ≠ c 3)
    (d12 : c 1 ≠ c 2) (d13 : c 1 ≠ c 3) :
    c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 0 ≠ c 3 ∧ c 1 ≠ c 2 ∧ c 1 ≠ c 3 ∧ c 2 ≠ c 3 := by
  exact ⟨e01, d02, d03, d12, d13, e23⟩

def refine4 : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3

theorem refine4_ok :
    refine4 0 ≠ refine4 1 ∧ refine4 2 ≠ refine4 3 ∧
    refine4 0 ≠ refine4 2 ∧ refine4 0 ≠ refine4 3 ∧
    refine4 1 ≠ refine4 2 ∧ refine4 1 ≠ refine4 3 := by
  decide

/-- The 2-coloring of the same graph reuses a value across fibres, so it does not retain the fibre label. -/
def reuse2 : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1

theorem reuse2_colors_edges :
    reuse2 0 ≠ reuse2 1 ∧ reuse2 2 ≠ reuse2 3 := by
  decide

theorem reuse2_forgets_fibre : reuse2 0 = reuse2 2 := rfl

/-- Side channel `r` plus tag. Tags of size 2 suffice and size 1 does not. -/
def fibreOf : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1

def tag2 : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1

theorem tag2_separates :
    (fibreOf 0, tag2 0) ≠ (fibreOf 1, tag2 1) ∧
    (fibreOf 2, tag2 2) ≠ (fibreOf 3, tag2 3) := by
  decide

theorem tag1_fails (τ : Fin 4 → Fin 1) : τ 0 = τ 1 :=
  fin1_eq (τ 0) (τ 1)

#print axioms family_decoder_necessary
#print axioms family_decoder_sufficient
#print axioms c5_no_two
#print axioms c5_three_proper
#print axioms c5_decoder_ok
#print axioms c5_edge_not_one
#print axioms c5_edge_two
#print axioms refine4_ok
#print axioms tag2_separates
#print axioms tag1_fails
