set_option autoImplicit false

namespace ComputationReview.SharedEdges

structure Edges (α : Type) where
  ab : α
  ac : α
  bc : α

structure Rows (α : Type) where
  a : α × α
  b : α × α
  c : α × α

def report {α : Type} (e : Edges α) : Rows α :=
  ⟨(e.ab, e.ac), (e.ab, e.bc), (e.ac, e.bc)⟩

def recover {α : Type} (r : Rows α) : Edges α :=
  ⟨r.a.1, r.a.2, r.b.2⟩

def agrees {α : Type} (r : Rows α) : Prop :=
  r.a.1 = r.b.1 ∧ r.a.2 = r.c.1 ∧ r.b.2 = r.c.2

theorem recover_report {α : Type} (e : Edges α) : recover (report e) = e := rfl

theorem report_recover_iff {α : Type} (r : Rows α) : report (recover r) = r ↔ agrees r := by
  constructor
  · intro eqn
    have consistent : agrees (report (recover r)) := ⟨rfl, rfl, rfl⟩
    exact eqn ▸ consistent
  · obtain ⟨⟨ab, ac⟩, ⟨ba, bc⟩, ⟨ca, cb⟩⟩ := r
    intro h
    obtain ⟨h₁, h₂, h₃⟩ := h
    cases h₁
    cases h₂
    cases h₃
    rfl

theorem unique_edges {α : Type} {r : Rows α} {e f : Edges α}
    (he : report e = r) (hf : report f = r) : e = f :=
  congrArg recover (he.trans hf.symm)

-- Once the literal slots are fixed, only the slot width mentions the ambient variable count.
def compact (k n : Nat) (clauses : List (List Nat)) : List Bool :=
  let w := Nat.log2 (2 * n) + 1
  List.replicate k true ++ [false] ++ List.replicate w true ++ [false] ++
    clauses.flatMap fun slots => (List.range k).flatMap fun j =>
      (List.range w).map (slots.getD j 0).testBit

def fullCount (n : Nat) : Nat :=
  ((List.range (2 ^ n)).filter fun v =>
    (v.testBit 0 || v.testBit 1) && (v.testBit 2 || v.testBit 3)).length

theorem compact_domain_collision :
    compact 2 4 [[2, 4], [6, 8]] = compact 2 5 [[2, 4], [6, 8]] ∧
    fullCount 4 = 9 ∧ fullCount 5 = 18 := by decide

def exampleWord (n : Nat) : List Bool := compact 2 n [[2, 4], [6, 8]]

theorem four_domains :
    ([4, 5, 6, 7].map exampleWord = List.replicate 4 (exampleWord 4)) ∧
    ([4, 5, 6, 7].map fullCount = [9, 18, 36, 72]) ∧
    (exampleWord 4).length = 24 ∧ exampleWord 8 ≠ exampleWord 4 := by decide

private theorem no_three_answers (a b c : Bool) (readTag : Bool → Nat) :
    ¬ (readTag a = 9 ∧ readTag b = 18 ∧ readTag c = 36) := by
  intro ⟨ha, hb, hc⟩
  cases a <;> cases b <;> cases c <;> first
    | exact (by decide : (9 : Nat) ≠ 18) (ha.symm.trans hb)
    | exact (by decide : (9 : Nat) ≠ 36) (ha.symm.trans hc)
    | exact (by decide : (18 : Nat) ≠ 36) (hb.symm.trans hc)

theorem one_bit_insufficient (tag : Nat → Bool) (decode : List Bool → Bool → Nat) :
    ¬ (∀ n ∈ [4, 5, 6, 7], decode (exampleWord n) (tag n) = fullCount n) := by
  intro h
  exact no_three_answers (tag 4) (tag 5) (tag 6) (decode (exampleWord 4))
    ⟨h 4 (by decide), h 5 (by decide), h 6 (by decide)⟩

def extraVariables (lo hi : Bool) : Nat := lo.toNat + 2 * hi.toNat

theorem two_bits_recover (lo hi : Bool) :
    fullCount (4 + extraVariables lo hi) = 9 * 2 ^ extraVariables lo hi := by
  cases lo <;> cases hi <;> decide

end ComputationReview.SharedEdges
