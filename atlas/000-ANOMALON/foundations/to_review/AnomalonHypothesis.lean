import Init

/-!
The hypothesis-selection boundary for carried corrections (Anomalon).

Companion to `AnomalonTransfer.lean`. The review of 2026-12 left one law
in `carryViaLaw` hand-supplied and asked what evidence could let an engine
find it. These results delimit that evidence. Lean 4.35.0 core only;
AuthorityEffect: None. No `sorry`, no `axiom`, no `native_decide`.
-/

namespace AnomalonHypothesis

/-- Target schema: what must be reconstructed on each presentation. -/
def Target (op : Nat → Nat → Nat) : Prop := ∀ n, op 0 (op 0 n) = n

/-- Candidate law: left identity at the presented constant 0. -/
def LeftId (op : Nat → Nat → Nat) : Prop := ∀ n, op 0 n = n

/-- Disguised restatement: an involution at the distinguished constant. -/
def InvAt0 (op : Nat → Nat → Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ n, f (f n) = n) ∧ ∀ n, op 0 n = f n

/-- Right identity at the presented constant (an insufficient rival). -/
def RightId (op : Nat → Nat → Nat) : Prop := ∀ n, op n 0 = n

/-! ### 1. The exclusion of restatement is necessarily semantic -/

-- A syntactic ban on the target admits `InvAt0`, which is the target.
theorem target_iff_invAt0 (op : Nat → Nat → Nat) : Target op ↔ InvAt0 op := by
  constructor
  · intro h; exact ⟨fun n => op 0 n, h, fun _ => rfl⟩
  · rintro ⟨f, hff, hzero⟩ n
    rw [hzero (op 0 n), hzero n]
    exact hff n

/-! ### 2. Sufficiency and strictness of the law -/

-- The law carries the target: one construction for the whole family.
theorem leftId_carries {op : Nat → Nat → Nat} (h : LeftId op) (n : Nat) :
    op 0 (op 0 n) = n := by rw [h, h]

def flip : Nat → Nat
  | 0 => 1
  | 1 => 0
  | (k + 2) => k + 2

theorem flip_flip (n : Nat) : flip (flip n) = n := by
  cases n with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ m => rfl

def opI (a b : Nat) : Nat :=
  match a with
  | 0 => flip b
  | (_ + 1) => 0

-- The law is strictly stronger than the target.
theorem opI_target : Target opI := fun n => flip_flip n

theorem opI_not_leftId : ¬ LeftId opI := fun h => absurd (h 0) (by decide)

/-- The residual class that discriminates laws: target holds, law fails. -/
def Residual (op : Nat → Nat → Nat) : Prop := Target op ∧ ¬ LeftId op

theorem residual_inhabited : ∃ op, Residual op := ⟨opI, opI_target, opI_not_leftId⟩

/-! ### 3. Target refutations never select among sound laws -/

-- A sound sufficient law already excludes every refuted presentation,
-- so refuted presentations add no constraint on which sound law to prefer.
theorem refutation_absorbed {H : (Nat → Nat → Nat) → Prop}
    (sound : ∀ op, H op → Target op) {op : Nat → Nat → Nat}
    (hfail : ¬ Target op) : ¬ H op :=
  fun hH => hfail (sound op hH)

/-! ### 4. Rival laws and the relocation correction -/

def proj1 (a _b : Nat) : Nat := a

theorem proj1_rightId : RightId proj1 := fun _ => rfl

theorem proj1_not_target : ¬ Target proj1 := fun h => absurd (h 1) (by decide)

-- The commutative right-identity route collapses into left identity.
theorem leftId_of_comm_rightId {op : Nat → Nat → Nat}
    (comm : ∀ a b, op a b = op b a) (hr : RightId op) : LeftId op :=
  fun n => (comm 0 n).trans (hr n)

theorem mul_target_refuted : ¬ Target Nat.mul := fun h => absurd (h 1) (by decide)

theorem mul_not_leftId : ¬ LeftId Nat.mul := fun h => absurd (h 1) (by decide)

theorem mul_leftId_at_one : ∀ n : Nat, Nat.mul 1 n = n := fun n => Nat.one_mul n

theorem add_leftId : LeftId Nat.add := fun n => Nat.zero_add n

theorem max_leftId : LeftId Nat.max := fun n => Nat.zero_max n

#print axioms target_iff_invAt0
#print axioms leftId_carries
#print axioms opI_target
#print axioms opI_not_leftId
#print axioms residual_inhabited
#print axioms refutation_absorbed
#print axioms proj1_rightId
#print axioms proj1_not_target
#print axioms leftId_of_comm_rightId
#print axioms mul_target_refuted
#print axioms mul_not_leftId
#print axioms mul_leftId_at_one
#print axioms add_leftId
#print axioms max_leftId

end AnomalonHypothesis
