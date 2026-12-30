import AnomalonHypothesis

/-!
The boundary of a carried law: it is enough, it is not needed, and no finite
set of probes settles it. Rebuilt from the report "Carrying a Correction Across
a Change of Presentation", whose own Lean file was never deposited. The probe
results hold for every horizon `H`; the report fixed it at 16.
Lean core only. AuthorityEffect: None.
-/

namespace SeparatorBoundary

open AnomalonHypothesis

/-- Apply `op 0` to `n`, `k` times. -/
def iterOp0 (op : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => op 0 (iterOp0 op k n)

theorem iter_of_leftId {op : Nat → Nat → Nat} (h : LeftId op) (k n : Nat) :
    iterOp0 op k n = n := by
  induction k with
  | zero => rfl
  | succ k ih => exact (h _).trans ih

/-- Swap each even number with the odd number after it. -/
def swap (y : Nat) : Nat := if y % 2 = 0 then y + 1 else y - 1

theorem swap_swap (y : Nat) : swap (swap y) = y := by
  unfold swap; split <;> split <;> omega

theorem swap_ne (y : Nat) : swap y ≠ y := by
  unfold swap; split <;> omega

/-! ### The law is not needed -/

def opSwap (x y : Nat) : Nat := if x = 0 then swap y else x + y

theorem opSwap_target : Target opSwap := swap_swap

/-- The law fails at every point, and the target still holds. -/
theorem opSwap_law_fails_everywhere (n : Nat) : opSwap 0 n ≠ n := swap_ne n

theorem opSwap_not_leftId : ¬ LeftId opSwap := fun h => swap_ne 0 (h 0)

/-! ### Probes below a horizon do not settle the law -/

def opId (_ y : Nat) : Nat := y

/-- The identity below `H`, and a swap of neighbours from `H` on. -/
def opThresh (H _x y : Nat) : Nat := if y < H then y else H + swap (y - H)

theorem opId_leftId : LeftId opId := fun _ => rfl

theorem probes_agree_id_thresh (H y : Nat) (h : y < H) :
    opId 0 y = opThresh H 0 y := by simp [opId, opThresh, h]

theorem opThresh_not_leftId (H : Nat) : ¬ LeftId (opThresh H) := by
  intro h
  have := h H
  simp [opThresh, swap] at this

theorem opThresh_target (H : Nat) : Target (opThresh H) := by
  intro n
  unfold opThresh
  by_cases h : n < H
  · simp [h]
  · have e : H + swap (n - H) - H = swap (n - H) := by omega
    have g : ¬ H + swap (n - H) < H := by omega
    simp only [h, g, ite_false, e, swap_swap]
    omega

/-- No finite list of probes decides the law. -/
theorem no_finite_probe_set (ps : List Nat) :
    ∃ op, (∀ y ∈ ps, op 0 y = opId 0 y) ∧ Target op ∧ ¬ LeftId op := by
  have bound : ∀ l : List Nat, ∃ H, ∀ y ∈ l, y < H := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨H, hH⟩ := ih
      refine ⟨H + a + 1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := hH y hy; omega
  obtain ⟨H, hH⟩ := bound ps
  exact ⟨opThresh H, fun y hy => (probes_agree_id_thresh H y (hH y hy)).symm,
    opThresh_target H, opThresh_not_leftId H⟩

/-! ### A failed law is not evidence about the target -/

/-- Agrees with `opSwap` up to `2 * H`, then sends `2 * H + 1` to itself. -/
def opBroken (H x y : Nat) : Nat := if y = 2 * H + 1 then y else opSwap x y

theorem probes_agree_swap_broken (H y : Nat) (h : y < 2 * H + 1) :
    opSwap 0 y = opBroken H 0 y := by
  have : y ≠ 2 * H + 1 := by omega
  simp [opBroken, this]

theorem opBroken_not_leftId (H : Nat) : ¬ LeftId (opBroken H) := by
  intro h
  have := h 0
  simp [opBroken, opSwap, swap] at this

theorem opBroken_not_target (H : Nat) : ¬ Target (opBroken H) := by
  intro h
  have := h (2 * H)
  simp [opBroken, opSwap, swap] at this

/-- Two presentations break the law, agree on every probe below the horizon,
and differ on the target. -/
theorem failed_law_not_evidence (H : Nat) :
    ¬ LeftId opSwap ∧ ¬ LeftId (opBroken H) ∧
    (∀ y, y < 2 * H + 1 → opSwap 0 y = opBroken H 0 y) ∧
    Target opSwap ∧ ¬ Target (opBroken H) :=
  ⟨opSwap_not_leftId, opBroken_not_leftId H, probes_agree_swap_broken H,
    opSwap_target, opBroken_not_target H⟩

/-- Knowing only whether the law holds does not decide the target. -/
theorem law_status_not_enough :
    ¬ ∃ d : Prop → Prop, ∀ op, d (LeftId op) ↔ Target op := by
  rintro ⟨d, hd⟩
  have e : LeftId opSwap = LeftId Nat.mul :=
    propext ⟨fun h => absurd h opSwap_not_leftId, fun h => absurd h mul_not_leftId⟩
  exact mul_target_refuted ((hd _).mp (e ▸ (hd _).mpr opSwap_target))

/-! ### The law can be as hard as any universal statement -/

/-- Leave the pair `2k, 2k+1` alone when `P k` holds, and swap it otherwise. -/
def opCode (P : Nat → Bool) (_x y : Nat) : Nat := if P (y / 2) then y else swap y

theorem opCode_leftId_iff (P : Nat → Bool) :
    LeftId (opCode P) ↔ ∀ k, P k = true := by
  constructor
  · intro h k
    have hk := h (2 * k)
    have e : 2 * k / 2 = k := by omega
    unfold opCode at hk
    rw [e] at hk
    cases hp : P k with
    | true => rfl
    | false => simp [hp] at hk; exact absurd hk (swap_ne _)
  · intro h n
    simp [opCode, h]

/-- The target holds whatever `P` is, so the target never needs the law. -/
theorem opCode_target (P : Nat → Bool) : Target (opCode P) := by
  intro n
  have e : swap n / 2 = n / 2 := by unfold swap; split <;> omega
  unfold opCode
  cases hp : P (n / 2) <;> simp [hp, e, swap_swap]

#print axioms iter_of_leftId
#print axioms opSwap_target
#print axioms opSwap_law_fails_everywhere
#print axioms opThresh_not_leftId
#print axioms opThresh_target
#print axioms no_finite_probe_set
#print axioms failed_law_not_evidence
#print axioms law_status_not_enough
#print axioms opCode_leftId_iff
#print axioms opCode_target

end SeparatorBoundary
