/-!
Anomalon carry corpus. Lean 4.35.0 core only; AuthorityEffect: None.

Presentations of the law schema `forall n : Nat, op 0 n = n` and the carried
target `forall n : Nat, op 0 (op 0 n) = n` over four operations:

* `Nat.add`, `Nat.max`  - law provable, target carried by the same proof;
* `Nat.mul`            - law and target at 0 refuted; identity relocated to 1;
* `opI`                - target provable, law refuted (the near-match).

Exported through `fm/lean/AlephIR/ExportIR.lean` for corpus mining. The recorded
export predates the `AnomalonTrees` namespace, so its names have no prefix.
-/

namespace AnomalonTrees

-- Law presentations, proved where provable.
theorem addLaw : ∀ n : Nat, Nat.add 0 n = n := fun n => Nat.zero_add n

theorem maxLaw : ∀ n : Nat, Nat.max 0 n = n := fun n => Nat.zero_max n

-- The mul law is false; it enters a corpus of checked declarations only
-- as an object, never as a proved type.
def mulLaw : Prop := ∀ n : Nat, Nat.mul 0 n = n

theorem mulLawRefuted : ¬ mulLaw := fun h => absurd (h 1) (by decide)

theorem mulNotLeftId : ¬ (∀ n : Nat, Nat.mul 0 n = n) :=
  fun h => absurd (h 1) (by decide)

theorem mulLeftIdAtOne : ∀ n : Nat, Nat.mul 1 n = n := fun n => Nat.one_mul n

theorem mulTargetRefuted : ¬ (∀ n : Nat, Nat.mul 0 (Nat.mul 0 n) = n) :=
  fun h => absurd (h 1) (by decide)

-- The carried target on the two positive presentations.
theorem addCarried : ∀ n : Nat, Nat.add 0 (Nat.add 0 n) = n :=
  fun n => by rw [addLaw, addLaw]

theorem maxCarried : ∀ n : Nat, Nat.max 0 (Nat.max 0 n) = n :=
  fun n => by rw [maxLaw, maxLaw]

-- The reusable construction: one proof for the whole family, given the law.
theorem carryViaLaw (op : Nat → Nat → Nat) (h : ∀ n, op 0 n = n) :
    ∀ n, op 0 (op 0 n) = n := fun n => by rw [h, h]

-- The adversarial presentation: target holds, law fails.
-- (Named flipBit: Lean 4.35.0 core declares a root-level `flip`.)
def flipBit : Nat → Nat
  | 0 => 1
  | 1 => 0
  | (k + 2) => k + 2

def opI (a b : Nat) : Nat :=
  match a with
  | 0 => flipBit b
  | (_ + 1) => 0

theorem flipBitFlip (n : Nat) : flipBit (flipBit n) = n := by
  cases n with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ m => rfl

theorem opITarget (n : Nat) : opI 0 (opI 0 n) = n := flipBitFlip n

theorem opINotLaw : ¬ (∀ n, opI 0 n = n) := fun h => absurd (h 0) (by decide)

end AnomalonTrees
