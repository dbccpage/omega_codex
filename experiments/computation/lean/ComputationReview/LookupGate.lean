import Std
import FromU0ToComputation.CombinatorAndReversibleBasis

namespace ComputationReview.LookupGate

/-- A fixed decoder receives a fixed-width choice of gate and a separately supplied address. -/
def Describes (cells bits : Nat) : Prop :=
  ∃ encode : (Fin cells → Bool) → Fin (2 ^ bits),
  ∃ readBit : Fin (2 ^ bits) → Fin cells → Bool,
    ∀ table addr, readBit (encode table) addr = table addr

private theorem width_le_of_injection {n m : Nat} (f : Fin n → Fin m)
    (injective : Function.Injective f) : n ≤ m := by
  have noRepeats : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange n).imp fun h eq => h (injective eq))
  have bound := FromU0ToComputation.CombinatorAndReversibleBasis.nodup_length_le_of_subset
    _ (List.finRange m) noRepeats (fun x _ => List.mem_finRange x)
  simpa using bound

/-- One fixed-width bit for each address is necessary and sufficient for the unrestricted table family. -/
theorem describes_iff (cells bits : Nat) : Describes cells bits ↔ cells ≤ bits := by
  constructor
  · rintro ⟨encode, readBit, correct⟩
    let row (x : Fin (2 ^ cells)) (addr : Fin cells) := x.val.testBit addr.val
    have inj : Function.Injective (fun x => encode (row x)) := by
      intro x y same
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < cells
      · let a : Fin cells := ⟨i, hi⟩
        exact (correct (row x) a).symm.trans
          ((congrArg (fun code => readBit code a) same).trans (correct (row y) a))
      · have bound : 2 ^ cells ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt bound),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt bound)]
    have size := width_le_of_injection _ inj
    apply Nat.le_of_not_lt
    intro short
    have gap := Nat.pow_le_pow_right (n := 2) (by decide) short
    rw [Nat.pow_succ] at gap
    have positive := Nat.two_pow_pos bits
    omega
  · intro width
    let pack (t : Fin cells → Bool) := BitVec.ofBoolListLE (List.ofFn t)
    refine ⟨fun t => ⟨(pack t).toNat, ?_⟩, fun code a => code.val.testBit a.val, ?_⟩
    · have bound : (pack t).toNat < 2 ^ cells := by simpa using (pack t).isLt
      exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) width)
    · intro t a
      change (pack t).getLsbD a.val = t a
      rw [BitVec.getLsbD_ofBoolListLE]
      simp [List.getD_eq_getElem?_getD, a.isLt]

/-- Evaluate unrestricted tables only where the supplied operand pair can occur. -/
def DescribesOn {Input Address : Type} (operands : Input → Address) (bits : Nat) : Prop :=
  ∃ encode : (Address → Bool) → Fin (2 ^ bits),
  ∃ readBit : Fin (2 ^ bits) → Address → Bool,
    ∀ table x, readBit (encode table) (operands x) = table (operands x)

/-- The slot enumeration and its partial inverse are shared by the encoder and reader.
Every listed address occurs, and every reached address is listed. -/
theorem reachable_width_iff {Input Address : Type} {cells : Nat}
    (operands : Input → Address) (address : Fin cells → Address) (slot : Address → Option (Fin cells))
    (inverse : ∀ j, slot (address j) = some j)
    (attained : ∀ j, ∃ x, operands x = address j)
    (covered : ∀ x, ∃ j, operands x = address j) (bits : Nat) :
    DescribesOn operands bits ↔ cells ≤ bits := by
  rw [← describes_iff]
  constructor
  · rintro ⟨encode, readBit, correct⟩
    let extend (row : Fin cells → Bool) (a : Address) := (slot a).elim false row
    refine ⟨fun row => encode (extend row), fun code j => readBit code (address j), ?_⟩
    intro row j
    obtain ⟨x, hx⟩ := attained j
    simpa [hx, extend, inverse] using correct (extend row) x
  · rintro ⟨encode, readBit, correct⟩
    refine ⟨fun table => encode (table ∘ address), fun code a => (slot a).elim false (readBit code), ?_⟩
    intro table x
    obtain ⟨j, hj⟩ := covered x
    simpa [hj, inverse] using correct (table ∘ address) j

/-- Samples determine every Boolean gate on the address pairs reached by the supplied operands
exactly when they include each reachable pair. -/
theorem samples_suffice_iff {Input Address : Type} [DecidableEq Address]
    (operands : Input → Address) (sampled : Address → Bool) :
    (∀ t u : Address → Bool, (∀ a, sampled a → t a = u a) →
      ∀ x, t (operands x) = u (operands x)) ↔ ∀ x, sampled (operands x) := by
  constructor
  · intro allTables x
    apply Decidable.byContradiction
    intro missed
    let spike (a : Address) := decide (a = operands x)
    have same (a : Address) (seen : sampled a) : spike a = false := by
      have ne : a ≠ operands x := fun eq => missed (eq ▸ seen)
      simp [spike, ne]
    have split := allTables spike (fun _ => false) same x
    simp [spike] at split
  · intro cover t u same x
    exact same _ (cover x)

end ComputationReview.LookupGate
