import «005_RetentionAndReconstruction»
import «009_RepresentationDiscovery»

/-! FL168, R009. Bits price the side record, excluding the interpreter and decoder. -/
namespace Recovered.Width
open RetentionAndReconstruction

def bits (n : Nat) := if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem bits_le (n k : Nat) : bits n ≤ k ↔ n ≤ 2 ^ k := by
  unfold bits
  split
  · have : 0 < 2 ^ k := Nat.pow_pos (by decide)
    omega
  · have := Nat.log2_lt (n := n - 1) (k := k) (by omega)
    omega

theorem exact_width {X R Y : Type} [Nonempty Y] (r : X → R) (d : X → Y)
    (n : Nat) (bound : FibreWidthLe r d n) (o : R) (l : List Y)
    (nd : l.Nodup) (hl : ∀ y ∈ l, ∃ x, r x = o ∧ d x = y) (len : l.length = n)
    (k : Nat) :
    (∃ (s : X → BitVec k) (f : R → BitVec k → Y), ∀ x, f (r x) (s x) = d x) ↔
      bits n ≤ k := by
  rw [bits_le]
  constructor
  · rintro ⟨s, f, h⟩
    exact (least_labels r d n bound o l nd hl len).2 (2 ^ k)
      ⟨fun x => (s x).toFin, fun a i => f a (.ofFin i), h⟩
  · intro le
    obtain ⟨s, f, h⟩ := (labels_iff_fibreWidth r d (2 ^ k)).mpr
      (fun a ys hy mem => Nat.le_trans (bound a ys hy mem) le)
    exact ⟨fun x => .ofFin (s x), fun a i => f a i.toFin, h⟩

variable {n : Nat}

/-- A word of single-coordinate flips. -/
def mask (n : Nat) (is : List (Fin n)) :=
  is.foldr (fun i m => BitVec.twoPow n i.val ^^^ m) (0 : BitVec n)

theorem mask_bit (is : List (Fin n)) (nd : is.Nodup) (j : Fin n) :
    (mask n is)[j.val] = decide (j ∈ is) := by
  induction is with
  | nil => simp [mask]
  | cons i is ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp nd
    change (BitVec.twoPow n i.val ^^^ mask n is)[j.val] = _
    rw [BitVec.getElem_xor, BitVec.getElem_twoPow, ih ht]
    by_cases eq : j = i
    · subst j
      simp [hi]
    · simp [eq, show j.val ≠ i.val from fun h => eq (Fin.ext h)]

def word (x : BitVec n) := (List.finRange n).filter fun i => x[i.val]

theorem generate (x : BitVec n) : mask n (word x) = x := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simpa [word] using mask_bit (word x) ((List.nodup_finRange n).filter _) ⟨j,hj⟩

def accepts (x : BitVec n) (w : List (Fin n)) := x ^^^ mask n w = BitVec.allOnes n

theorem point_test (x y : BitVec n) :
    accepts y (word (x ^^^ BitVec.allOnes n)) ↔ y = x := by
  unfold accepts
  rw [generate, ← BitVec.xor_assoc]
  have h := BitVec.xor_left_inj (BitVec.allOnes n) (x := y ^^^ x) (y := 0#n)
  simpa only [BitVec.zero_xor, BitVec.xor_eq_zero_iff] using h

theorem closed_classes (x y : BitVec n) :
    (∀ w, accepts x w ↔ accepts y w) ↔ x.toFin = y.toFin := by
  constructor
  · intro h
    have eq := (point_test x y).mp ((h _).mp ((point_test x x).mpr rfl))
    rw [eq]
  · intro eq
    have : x = y := congrArg BitVec.ofFin eq
    rw [this]
    simp

theorem all_classes (i : Fin (2^n)) : ∃ x : BitVec n, x.toFin = i := ⟨.ofFin i,rfl⟩

theorem initial_classes (h : 0 < n) :
    accepts (BitVec.allOnes n) [] ∧ ¬ accepts (0#n) [] := by
  change BitVec.allOnes n ^^^ 0#n = BitVec.allOnes n ∧ ¬ 0#n ^^^ 0#n = BitVec.allOnes n
  simp only [BitVec.xor_zero, true_and]
  intro eq
  have := congrArg (fun b : BitVec n => b[0]) eq
  simp at this

/-- With the generator fixed, the only varying header is the dimension.
The point argument itself still costs n bits. -/
theorem generator_header (n : Nat) :
    ∃ header : List Bool, header.length = n.log2 + 1 ∧ Representation.value header = n ∧
      ∀ x y : BitVec (Representation.value header),
        accepts y (word (x ^^^ BitVec.allOnes _)) ↔ y = x :=
  ⟨Representation.digits (n.log2+1) n, Representation.digits_length _ _,
    Representation.value_digits _ _ (Nat.lt_log2_self), point_test⟩

end Recovered.Width
