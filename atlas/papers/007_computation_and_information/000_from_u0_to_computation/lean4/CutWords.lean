namespace ComputationReview.CutWords

-- The source appends one true marker, then fills vacant bit positions with false.
def bit (xs : List Bool) (i : Nat) : Bool :=
  if h : i < xs.length then xs[i] else decide (i = xs.length)

theorem distinguish_lengths {xs ys : List Bool} (lt : xs.length < ys.length) :
    bit xs ys.length = false ∧ bit ys ys.length = true := by
  simp [bit, Nat.not_lt_of_ge (Nat.le_of_lt lt), Nat.ne_of_gt lt]

theorem recover_from_bits {xs ys : List Bool} {capacity : Nat}
    (hx : xs.length < capacity) (hy : ys.length < capacity)
    (same : ∀ i < capacity, bit xs i = bit ys i) : xs = ys := by
  have len : xs.length = ys.length := by
    rcases Nat.lt_trichotomy xs.length ys.length with lt | eq | gt
    · have sep := distinguish_lengths lt
      have := same ys.length hy
      simp_all
    · exact eq
    · have sep := distinguish_lengths gt
      have := same xs.length hx
      simp_all
  apply List.ext_getElem len
  intro i ix iy
  have atBit := same i (Nat.lt_trans ix hx)
  simpa only [bit, dif_pos ix, dif_pos iy] using atBit

theorem hidden_marker (xs : List Bool) {i : Nat} (hi : i < xs.length + 1) :
    bit xs i = bit (xs ++ [true]) i := by
  rcases Nat.lt_or_ge i xs.length with lt | ge
  · have longer : i < (xs ++ [true]).length := by simp; omega
    simp only [bit, dif_pos lt, dif_pos longer, List.getElem_append_left lt]
  · have eq : i = xs.length := by omega
    subst i
    simp [bit]

-- k * width ≤ length is equivalent to the external cutoff k < length / width + 1.
def unitAt (xs : List Bool) (width k : Nat) : Option (Fin width → Bool) :=
  if k * width ≤ xs.length then some (fun j => bit xs (k * width + j.val)) else none

theorem source_cutoff {k width len : Nat} (positive : 0 < width) :
    k * width ≤ len ↔ k < len / width + 1 := by
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le positive]

private theorem observe_bit (xs : List Bool) (width k : Nat) (j : Fin width) :
    ((unitAt xs width k).map (fun f => f j)).getD false = bit xs (k * width + j.val) := by
  by_cases h : k * width ≤ xs.length
  · simp [unitAt, h]
  · have gt : xs.length < k * width + j.val := by omega
    simp [unitAt, h, bit, Nat.not_lt_of_ge (Nat.le_of_lt gt), Nat.ne_of_gt gt]

theorem recover_from_units {xs ys : List Bool} {width units : Nat} (positive : 0 < width)
    (hx : xs.length < units * width) (hy : ys.length < units * width)
    (same : ∀ k < units, unitAt xs width k = unitAt ys width k) : xs = ys := by
  apply recover_from_bits hx hy
  intro i hi
  let j : Fin width := ⟨i % width, Nat.mod_lt _ positive⟩
  have hk := (Nat.div_lt_iff_lt_mul positive).2 hi
  have pos : i / width * width + j.val = i := Nat.div_add_mod' i width
  rw [← pos]
  exact ((observe_bit xs width (i / width) j).symm.trans
    (congrArg (fun u : Option (Fin width → Bool) => (u.map (fun f => f j)).getD false)
        (same _ hk))).trans (observe_bit ys width (i / width) j)

theorem unit_collision (xs : List Bool) {width units : Nat}
    (boundary : xs.length + 1 = units * width) {k : Nat} (before : k < units) :
    unitAt xs width k = unitAt (xs ++ [true]) width k := by
  by_cases pos : width = 0
  · simp [pos] at boundary
  have next : (k + 1) * width ≤ units * width := Nat.mul_le_mul_right width before
  rw [Nat.succ_mul] at next
  have present : k * width ≤ xs.length := by omega
  have present' : k * width ≤ (xs ++ [true]).length := by simp; omega
  rw [unitAt, if_pos present, unitAt, if_pos present']
  congr 1
  funext j
  exact hidden_marker xs (by have := j.isLt; omega)

-- Minimum over fixed-length prefixes for all payload lengths at most m.
theorem exact_budget {width units m : Nat} (positive : 0 < width) :
    (∀ xs ys : List Bool, xs.length ≤ m → ys.length ≤ m →
      (∀ k < units, unitAt xs width k = unitAt ys width k) → xs = ys) ↔
      m = 0 ∨ m < units * width := by
  constructor
  · intro recover
    by_cases empty : m = 0
    · exact Or.inl empty
    right
    by_cases fit : m < units * width
    · exact fit
    exfalso
    by_cases noSlots : units = 0
    · subst units
      have bad := recover [] [false] (by simp) (by simp; omega) (by simp)
      contradiction
    · have cap : 0 < units * width := Nat.mul_pos (by omega) positive
      let xs := List.replicate (units * width - 1) false
      have len : xs.length + 1 = units * width := by simp [xs]; omega
      have longLen : (xs ++ [true]).length = units * width := by simpa using len
      have bad := recover xs (xs ++ [true]) (by omega) (by omega)
        (fun _ hk => unit_collision xs len hk)
      have lengths := congrArg List.length bad
      omega
  · rintro (rfl | fit) xs ys hx hy same
    · have x : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have y : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact x.trans y.symm
    · exact recover_from_units positive (Nat.lt_of_le_of_lt hx fit) (Nat.lt_of_le_of_lt hy fit) same

end ComputationReview.CutWords
