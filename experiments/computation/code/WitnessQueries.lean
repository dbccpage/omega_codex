import AlgebraicQueries

namespace ComputationReview.WitnessQueries

open ComputationReview.AlgebraicQueries (Reader run same_transcript)

abbrev Verifier := Reader Nat Bool

/-- A list has one deterministic reader per possible certificate value. -/
def Correct (N : Nat) (family : List Verifier) : Prop :=
  ∀ oracle : Nat → Bool, (∃ r ∈ family, (run oracle r).2 = true) ↔
    ∃ i, i < N ∧ oracle i = true

def zeroLog (r : Verifier) := (run (fun _ => false) r).1

theorem zero_cover {N : Nat} {family : List Verifier} (ok : Correct N family) :
    List.range N ⊆ family.flatMap zeroLog := by
  intro i hi
  let single : Nat → Bool := fun j => decide (j = i)
  obtain ⟨r, hr, accepts⟩ := (ok single).mpr ⟨i, List.mem_range.mp hi, decide_eq_true (rfl : i = i)⟩
  apply List.mem_flatMap.mpr
  refine ⟨r, hr, ?_⟩
  apply Decidable.byContradiction
  intro missing
  have same := same_transcript r (fun _ => false) single (by
    intro j hj
    have ne : j ≠ i := fun eq => missing (eq ▸ hj)
    exact decide_eq_false ne)
  rw [same] at accepts
  obtain ⟨_, _, impossible⟩ := (ok (fun _ => false)).mp ⟨r, hr, accepts⟩
  exact Bool.noConfusion impossible

private theorem log_bound (family : List Verifier) (q : Nat)
    (bound : ∀ r ∈ family, (zeroLog r).length ≤ q) :
    (family.flatMap zeroLog).length ≤ family.length * q := by
  induction family with
  | nil => simp
  | cons r rs ih =>
    have first := bound r (by simp)
    have rest := ih (fun s hs => bound s (List.mem_cons_of_mem r hs))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem capacity {N q : Nat} {family : List Verifier} (ok : Correct N family)
    (bound : ∀ r ∈ family, (zeroLog r).length ≤ q) : N ≤ family.length * q := by
  have h := List.nodup_range.length_le_of_subset (zero_cover ok)
  exact Nat.le_trans (by simpa using h) (log_bound family q bound)

def scanBlock : List Nat → Verifier
  | [] => .stop false
  | i :: tail => .ask i (fun answer => if answer then .stop true else scanBlock tail)

theorem scan_accepts (oracle : Nat → Bool) (keys : List Nat) :
    (run oracle (scanBlock keys)).2 = keys.any oracle := by
  induction keys with
  | nil => rfl
  | cons i xs ih => cases h : oracle i <;> simp [run, scanBlock, h, ih]

theorem scan_budget (oracle : Nat → Bool) (keys : List Nat) :
    (run oracle (scanBlock keys)).1.length ≤ keys.length := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons i xs ih => cases h : oracle i <;> simp [run, scanBlock, h, ih]

def keys (N q group : Nat) : List Nat :=
  ((List.range q).map (fun j => group*q+j)).filter (fun i => decide (i < N))

def blocks (N H q : Nat) : List Verifier :=
  (List.range H).map (fun group => scanBlock (keys N q group))

theorem block_budget (N H q : Nat) (r : Verifier) (hr : r ∈ blocks N H q) (oracle : Nat → Bool) :
    (run oracle r).1.length ≤ q := by
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hr
  apply Nat.le_trans (scan_budget _ _)
  exact Nat.le_trans (List.length_filter_le ..) (by simp)

theorem blocks_correct {N H q : Nat} (fits : N ≤ H*q) : Correct N (blocks N H q) := by
  intro oracle
  constructor
  · rintro ⟨r, hr, yes⟩
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hr
    rw [scan_accepts] at yes
    obtain ⟨i, hi, bit⟩ := List.any_eq_true.mp yes
    exact ⟨i, of_decide_eq_true (List.mem_filter.mp hi).2, bit⟩
  · rintro ⟨i, hi, bit⟩
    have pos : 0 < q := by cases q with | zero => simp at fits; omega | succ => omega
    have group : i/q < H := (Nat.div_lt_iff_lt_mul pos).mpr (Nat.lt_of_lt_of_le hi fits)
    refine ⟨scanBlock (keys N q (i/q)), List.mem_map.mpr ⟨i/q, List.mem_range.mpr group, rfl⟩, ?_⟩
    rw [scan_accepts]
    apply List.any_eq_true.mpr
    refine ⟨i, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i%q, List.mem_range.mpr (Nat.mod_lt _ pos), ?_⟩,
      decide_eq_true hi⟩, bit⟩
    simpa [Nat.mul_comm] using Nat.div_add_mod i q

theorem certificate_query_tradeoff (N H q : Nat) :
    (∃ family : List Verifier, family.length = H ∧ Correct N family ∧
      ∀ r ∈ family, ∀ oracle : Nat → Bool, (run oracle r).1.length ≤ q) ↔ N ≤ H*q := by
  constructor
  · rintro ⟨family, rfl, ok, bound⟩
    exact capacity ok (fun r hr => bound r hr _)
  · intro fits
    exact ⟨blocks N H q, by simp [blocks], blocks_correct fits, block_budget N H q⟩

/-- The intermediate square mentioned in the comment on search_sizes fails even
with K=g=2, P=B=1 and s=sc=sk=0. The stated tenth-power conclusion holds here. -/
theorem search_sizes_square_example :
    let lhs := 4 * (0 + (2 * 2 + 2 * 2 + 2 + 0)) + 4 * 0 + 40
    let base := 2 * (1 + 1) + 0
    base^2 < lhs ∧ lhs ≤ base^10 := by decide

end ComputationReview.WitnessQueries
