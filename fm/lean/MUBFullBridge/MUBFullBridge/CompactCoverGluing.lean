import MUBFullBridge.CompactCoverCore

/-! Finite closed-cover gluing, independent of the field of phase parameters. -/
namespace MUBFullBridge.CompactCover

/-- For a fixed query point, `after i` means the point lies on or after endpoint
`i`, and `before i` means it lies on or before that endpoint. In a total order
the two alternatives exhaust all points, including the seam itself. -/
private theorem linked_covers (after before : Nat → Prop) (split : ∀ i, before i ∨ after i)
    (rs : List Row) (a b : Nat) (h : linked a b rs = true) (ha : after a) (hb : before b) :
    ∃ r ∈ rs, r.valid = true ∧ after r.lo ∧ before r.hi := by
  induction rs generalizing a with
  | nil => simp [linked] at h
  | cons r tail ih =>
    cases tail with
    | nil =>
      rw [linked] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨r, List.mem_cons_self, h.1.1, h.1.2 ▸ ha, h.2 ▸ hb⟩
    | cons s ss =>
      rw [linked] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      cases split r.hi with
      | inl hhi => exact ⟨r, List.mem_cons_self, h.1.1, h.1.2 ▸ ha, hhi⟩
      | inr hhi =>
        obtain ⟨w, hw, hw'⟩ := ih r.hi h.2 hhi
        exact ⟨w, List.mem_cons_of_mem _ hw, hw'⟩

/-- A checked tree supplies an actual deposited row on both sides of a query
point, for every comparison that puts that point on at least one side of each seam. -/
theorem Cover.locate {a b n p : Nat} (tree : Cover a b n p) (after before : Nat → Prop)
    (split : ∀ i, before i ∨ after i) (ha : after a) (hb : before b) :
    ∃ r ∈ tree.rows, r.valid = true ∧ after r.lo ∧ before r.hi := by
  induction tree with
  | block rows ok =>
    exact linked_covers after before split rows _ _ ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1) ha hb
  | @join a m b _ _ _ _ left right ihLeft ihRight =>
    cases split m with
    | inl h =>
      obtain ⟨r, hr, hrest⟩ := ihLeft ha h
      exact ⟨r, List.mem_append_left _ hr, hrest⟩
    | inr h =>
      obtain ⟨r, hr, hrest⟩ := ihRight h hb
      exact ⟨r, List.mem_append_right _ hr, hrest⟩

private theorem valid_of_linked {r : Row} (rs : List Row) (a b : Nat)
    (h : linked a b rs = true) (hm : r ∈ rs) : r.valid = true := by
  induction rs generalizing a with
  | nil => simp at hm
  | cons x xs ih =>
    cases xs with
    | nil =>
      have heq : r = x := by simpa using hm
      rw [heq]
      rw [linked] at h
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    | cons y ys =>
      rw [linked] at h
      obtain ⟨hx, htail⟩ := Bool.and_eq_true_iff.mp h
      cases List.mem_cons.mp hm with
      | inl heq => exact heq ▸ (Bool.and_eq_true_iff.mp hx).1
      | inr hrest => exact ih x.hi htail hrest

/-- Arithmetic validity holds for every row in a deposited tree. -/
theorem Cover.valid_of_mem {a b n p : Nat} (tree : Cover a b n p)
    {r : Row} (hm : r ∈ tree.rows) : r.valid = true := by
  induction tree with
  | block rows ok =>
    exact valid_of_linked rows _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 hm
  | join left right ihLeft ihRight =>
    exact (List.mem_append.mp hm).elim ihLeft ihRight

/-- The dependent count coincides with the length of the underlying row list. -/
theorem Cover.row_count {a b n p : Nat} (tree : Cover a b n p) : tree.rows.length = n := by
  induction tree with
  | block rows ok =>
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  | join left right hleft hright =>
    simp only [Cover.rows, List.length_append, hleft, hright]

/-- Each block checks its maximum against its own row list, and each branch takes
the maximum of its two children. -/
def Cover.summary {a b n p : Nat} (_tree : Cover a b n p) : Nat × Nat := (n, p)

/-- Extract the positive denominator, cubic upper bound and threshold
independently of the ordered field where the trace is compared. -/
theorem Row.trace_terms {r : Row} (h : r.valid = true) :
    r.dT * r.z < scale^2 ∧
    r.z^3 * (r.remE * scale + r.normL * r.dQ) * scale^2 ≤
      8*r.cube*(scale^2-r.dT*r.z)^3 ∧ 8*r.cube < scale :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem Row.cubic_lt_eighth_scaled {r : Row} (h : r.valid = true) : 8 * r.cube < scale :=
  (Row.trace_terms h).2.2

/-- Every accepted row's auxiliary bound at coordinate norm two is at least
`1/8`. This obstructs substituting it for the tighter normalized bound. -/
theorem Row.coarse_at_least_eighth_scaled {r : Row} (h : r.valid = true) :
    scale^2 ≤ 8*r.z2 := by
  have h' := (Bool.and_eq_true_iff.mp h).2
  simp only [decide_eq_true_eq] at h'
  repeat' rcases h' with ⟨_, h'⟩
  exact h'

end MUBFullBridge.CompactCover
