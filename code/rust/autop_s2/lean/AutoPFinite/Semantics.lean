import AutoPFinite.Core

namespace AutoPFinite

theorem add_value (a b v : Cell .nat)
    (h : runOp Op.add (.cons a (.cons b .nil)) = .ok v) :
    v.val = a.val + b.val ∧ a.val + b.val < 2^64 := checked_nat_success h

theorem multiply_value (a b v : Cell .nat)
    (h : runOp Op.mul (.cons a (.cons b .nil)) = .ok v) :
    v.val = a.val * b.val ∧ a.val * b.val < 2^64 := checked_nat_success h

theorem subtract_value (a b v : Cell .nat)
    (h : runOp Op.sub (.cons a (.cons b .nil)) = .ok v) :
    b.val ≤ a.val ∧ v.val = a.val - b.val := by
  change (if b.val ≤ a.val then checkedNat (a.val - b.val) else .error .stopped) = .ok v at h
  split at h
  next hb => exact ⟨hb, (checked_nat_success h).1⟩
  next => cases h

theorem query_execution (predicate : α → Result Bool) (project : α → Result (Cells fs))
    (p : α → Bool) (g : α → Cells fs) (rows : List α)
    (hp : ∀ x ∈ rows, predicate x = .ok (p x))
    (hg : ∀ x ∈ rows, p x = true → project x = .ok (g x)) :
    queryM predicate project rows =
      .ok (rowsCanonical (rows.flatMap fun x => if p x then [g x] else [])) := by
  unfold queryM
  have hc := collect_spec
    (fun row => do if ← predicate row then pure [← project row] else pure [])
    (fun x => if p x then [g x] else []) rows (by
      intro x hx
      by_cases h : p x = true
      · simp [hp x hx, h, hg x hx h] <;> rfl
      · have hf : p x = false := Bool.eq_false_iff.mpr h
        simp [hp x hx, hf] <;> rfl)
  rw [hc]
  rfl

theorem query_result_membership (p : α → Bool) (g : α → Cells fs) (rows : List α) (v : Cells fs) :
    v ∈ rowsCanonical (rows.flatMap fun x => if p x then [g x] else []) ↔
      ∃ x ∈ rows, p x = true ∧ g x = v := by
  rw [rows_canonical_membership]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hm⟩
    by_cases hp : p x = true
    · simp [hp] at hm
      exact ⟨x, hx, hp, hm.symm⟩
    · have hf : p x = false := Bool.eq_false_iff.mpr hp
      simp [hf] at hm
  · rintro ⟨x, hx, hp, rfl⟩
    exact ⟨x, hx, by simp [hp]⟩

theorem join_execution (predicate : α → β → Result Bool) (project : α → β → Result (Cells fs))
    (p : α → β → Bool) (g : α → β → Cells fs) (left : List α) (right : List β)
    (hp : ∀ a ∈ left, ∀ b ∈ right, predicate a b = .ok (p a b))
    (hg : ∀ a ∈ left, ∀ b ∈ right, p a b = true → project a b = .ok (g a b)) :
    joinM predicate project left right = .ok (rowsCanonical (left.flatMap fun a =>
      right.flatMap fun b => if p a b then [g a b] else [])) := by
  unfold joinM
  have hc := collect_spec
    (fun a => collect (fun b => do if ← predicate a b then pure [← project a b] else pure []) right)
    (fun a => right.flatMap fun b => if p a b then [g a b] else []) left (by
      intro a ha
      apply collect_spec
      intro b hb
      by_cases h : p a b = true
      · simp [hp a ha b hb, h, hg a ha b hb h] <;> rfl
      · have hf : p a b = false := Bool.eq_false_iff.mpr h
        simp [hp a ha b hb, hf] <;> rfl)
  rw [hc]
  rfl

theorem join_result_membership (p : α → β → Bool) (g : α → β → Cells fs)
    (left : List α) (right : List β) (v : Cells fs) :
    v ∈ rowsCanonical (left.flatMap fun a => right.flatMap fun b => if p a b then [g a b] else []) ↔
      ∃ a ∈ left, ∃ b ∈ right, p a b = true ∧ g a b = v := by
  rw [rows_canonical_membership]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, b, hb, hm⟩
    by_cases hp : p a b = true
    · simp [hp] at hm
      exact ⟨a, ha, b, hb, hp, hm.symm⟩
    · have hf : p a b = false := Bool.eq_false_iff.mpr hp
      simp [hf] at hm
  · rintro ⟨a, ha, b, hb, hp, rfl⟩
    exact ⟨a, ha, b, hb, by simp [hp]⟩

theorem sequential_sum_value (key : α → Result (Cell .nat)) (g : α → Cell .nat)
    (rows : List α) (acc v : Cell .nat)
    (hg : ∀ x ∈ rows, key x = .ok (g x)) (h : sumM key rows acc = .ok v) :
    v.val = acc.val + (rows.map fun x => (g x).val).sum := by
  induction rows generalizing acc with
  | nil => cases h; simp
  | cons x xs ih =>
    simp only [sumM, hg x (by simp)] at h
    change (checkedNat (acc.val + (g x).val) >>= fun next => sumM key xs next) = .ok v at h
    cases hn : checkedNat (acc.val + (g x).val) with
    | error why => rw [hn] at h; cases h
    | ok next =>
      rw [hn] at h
      have tail := ih next (fun a ha => hg a (by simp [ha])) h
      have hv := (checked_nat_success hn).1
      simp only [List.map_cons, List.sum_cons]
      omega

theorem sequential_keys_value (key : α → Result (List Nat)) (g : α → List Nat)
    (rows : List α) (acc result : List (List Nat × α))
    (hg : ∀ x ∈ rows, key x = .ok (g x)) (h : keysM key rows acc = .ok result) :
    result = acc ++ rows.map (fun x => (g x, x)) := by
  induction rows generalizing acc with
  | nil => cases h; simp
  | cons x xs ih =>
    simp only [keysM, hg x (by simp)] at h
    change (if acc.any (fun old => decide (old.1 = g x)) then .error .refused
      else keysM key xs (acc ++ [(g x, x)])) = .ok result at h
    split at h
    next => cases h
    next =>
      have tail := ih (acc ++ [(g x, x)]) (fun a ha => hg a (by simp [ha])) h
      simpa [List.map_cons, List.append_assoc] using tail

theorem distinct_minimum_keys (xs : List (List Nat × α)) (v : α)
    (h : chooseMin xs = .ok (some v)) : xs.Pairwise (fun a b => a.1 ≠ b.1) :=
  of_decide_eq_true (minimum_success xs v h).1

end AutoPFinite
