import Recovery

/-! Ledger claims whose wording differs from the declaration cited in
PHASE3_EVIDENCE.tsv, each derived from it. Run with `lake env lean check_claims.lean`. -/
open Recovered ObstructionAndRepair

variable {I Y : Type}

/-- C01-064, C02-020 and the bound in C12-068. If every family missing one member has a
common answer and the whole family has none, there are at least as many answers as members. -/
theorem family_bound {n : Nat} (A : Fin n → Y → Prop) (ys : List Y) (all : ∀ y, y ∈ ys)
    (drop : ∀ k, ∃ y, ∀ i, i ≠ k → A i y) (none : ¬ ∃ y, ∀ i, A i y) : n ≤ ys.length := by
  have min : ObstructionAndRepair.Minimal A (fun _ => True) := by
    refine ⟨fun y h i => h i trivial, fun J _ pres k _ => Classical.byContradiction fun nk => ?_⟩
    obtain ⟨y, hy⟩ := drop k
    exact none ⟨y, pres y fun i hi => hy i fun e => nk (e ▸ hi)⟩
  simpa using minimal_card_bound A min ys all (List.finRange n) (List.nodup_finRange n)
    (fun _ _ => trivial) [] List.nodup_nil (fun _ h => nomatch h)

theorem distinct (l : List I) : ∃ m : List I, m.Nodup ∧ ∀ i, i ∈ m ↔ i ∈ l := by
  classical
  induction l with
  | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨m, nd, h⟩ := ih
    by_cases ha : a ∈ m
    · exact ⟨m, nd, fun i => by
        rw [h, List.mem_cons]
        exact ⟨Or.inr, fun k => k.elim (fun e => (h i).mp (e ▸ ha)) id⟩⟩
    · exact ⟨a :: m, List.nodup_cons.mpr ⟨ha, nd⟩, fun i => by simp [h]⟩

/-- C01-088. Some list of at most |Y| - |W| criteria has the same common answers. -/
theorem short_certificate (A : I → Y → Prop) (ys : List Y) (all : ∀ y, y ∈ ys)
    (ws : List Y) (nd : ws.Nodup) (common : ∀ y ∈ ws, ∀ i, A i y) :
    ∃ l : List I, l.length + ws.length ≤ ys.length ∧ Preserves A (fun i => i ∈ l) := by
  obtain ⟨l, _, min⟩ := exists_minimal A ys all
  obtain ⟨m, ndm, h⟩ := distinct l
  have e : (fun i => i ∈ m) = fun i => i ∈ l := funext fun i => propext (h i)
  exact ⟨m, minimal_card_bound A min ys all m ndm (fun i k => (h i).mp k) ws nd common,
    e ▸ min.1⟩

open Quadratization in
/-- C14-062. With k auxiliary bits, quadratic branches cover OR on at most 2^(k+1) bits. -/
theorem or_size {K : Type} [Lean.Grind.Field K] {n : Nat} (k : Nat) (q : Fin (2^k) → Cube n → K)
    (quad : ∀ i, Deg 2 (q i)) (zero : ∀ i, q i (origin n) ≠ 1)
    (hit : ∀ x, x ≠ origin n → ∃ i, q i x = 1) : n ≤ 2 ^ (k+1) :=
  (Width.bits_le n (k+1)).mp (by have := or_lower k q quad zero hit; omega)

#print axioms family_bound
#print axioms short_certificate
#print axioms or_size
