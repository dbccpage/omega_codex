import Aleph.«0.2.5.0.12.PassageReadings»

/-!
# Aleph.«0.2.5.0.1.ColumnInstallation»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/ColumnInstallation.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-!
# Install a context table using Genesis events

The initial instrument has a declared table. Its roster has a fixed size,
each distinct ordered pair is retained and protected, and extensions are
licensed. We submit each bounded column to the original simulator after
setting a one-unit budget. Its own guard can decline redundant columns.
The resulting partition can be read without choosing representatives.
-/
namespace OmegaCodex.Genesis.GenesisRealization

open PrimitivePassage Derivation OmegaCodex.Genesis.GenesisReadings

structure Prepared (n : Nat) (s : PState) : Prop where
  roster : s.occ.length = n
  live : s.halted = false
  license : s.licensed = true
  pairs : ∀ i j : Fin n, i ≠ j → (i.val, j.val) ∈ s.wit ∧ (i.val, j.val) ∈ s.prot

/-- The budget event is supplied every time, including for a declined column. -/
def columnEvents : List (List Nat) → List PEvent
  | [] => []
  | c :: cs => [.setBudget 1, .addCol c] ++ columnEvents cs

private theorem zero_columns (cols : List (List Nat)) (i j : Nat) :
    zeroP cols i j = true ↔ ∀ c ∈ cols, (i ∈ c ↔ j ∈ c) :=
  (zero_iff_reading cols i j).trans (reading_eq_iff cols i j)

private theorem needed_accepts {n : Nat} {s : PState} (terms : Prepared n s)
    {old : List (List Nat)} (obs : s.obs = some old) (c : List Nat)
    (bounds : ∀ p ∈ c, p < n) (i j : Fin n) (same : zeroP old i j = true)
    (split : ¬ (i.val ∈ c ↔ j.val ∈ c)) : colOk s c = true := by
  have different : i ≠ j := fun eq => split (eq ▸ Iff.rfl)
  obtain ⟨kept, guarded⟩ := terms.pairs i j different
  have newCol : c ∉ old := fun member => split ((zero_columns old i j).mp same c member)
  have separates : sepCol c i j = true := by
    by_cases hi : i.val ∈ c <;> by_cases hj : j.val ∈ c <;> simp_all [sepCol]
  have active : obstP s i j = true := by
    rw [obst_agrees_when_declared s old obs]
    simp [kept, guarded, same]
  have demand : s.prot.any (fun p => obstP s p.1 p.2 && sepCol c p.1 p.2) = true :=
    List.any_eq_true.mpr ⟨(i.val, j.val), guarded, by simp [active, separates]⟩
  have inRange : c.all (fun p => decide (p < s.occ.length)) = true :=
    List.all_eq_true.mpr fun p hp => decide_eq_true (terms.roster ▸ bounds p hp)
  simp [colOk, obs, newCol, inRange, demand]

private theorem install_one {n : Nat} {s : PState} (terms : Prepared n s)
    {old : List (List Nat)} (obs : s.obs = some old) (c : List Nat)
    (bounds : ∀ p ∈ c, p < n) :
    let t := replayP [.setBudget 1, .addCol c] s
    Prepared n t ∧ ∃ out, t.obs = some out ∧ ∀ i j : Fin n,
      zeroP out i j = true ↔ zeroP old i j = true ∧ (i.val ∈ c ↔ j.val ∈ c) := by
  let funded : PState := {s with budget := 1}
  have fund : step s (.setBudget 1) = funded := by simp [step, terms.live, funded]
  dsimp only
  have steps : replayP [.setBudget 1, .addCol c] s = step (step s (.setBudget 1)) (.addCol c) := rfl
  rw [steps, fund]
  cases accept : colOk s c with
  | true =>
    have run := TransitionAlphabet.step_addCol_acc funded old c terms.live obs accept
      terms.license (Nat.zero_lt_succ 0)
    rw [run]
    refine ⟨⟨terms.roster, terms.live, terms.license, terms.pairs⟩, old ++ [c], rfl, ?_⟩
    intro i j
    simp only [zero_columns, List.forall_mem_append, List.forall_mem_singleton]
  | false =>
    have guard : (colOk funded c && funded.licensed && decide (0 < funded.budget)) = false := by
      change (colOk s c && _ && _) = false
      rw [accept]
      rfl
    rw [TransitionAlphabet.step_addCol_inert funded c terms.live guard]
    refine ⟨⟨terms.roster, terms.live, terms.license, terms.pairs⟩, old, obs, ?_⟩
    intro i j
    refine ⟨fun same => ⟨same, ?_⟩, And.left⟩
    by_cases agree : i.val ∈ c ↔ j.val ∈ c
    · exact agree
    · exact (Bool.noConfusion (accept.symm.trans (needed_accepts terms obs c bounds i j same agree)))

/-- Exact for every bounded input table, including repetitions, empty columns
and empty rosters. The simulator chooses which submitted columns are stored. -/
theorem install_exact {n : Nat} {s : PState} (terms : Prepared n s)
    {old : List (List Nat)} (obs : s.obs = some old) (cs : List (List Nat))
    (bounds : ∀ c ∈ cs, ∀ p ∈ c, p < n) :
    let t := replayP (columnEvents cs) s
    Prepared n t ∧ ∃ out, t.obs = some out ∧ ∀ i j : Fin n,
      zeroP out i j = true ↔ zeroP old i j = true ∧ zeroP cs i j = true := by
  induction cs generalizing s old with
  | nil =>
    refine ⟨terms, old, obs, ?_⟩
    intro i j
    simp [zeroP, sepP]
  | cons c cs ih =>
    obtain ⟨ready, mid, readMid, cut⟩ := install_one terms obs c (bounds c (by simp))
    obtain ⟨finalReady, out, finalObs, finalCut⟩ :=
      ih ready readMid (fun d hd => bounds d (List.mem_cons_of_mem c hd))
    simp only [columnEvents, replay_append]
    refine ⟨finalReady, out, finalObs, ?_⟩
    intro i j
    rw [finalCut, cut]
    have cons : zeroP (c :: cs) i j = true ↔
        (i.val ∈ c ↔ j.val ∈ c) ∧ zeroP cs i j = true := by
      simp only [zero_columns, List.forall_mem_cons]
    rw [cons, and_assoc]

/-- Running the compiler on an empty declared instrument reproduces the
frozen regime's contextual collapse exactly on every admitted pair. -/
theorem realize_regime (r : Regime) {s : PState} (terms : Prepared r.data s)
    (empty : s.obs = some []) :
    let t := replayP (columnEvents (contextColumns r)) s
    ∃ out, t.obs = some out ∧ ∀ i j : Fin r.data,
      (zeroP out i j = true ↔ collapsed r i.val j.val) := by
  have bounds : ∀ c ∈ contextColumns r, ∀ p ∈ c, p < r.data := by
    intro c hc p hp
    obtain ⟨ctx, _, rfl⟩ := List.mem_map.mp hc
    exact List.mem_range.mp (List.mem_filter.mp hp).1
  obtain ⟨_, out, h, kernel⟩ := install_exact terms empty (contextColumns r) bounds
  refine ⟨out, h, ?_⟩
  intro i j
  refine (kernel i j).trans ?_
  exact ⟨fun facts => (collapsed_iff_zero r i j).mpr facts.2,
    fun same => ⟨rfl, (collapsed_iff_zero r i j).mp same⟩⟩

end OmegaCodex.Genesis.GenesisRealization
