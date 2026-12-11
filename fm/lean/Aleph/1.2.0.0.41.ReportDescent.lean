/-!
# Aleph.«1.2.0.0.41.ReportDescent»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/ReportDescent.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.41.ReportDescent` is a filing address.
-/

/-!
# Report descent and the memory it costs (Milestone 10.3)

Layer: formal distinction with an operational specification of a check; no
physical reading.

Records are `Fin n`. A report is a map `q : Fin n → K` into any type with
decidable equality, and a readout is `a : Fin n → Int`. The readout descends
through the report when it is a function of the report.

* `descends_iff_fibre_constant`: descent holds exactly when no two records with
  the same report differ in the readout. This is the check an engine runs before
  "same report, so same readout" (for example "we are back where we were").
* `two_records_one_report`: the smallest failure, two records, one report,
  readouts 0 and 1.
* `answers_iff_joint_descent`: an actor that keeps a memory `m : Fin n → Fin k`
  beside the report answers the readout exactly when the readout descends
  through the joint report `(q, m)`.
* `memory_separates`, `fibre_memory_bound`: inside one report fibre, records
  with different readouts need different memory states; `j` readouts in one
  fibre need at least `j` states (`fin_injective_le`, pigeonhole on `Fin`).
* `bounded_memory_suffices`: when every readout lies in `[-B, B]`, `2B + 1`
  memory states per report suffice, so `N (2B + 1)` joint states for `N`
  reports.
* `unbounded_repeat`: no memory of `k` states answers `k + 1` repeats of one
  loop with nonzero drift at one report.

Terms used: `S0_lean_core_host`. Source: an external GPT-6 Astra Pro write-up
("finite reunion", 2026-11-18), re-derived here; its Lean was statements only.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OmegaCodex.Reasoning.ReportDescent

/-- Pigeonhole on `Nat`: an injection of `[0, j)` into `[0, k)` has `j ≤ k`. -/
theorem pigeon : ∀ (j k : Nat) (f : Nat → Nat),
    (∀ i, i < j → f i < k) →
    (∀ a b, a < j → b < j → f a = f b → a = b) → j ≤ k := by
  intro j
  induction j with
  | zero => intro k _ _ _; exact Nat.zero_le _
  | succ j ih =>
    intro k f hr hi
    have hk : f j < k := hr j (by omega)
    have h := ih (k - 1) (fun i => if f i < f j then f i else f i - 1) ?_ ?_
    · omega
    · intro i hij
      have h1 := hr i (by omega)
      have h2 : f i ≠ f j := fun h => by
        have := hi i j (by omega) (by omega) h
        omega
      split <;> omega
    · intro a b ha hb hab
      have h2a : f a ≠ f j := fun h => by
        have := hi a j (by omega) (by omega) h
        omega
      have h2b : f b ≠ f j := fun h => by
        have := hi b j (by omega) (by omega) h
        omega
      apply hi a b (by omega) (by omega)
      split at hab <;> split at hab <;> omega

/-- Pigeonhole on `Fin`: an injective map `Fin j → Fin k` has `j ≤ k`. -/
theorem fin_injective_le (j k : Nat) (f : Fin j → Fin k)
    (hf : ∀ a b, f a = f b → a = b) : j ≤ k := by
  apply pigeon j k (fun i => if h : i < j then (f ⟨i, h⟩).val else 0)
  · intro i hi
    simp only [dif_pos hi]
    exact (f ⟨i, hi⟩).isLt
  · intro a b ha hb hab
    simp only [dif_pos ha, dif_pos hb] at hab
    have := hf ⟨a, ha⟩ ⟨b, hb⟩ (Fin.ext hab)
    exact congrArg Fin.val this

variable {n : Nat} {K : Type} [DecidableEq K]

/-- The readout is a function of the report. -/
def Descends (q : Fin n → K) (a : Fin n → Int) : Prop :=
  ∃ abar : K → Int, ∀ x, a x = abar (q x)

/-- No two records with the same report differ in the readout. -/
def FibreConstant (q : Fin n → K) (a : Fin n → Int) : Prop :=
  ∀ x y, q x = q y → a x = a y

/-- The readout of the first record below `k` with report `ρ`, else `0`. -/
def findVal (q : Fin n → K) (a : Fin n → Int) (ρ : K) : Nat → Int
  | 0 => 0
  | k + 1 =>
    if h : k < n then (if q ⟨k, h⟩ = ρ then a ⟨k, h⟩ else findVal q a ρ k)
    else findVal q a ρ k

theorem findVal_spec (q : Fin n → K) (a : Fin n → Int)
    (hc : FibreConstant q a) (x : Fin n) :
    ∀ k, x.val < k → findVal q a (q x) k = a x := by
  intro k
  induction k with
  | zero => intro hx; omega
  | succ k ih =>
    intro hx
    unfold findVal
    by_cases h : k < n
    · rw [dif_pos h]
      by_cases he : q ⟨k, h⟩ = q x
      · rw [if_pos he]; exact hc _ _ he
      · rw [if_neg he]
        apply ih
        by_cases hxk : x.val = k
        · exfalso; apply he
          exact congrArg q (Fin.ext hxk.symm)
        · omega
    · rw [dif_neg h]
      apply ih
      have := x.isLt
      omega

theorem descends_of_fibre_constant (q : Fin n → K) (a : Fin n → Int)
    (hc : FibreConstant q a) : Descends q a :=
  ⟨fun ρ => findVal q a ρ n, fun x => (findVal_spec q a hc x n x.isLt).symm⟩

theorem fibre_constant_of_descends (q : Fin n → K) (a : Fin n → Int)
    (hd : Descends q a) : FibreConstant q a := by
  intro x y hxy
  obtain ⟨abar, h⟩ := hd
  rw [h x, h y, hxy]

/-- Report descent: a readout is a function of the report exactly when it is
constant on every report fibre. -/
theorem descends_iff_fibre_constant (q : Fin n → K) (a : Fin n → Int) :
    Descends q a ↔ FibreConstant q a :=
  ⟨fibre_constant_of_descends q a, descends_of_fibre_constant q a⟩

instance (q : Fin n → K) (a : Fin n → Int) : Decidable (FibreConstant q a) := by
  unfold FibreConstant; exact inferInstance

/-- The smallest failure: two records, one report, readouts `0` and `1`. -/
theorem two_records_one_report :
    ¬ Descends (fun _ : Fin 2 => (0 : Fin 1)) (fun x => (x.val : Int)) := by
  rw [descends_iff_fibre_constant]
  decide

/-- The reunion as a report: occurrences P1, P2, P3 with P1 and P3 reported
alike (`0`) and P2 apart (`1`); the separations descend, the comparison of the
people (`0, 0, 1`) does not. -/
def reunionReport : Fin 3 → Fin 2 := fun x => if x.val = 1 then 1 else 0
def separationReadout : Fin 3 → Int := fun x => if x.val = 1 then 1 else 0
def peopleReadout : Fin 3 → Int := fun x => if x.val = 2 then 1 else 0

theorem reunion_separation_descends : Descends reunionReport separationReadout := by
  rw [descends_iff_fibre_constant]; decide

theorem reunion_people_do_not_descend : ¬ Descends reunionReport peopleReadout := by
  rw [descends_iff_fibre_constant]; decide

/-- An actor keeping `m` beside the report answers the readout. -/
def Answers {k : Nat} (q : Fin n → K) (m : Fin n → Fin k) (a : Fin n → Int) : Prop :=
  ∃ g : K → Fin k → Int, ∀ x, a x = g (q x) (m x)

/-- An actor answers exactly when the readout descends through `(q, m)`. -/
theorem answers_iff_joint_descent {k : Nat} (q : Fin n → K) (m : Fin n → Fin k)
    (a : Fin n → Int) :
    Answers q m a ↔ ∀ x y, q x = q y → m x = m y → a x = a y := by
  constructor
  · intro ⟨g, h⟩ x y hq hm
    rw [h x, h y, hq, hm]
  · intro h
    have hc : FibreConstant (fun x => (q x, m x)) a := by
      intro x y hxy
      exact h x y (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    obtain ⟨abar, ha⟩ := descends_of_fibre_constant _ a hc
    exact ⟨fun ρ s => abar (ρ, s), ha⟩

/-- Inside one report fibre, different readouts need different memory states. -/
theorem memory_separates {k : Nat} (q : Fin n → K) (m : Fin n → Fin k)
    (a : Fin n → Int) (h : Answers q m a) (x y : Fin n)
    (hq : q x = q y) (ha : a x ≠ a y) : m x ≠ m y := by
  intro hm
  exact ha ((answers_iff_joint_descent q m a).mp h x y hq hm)

/-- Per-fibre bound: `j` records in one fibre with pairwise different readouts
need at least `j` memory states. -/
theorem fibre_memory_bound {k j : Nat} (q : Fin n → K) (m : Fin n → Fin k)
    (a : Fin n → Int) (h : Answers q m a) (ρ : K) (e : Fin j → Fin n)
    (he : ∀ i, q (e i) = ρ) (hd : ∀ i i', a (e i) = a (e i') → i = i') :
    j ≤ k := by
  apply fin_injective_le j k (fun i => m (e i))
  intro i i' hm
  apply hd
  by_cases hne : a (e i) = a (e i')
  · exact hne
  · exact absurd hm (memory_separates q m a h (e i) (e i') ((he i).trans (he i').symm) hne)

/-- Memory size one cannot answer the people at the reunion. -/
theorem reunion_needs_two_states (m : Fin 3 → Fin 1) :
    ¬ Answers reunionReport m peopleReadout := by
  intro h
  apply memory_separates reunionReport m peopleReadout h ⟨0, by decide⟩ ⟨2, by decide⟩
    (by decide) (by decide)
  exact Subsingleton.elim (α := Fin 1) _ _

/-- Two states suffice: keep the comparison itself. -/
theorem reunion_two_states_suffice :
    Answers reunionReport (fun x => if x.val = 2 then (1 : Fin 2) else 0) peopleReadout := by
  rw [answers_iff_joint_descent]; decide

/-- Bounded readouts: `2B + 1` memory states per report suffice. -/
theorem bounded_memory_suffices (q : Fin n → K) (a : Fin n → Int) (B : Nat)
    (hb : ∀ x, (a x).natAbs ≤ B) :
    ∃ m : Fin n → Fin (2 * B + 1), Answers q m a := by
  refine ⟨fun x => ⟨(a x + B).toNat, ?_⟩, fun _ s => (s.val : Int) - B, ?_⟩
  · have := hb x; omega
  · intro x
    have := hb x
    show a x = ((a x + B).toNat : Int) - B
    omega

/-- Unbounded repeat: no `k`-state memory answers `k + 1` traversals of one loop
with nonzero drift `W` at one report. -/
theorem unbounded_repeat (k : Nat) (m : Nat → Fin k) (g : Fin k → Int) (z W : Int)
    (hW : W ≠ 0) : ¬ ∀ i, i ≤ k → g (m i) = z + (i : Int) * W := by
  intro h
  have := pigeon (k + 1) k (fun i => (m i).val) (fun i _ => (m i).isLt) ?_
  · omega
  · intro a b ha hb hab
    have h1 := h a (by omega)
    have h2 := h b (by omega)
    have hm : m a = m b := Fin.ext hab
    rw [hm] at h1
    have h3 : (a : Int) * W = (b : Int) * W := by omega
    have := Int.eq_of_mul_eq_mul_right hW h3
    omega

end OmegaCodex.Reasoning.ReportDescent
