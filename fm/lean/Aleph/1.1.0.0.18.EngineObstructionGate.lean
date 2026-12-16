import Reasoning.ReportClosure
import Aleph.«1.2.0.0.41.ReportDescent»
import Aleph.«1.1.0.0.114.LocalGlobalObstructionSchema»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/EngineObstructionGate.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# EngineObstructionGate: Wave 2 Test 4 Lean Adapter & Soundness Link (`DER-15050`, `OWE-11000`)

Layer: formal constructive decision adapter and structural soundness link connecting the
authoritative Stage A / Stage B engine gate in `anomalon` PR `#1715`
(`bf2add110785df7065f454e35776774e0c5346c9`) back to `omega_codex` derivations `DER-14502`
(`WitnessedDifference.LocalGlobalObstructionSchema`) and `DER-13002..13004`
(`Reasoning.ReportDescent`, `Reasoning.ReportClosure`) over Lean 4.33.0 core
(`S0_lean_core_host`, dependencies strictly within `{propext, Quot.sound}`).

Zero Mathlib, zero `Classical.choice`, zero proof placeholders, zero compiler-trusted decide.

Establishes:
1. **Image-scoped `Factor q a` and lex-first `MinResidue q a`:**
   - `Factor q a` stores `rows : List (Q × A)` with `(rows.map Prod.fst).Nodup`, exact hit on every
     observed record `i : Fin n`, and `lookupRow rows ρ = none` on every unseen report `ρ` outside
     the observed image — remaining total at `n = 0` even when `A = Empty`.
   - `MinResidue q a` carries the lexicographically first colliding pair `(i, j)` (`i < j`,
     `q i = q j`, `a i ≠ a j`), unique in `(i, j)` (`minResidue_unique_pair`) and mutually exclusive
     with `Factor q a` (`factor_minResidue_exclusive`).
2. **Constructive total Stage B decision and strict 3-way Stage A / Stage B separation:**
   - `decideTable : (n : Nat) → (q : Fin n → Q) → (a : Fin n → A) → Sum (Factor q a) (MinResidue q a)`
     with `nonempty_factor_iff_fibre_constant` and `nonempty_minResidue_iff_not_fibre_constant`.
   - `evaluateGate` models strict Stage A before Stage B precedence: any Stage A refusal
     (`missingScope`, `digestMismatch`, `slotTransplant`, `invalidTerms`, `capacityExceeded`)
     emits `GateOutcome.stageARefused` and never fabricates a Stage B `MinResidue` or `Factor`
     (`stageA_refusal_never_emits_stageB`).
3. **Adapters to `DER-14502` and `DER-13002..13004`:**
   - For any `F : Fin f → Fin n → Fin r`, `a : Fin n → Int`, and summary projection `q : Fin n → Q`
     satisfying `∀ i j, Same F i j ↔ q i = q j`: `Nonempty (Factor q a) ↔ Recoverable F a`,
     `Nonempty (Factor q a) ↔ Descends q a`, and exact constructive maps into
     `LocalGlobalObstructionSchema.reasoningClosureCompleteInstance F a` (`GlobalSec` and
     `ObstructionWitness`), concretely checked on `ReportClosure.r12` vs `a3` (with unseen `(1, 0)`
     returning `none`).
4. **`F_2` parity solution / dual-mask soundness and declared conjunction soundness:**
   - Constructive `dotF2` linearity and transpose identity `dotF2_transpose`, yielding
     `parity_dual_mask_sound : ParityDualMask A b → ∀ x, ¬ (∀ r, dotF2 (A r) x = b r)` and
     mutual exclusion with `ParitySolution A b`, verified on the 3-cycle and Mermin-Peres parity
     systems (including the positive even control), plus `conjunction_witness_obstruction_exclusive`
     and `conjunction_requires_both_positive`.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.EngineObstructionGate

open OmegaCodex.Reasoning.ReportClosure
  (Same Recoverable findJoint findJoint_spec closure_iff residue_iff r12 a3 combined_reports)
open OmegaCodex.Reasoning.ReportDescent
  (FibreConstant Descends descends_iff_fibre_constant)
open WitnessedDifference.LocalGlobalObstructionSchema
  (LocalGlobalSystem CompleteLocalGlobalSystem reasoningClosureCompleteInstance
   reasoningClosureInstance reasoningClosure_global_iff_recoverable)

/-! ## 1. Image-scoped `Factor q a`, lex-first `MinResidue q a`, and uniqueness/exclusivity -/

/-- Exact association-list lookup on observed image rows (returns `none` outside observed keys). -/
def lookupRow {Q A : Type} [DecidableEq Q] : List (Q × A) → Q → Option A
  | [], _ => none
  | (k, v) :: rest, ρ => if k = ρ then some v else lookupRow rest ρ

theorem lookupRow_nil {Q A : Type} [DecidableEq Q] (ρ : Q) :
    lookupRow ([] : List (Q × A)) ρ = none := rfl

theorem mem_of_lookupRow_eq_some {Q A : Type} [DecidableEq Q] {rows : List (Q × A)}
    {ρ : Q} {v : A} (h : lookupRow rows ρ = some v) : (ρ, v) ∈ rows := by
  induction rows with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k, u⟩
    unfold lookupRow at h
    by_cases hkr : k = ρ
    · rw [if_pos hkr] at h
      injection h with huv
      subst hkr; subst huv
      exact List.Mem.head rest
    · rw [if_neg hkr] at h
      exact List.Mem.tail (k, u) (ih h)

theorem lookupRow_eq_none_iff_not_mem_keys {Q A : Type} [DecidableEq Q]
    (rows : List (Q × A)) (ρ : Q) :
    lookupRow rows ρ = none ↔ ρ ∉ rows.map Prod.fst := by
  induction rows with
  | nil => simp [lookupRow]
  | cons p rest ih =>
    rcases p with ⟨k, u⟩
    simp only [lookupRow, List.map_cons, List.mem_cons]
    by_cases hkr : k = ρ
    · rw [if_pos hkr]
      constructor
      · intro h; cases h
      · intro hnot; exact absurd (Or.inl hkr.symm) hnot
    · rw [if_neg hkr, ih]
      constructor
      · intro hnot hm
        rcases hm with rfl | hr
        · exact hkr rfl
        · exact hnot hr
      · intro hnot hr
        exact hnot (Or.inr hr)

theorem lookupRow_append_of_some {Q A : Type} [DecidableEq Q]
    (rows tail : List (Q × A)) (ρ : Q) (v : A)
    (h : lookupRow rows ρ = some v) :
    lookupRow (rows ++ tail) ρ = some v := by
  induction rows with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k, u⟩
    simp only [List.cons_append, lookupRow] at h ⊢
    by_cases hkr : k = ρ
    · rw [if_pos hkr] at h ⊢; exact h
    · rw [if_neg hkr] at h ⊢; exact ih h

theorem lookupRow_append_of_none {Q A : Type} [DecidableEq Q]
    (rows tail : List (Q × A)) (ρ : Q)
    (h : lookupRow rows ρ = none) :
    lookupRow (rows ++ tail) ρ = lookupRow tail ρ := by
  induction rows with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, u⟩
    simp only [List.cons_append, lookupRow] at h ⊢
    by_cases hkr : k = ρ
    · rw [if_pos hkr] at h; cases h
    · rw [if_neg hkr] at h ⊢; exact ih h

/-- Image-scoped factor certificate (`DER-15050`):
carries deduplicated observed `(report, readout)` pairs, agrees on every observed record `i`, and
returns `none` on every report `ρ` outside the observed image. Total at `n = 0` even for `A = Empty`. -/
structure Factor {n : Nat} {Q A : Type} [DecidableEq Q] (q : Fin n → Q) (a : Fin n → A) where
  rows : List (Q × A)
  nodup_keys : (rows.map Prod.fst).Nodup
  sound_hit : ∀ i : Fin n, lookupRow rows (q i) = some (a i)
  only_observed : ∀ ρ : Q, (∀ i : Fin n, q i ≠ ρ) → lookupRow rows ρ = none

/-- Lexicographically first colliding index pair `(i, j)` (`i < j`, `q i = q j`, `a i ≠ a j`). -/
structure MinResidue {n : Nat} {Q A : Type} (q : Fin n → Q) (a : Fin n → A) where
  i : Fin n
  j : Fin n
  lt : i.val < j.val
  same_report : q i = q j
  diff_readout : a i ≠ a j
  lex_min : ∀ i' j' : Fin n, i'.val < j'.val → q i' = q j' → a i' ≠ a j' →
    i.val < i'.val ∨ (i.val = i'.val ∧ j.val ≤ j'.val)

/-- Empty validated inventory (`n = 0`) always admits `Factor` with `rows = []`, even for `A = Empty`. -/
def factorEmpty {Q A : Type} [DecidableEq Q] (q : Fin 0 → Q) (a : Fin 0 → A) : Factor q a where
  rows := []
  nodup_keys := List.nodup_nil
  sound_hit := fun i => Fin.elim0 i
  only_observed := fun _ _ => rfl

/-- Explicit `A = Empty` totality witness at `n = 0`. -/
theorem factor_empty_over_empty_carrier {Q : Type} [DecidableEq Q] :
    (factorEmpty (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Q)
      (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Empty)).rows = [] := rfl

/-- Lookup outside the observed image always returns `none` and is absent from `rows.map Prod.fst`. -/
theorem factor_unseen_none {n : Nat} {Q A : Type} [DecidableEq Q]
    {q : Fin n → Q} {a : Fin n → A} (F : Factor q a) (ρ : Q)
    (hunseen : ∀ i : Fin n, q i ≠ ρ) :
    lookupRow F.rows ρ = none ∧ ρ ∉ F.rows.map Prod.fst :=
  ⟨F.only_observed ρ hunseen, (lookupRow_eq_none_iff_not_mem_keys F.rows ρ).mp (F.only_observed ρ hunseen)⟩

/-- Every `Factor q a` implies fibre constancy on `(q, a)`. -/
theorem factor_implies_fibre_constant {n : Nat} {Q A : Type} [DecidableEq Q]
    {q : Fin n → Q} {a : Fin n → A} (F : Factor q a) :
    ∀ i j : Fin n, q i = q j → a i = a j := by
  intro i j hq
  have hi := F.sound_hit i
  have hj := F.sound_hit j
  rw [hq] at hi
  have hsome : some (a i) = some (a j) := hi.symm.trans hj
  injection hsome

/-- Mutual exclusion on the same validated table: `Factor q a` and `MinResidue q a` cannot coexist. -/
theorem factor_minResidue_exclusive {n : Nat} {Q A : Type} [DecidableEq Q]
    {q : Fin n → Q} {a : Fin n → A} (F : Factor q a) (R : MinResidue q a) : False :=
  R.diff_readout (factor_implies_fibre_constant F R.i R.j R.same_report)

/-- Uniqueness of the lexicographically first `MinResidue` index pair `(i, j)`. -/
theorem minResidue_unique_pair {n : Nat} {Q A : Type}
    {q : Fin n → Q} {a : Fin n → A} (r1 r2 : MinResidue q a) :
    r1.i = r2.i ∧ r1.j = r2.j := by
  have h1 := r1.lex_min r2.i r2.j r2.lt r2.same_report r2.diff_readout
  have h2 := r2.lex_min r1.i r1.j r1.lt r1.same_report r1.diff_readout
  have hi : r1.i.val = r2.i.val := by
    rcases h1 with hlt1 | ⟨heq1, _⟩
    · rcases h2 with hlt2 | ⟨heq2, _⟩
      · omega
      · omega
    · exact heq1
  have hj : r1.j.val = r2.j.val := by
    rcases h1 with hlt1 | ⟨_, hle1⟩
    · omega
    · rcases h2 with hlt2 | ⟨_, hle2⟩
      · omega
      · omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-! ## 2. Constructive `decideTable`, equivalence theorems, and Stage A / Stage B separation -/

/-- Scan `j ∈ [jStart, jStart + fuel)` for the least index colliding with `i`. -/
def findCollisionJ {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (q : Fin n → Q) (a : Fin n → A) (i : Fin n) (jStart : Nat) : Nat → Option (Fin n)
  | 0 => none
  | fuel + 1 =>
    if hj : jStart < n then
      if q i = q ⟨jStart, hj⟩ ∧ a i ≠ a ⟨jStart, hj⟩ then some ⟨jStart, hj⟩
      else findCollisionJ q a i (jStart + 1) fuel
    else none

private theorem findCollisionJ_some {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (q : Fin n → Q) (a : Fin n → A) (i : Fin n) :
    ∀ (fuel jStart : Nat) (j : Fin n),
      findCollisionJ q a i jStart fuel = some j →
      jStart ≤ j.val ∧ q i = q j ∧ a i ≠ a j ∧
      ∀ j' : Fin n, jStart ≤ j'.val → j'.val < j.val → q i = q j' → a i = a j' := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ k ih =>
    intro jStart j h
    unfold findCollisionJ at h
    by_cases hj : jStart < n
    · rw [dif_pos hj] at h
      by_cases hc : q i = q ⟨jStart, hj⟩ ∧ a i ≠ a ⟨jStart, hj⟩
      · rw [if_pos hc] at h
        injection h with hjeq
        subst hjeq
        refine ⟨Nat.le_refl _, hc.1, hc.2, fun j' h1 h2 _ => ?_⟩
        exfalso
        change j'.val < jStart at h2
        omega
      · rw [if_neg hc] at h
        obtain ⟨hge, hq, hne, hmin⟩ := ih (jStart + 1) j h
        refine ⟨by omega, hq, hne, fun j' h1 h2 hq' => ?_⟩
        by_cases hje : j'.val = jStart
        · have hjfin : j' = ⟨jStart, hj⟩ := Fin.ext hje
          subst hjfin
          by_cases hae : a i = a ⟨jStart, hj⟩
          · exact hae
          · exact absurd ⟨hq', hae⟩ hc
        · exact hmin j' (by omega) h2 hq'
    · rw [dif_neg hj] at h; cases h

private theorem findCollisionJ_none {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (q : Fin n → Q) (a : Fin n → A) (i : Fin n) :
    ∀ (fuel jStart : Nat),
      findCollisionJ q a i jStart fuel = none →
      ∀ j' : Fin n, jStart ≤ j'.val → j'.val < jStart + fuel → q i = q j' → a i = a j' := by
  intro fuel
  induction fuel with
  | zero => intro jStart _ j' h1 h2 _; exfalso; omega
  | succ k ih =>
    intro jStart h j' h1 h2 hq'
    unfold findCollisionJ at h
    by_cases hj : jStart < n
    · rw [dif_pos hj] at h
      by_cases hc : q i = q ⟨jStart, hj⟩ ∧ a i ≠ a ⟨jStart, hj⟩
      · rw [if_pos hc] at h; cases h
      · rw [if_neg hc] at h
        by_cases hje : j'.val = jStart
        · have hjfin : j' = ⟨jStart, hj⟩ := Fin.ext hje
          subst hjfin
          by_cases hae : a i = a ⟨jStart, hj⟩
          · exact hae
          · exact absurd ⟨hq', hae⟩ hc
        · exact ih (jStart + 1) h j' (by omega) (by omega) hq'
    · have hjlt := j'.isLt
      exfalso; omega

/-- Outer lexicographic scan over `i ∈ [iStart, iStart + fuel)` for first colliding pair `(i, j)`. -/
def findMinCollisionFrom {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (q : Fin n → Q) (a : Fin n → A) (iStart : Nat) : Nat → Option (Fin n × Fin n)
  | 0 => none
  | fuel + 1 =>
    if hi : iStart < n then
      match findCollisionJ q a ⟨iStart, hi⟩ (iStart + 1) (n - (iStart + 1)) with
      | some j => some (⟨iStart, hi⟩, j)
      | none => findMinCollisionFrom q a (iStart + 1) fuel
    else none

private theorem findMinCollisionFrom_some {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (q : Fin n → Q) (a : Fin n → A) :
    ∀ (fuel iStart : Nat) (i j : Fin n),
      findMinCollisionFrom q a iStart fuel = some (i, j) →
      iStart ≤ i.val ∧ i.val < j.val ∧ q i = q j ∧ a i ≠ a j ∧
      ∀ i' j' : Fin n, iStart ≤ i'.val → i'.val < j'.val → q i' = q j' → a i' ≠ a j' →
        i.val < i'.val ∨ (i.val = i'.val ∧ j.val ≤ j'.val) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ k ih =>
    intro iStart i j h
    unfold findMinCollisionFrom at h
    by_cases hi : iStart < n
    · rw [dif_pos hi] at h
      cases hinner : findCollisionJ q a ⟨iStart, hi⟩ (iStart + 1) (n - (iStart + 1)) with
      | some j0 =>
        rw [hinner] at h
        injection h with hpair
        injection hpair with hieq hjeq
        subst hieq; subst hjeq
        obtain ⟨hge, hq, hne, hmin⟩ :=
          findCollisionJ_some q a ⟨iStart, hi⟩ (n - (iStart + 1)) (iStart + 1) j0 hinner
        refine ⟨Nat.le_refl _, by change iStart < j0.val; omega, hq, hne,
          fun i' j' hi' hlt' hq' hne' => ?_⟩
        by_cases he : i'.val = iStart
        · right
          have hfin : i' = ⟨iStart, hi⟩ := Fin.ext he
          subst hfin
          refine ⟨rfl, ?_⟩
          by_cases hltj : j'.val < j0.val
          · exfalso
            exact hne' (hmin j' (by change iStart + 1 ≤ j'.val; change iStart < j'.val at hlt'; omega) hltj hq')
          · omega
        · left
          change iStart < i'.val
          omega
      | none =>
        rw [hinner] at h
        obtain ⟨hge, hlt, hq, hne, hmin⟩ := ih (iStart + 1) i j h
        refine ⟨by omega, hlt, hq, hne, fun i' j' hi' hlt' hq' hne' => ?_⟩
        by_cases he : i'.val = iStart
        · exfalso
          have hfin : i' = ⟨iStart, hi⟩ := Fin.ext he
          subst hfin
          have hjlt := j'.isLt
          have hnone := findCollisionJ_none q a ⟨iStart, hi⟩ (n - (iStart + 1)) (iStart + 1) hinner
            j' (by change iStart < j'.val at hlt'; omega) (by omega) hq'
          exact hne' hnone
        · exact hmin i' j' (by omega) hlt' hq' hne'
    · rw [dif_neg hi] at h; cases h

private theorem findMinCollisionFrom_none {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (q : Fin n → Q) (a : Fin n → A) :
    ∀ (fuel iStart : Nat),
      findMinCollisionFrom q a iStart fuel = none →
      ∀ i' j' : Fin n, iStart ≤ i'.val → i'.val < iStart + fuel → i'.val < j'.val →
        q i' = q j' → a i' = a j' := by
  intro fuel
  induction fuel with
  | zero => intro iStart _ i' _ h1 h2 _ _; exfalso; omega
  | succ k ih =>
    intro iStart h i' j' h1 h2 hlt hq'
    unfold findMinCollisionFrom at h
    by_cases hi : iStart < n
    · rw [dif_pos hi] at h
      cases hinner : findCollisionJ q a ⟨iStart, hi⟩ (iStart + 1) (n - (iStart + 1)) with
      | some j0 => rw [hinner] at h; cases h
      | none =>
        rw [hinner] at h
        by_cases he : i'.val = iStart
        · have hfin : i' = ⟨iStart, hi⟩ := Fin.ext he
          subst hfin
          have hjlt := j'.isLt
          exact findCollisionJ_none q a ⟨iStart, hi⟩ (n - (iStart + 1)) (iStart + 1) hinner
            j' (by change iStart < j'.val at hlt; omega) (by omega) hq'
        · exact ih (iStart + 1) h i' j' (by omega) (by omega) hlt hq'
    · have hilt := i'.isLt
      exfalso; omega

/-- Build deduplicated `rows : List (Q × A)` in deterministic first-occurrence order `0, 1, ..., n - 1`. -/
def buildFactorRowsAux {n : Nat} {Q A : Type} [DecidableEq Q]
    (q : Fin n → Q) (a : Fin n → A) (idx : Nat) (acc : List (Q × A)) : Nat → List (Q × A)
  | 0 => acc
  | fuel + 1 =>
    if hi : idx < n then
      match lookupRow acc (q ⟨idx, hi⟩) with
      | some _ => buildFactorRowsAux q a (idx + 1) acc fuel
      | none => buildFactorRowsAux q a (idx + 1) (acc ++ [(q ⟨idx, hi⟩, a ⟨idx, hi⟩)]) fuel
    else acc

private theorem buildFactorRowsAux_spec {n : Nat} {Q A : Type} [DecidableEq Q]
    (q : Fin n → Q) (a : Fin n → A)
    (hfc : ∀ i j : Fin n, q i = q j → a i = a j) :
    ∀ (fuel idx : Nat) (acc : List (Q × A)),
      (acc.map Prod.fst).Nodup →
      (∀ p ∈ acc, ∃ k : Fin n, q k = p.1 ∧ a k = p.2) →
      (∀ k : Fin n, k.val < idx → lookupRow acc (q k) = some (a k)) →
      let res := buildFactorRowsAux q a idx acc fuel
      (res.map Prod.fst).Nodup ∧
      (∀ p ∈ res, ∃ k : Fin n, q k = p.1 ∧ a k = p.2) ∧
      (∀ k : Fin n, k.val < idx + fuel → lookupRow res (q k) = some (a k)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx acc hnd hobs hhit
    exact ⟨hnd, hobs, fun k hk => hhit k (by omega)⟩
  | succ m ih =>
    intro idx acc hnd hobs hhit
    unfold buildFactorRowsAux
    by_cases hi : idx < n
    · rw [dif_pos hi]
      dsimp only
      cases hlook : lookupRow acc (q ⟨idx, hi⟩) with
      | some v =>
        have hv : v = a ⟨idx, hi⟩ := by
          obtain ⟨k, hqk, hak⟩ := hobs (q ⟨idx, hi⟩, v) (mem_of_lookupRow_eq_some hlook)
          exact hak.symm.trans (hfc k ⟨idx, hi⟩ hqk)
        subst hv
        have hhit' : ∀ k : Fin n, k.val < idx + 1 → lookupRow acc (q k) = some (a k) := by
          intro k hk
          by_cases hklt : k.val < idx
          · exact hhit k hklt
          · have hkeq : k = ⟨idx, hi⟩ := Fin.ext (show k.val = idx by omega)
            subst hkeq; exact hlook
        have hstep := ih (idx + 1) acc hnd hobs hhit'
        exact ⟨hstep.1, hstep.2.1, fun k hk => hstep.2.2 k (by omega)⟩
      | none =>
        have hnotmem : q ⟨idx, hi⟩ ∉ acc.map Prod.fst :=
          (lookupRow_eq_none_iff_not_mem_keys acc (q ⟨idx, hi⟩)).mp hlook
        have hnd' : ((acc ++ [(q ⟨idx, hi⟩, a ⟨idx, hi⟩)]).map Prod.fst).Nodup := by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hnd, by simp, fun u hu v hv => ?_⟩
          rw [List.mem_singleton] at hv
          subst hv
          intro heq; subst heq; exact hnotmem hu
        have hobs' : ∀ p ∈ acc ++ [(q ⟨idx, hi⟩, a ⟨idx, hi⟩)],
            ∃ k : Fin n, q k = p.1 ∧ a k = p.2 := by
          intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hobs p hp1
          · rw [List.mem_singleton] at hp2
            subst hp2
            exact ⟨⟨idx, hi⟩, rfl, rfl⟩
        have hhit' : ∀ k : Fin n, k.val < idx + 1 →
            lookupRow (acc ++ [(q ⟨idx, hi⟩, a ⟨idx, hi⟩)]) (q k) = some (a k) := by
          intro k hk
          by_cases hklt : k.val < idx
          · exact lookupRow_append_of_some acc _ (q k) (a k) (hhit k hklt)
          · have hkeq : k = ⟨idx, hi⟩ := Fin.ext (show k.val = idx by omega)
            subst hkeq
            rw [lookupRow_append_of_none acc _ (q ⟨idx, hi⟩) hlook]
            unfold lookupRow
            rw [if_pos rfl]
        have hstep := ih (idx + 1) (acc ++ [(q ⟨idx, hi⟩, a ⟨idx, hi⟩)]) hnd' hobs' hhit'
        exact ⟨hstep.1, hstep.2.1, fun k hk => hstep.2.2 k (by omega)⟩
    · rw [dif_neg hi]
      refine ⟨hnd, hobs, fun k _ => hhit k (by have := k.isLt; omega)⟩

/-- Constructive image-scoped `Factor q a` from fibre constancy (zero `Classical.choice`). -/
def factorOfFibreConstant {n : Nat} {Q A : Type} [DecidableEq Q]
    (q : Fin n → Q) (a : Fin n → A)
    (hfc : ∀ i j : Fin n, q i = q j → a i = a j) : Factor q a :=
  let rows := buildFactorRowsAux q a 0 [] n
  have hspec := buildFactorRowsAux_spec q a hfc n 0 [] List.nodup_nil
    (fun _ hm => by cases hm) (fun k hk => False.elim (by omega))
  { rows := rows
    nodup_keys := hspec.1
    sound_hit := fun i => hspec.2.2 i (by have := i.isLt; omega)
    only_observed := fun ρ hunseen => by
      cases hl : lookupRow rows ρ with
      | none => rfl
      | some v =>
        obtain ⟨k, hqk, _⟩ := hspec.2.1 (ρ, v) (mem_of_lookupRow_eq_some hl)
        exact absurd hqk (hunseen k) }

/-- Constructive total Stage B decision (`DER-15050`):
returns either an image-scoped first-occurrence `Factor q a` or the unique lex-first `MinResidue q a`. -/
def decideTable (n : Nat) {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (q : Fin n → Q) (a : Fin n → A) : Sum (Factor q a) (MinResidue q a) :=
  match h : findMinCollisionFrom q a 0 n with
  | some (i, j) =>
    have hspec := findMinCollisionFrom_some q a n 0 i j h
    Sum.inr
      { i := i
        j := j
        lt := hspec.2.1
        same_report := hspec.2.2.1
        diff_readout := hspec.2.2.2.1
        lex_min := fun i' j' hlt hq hne =>
          hspec.2.2.2.2 i' j' (Nat.zero_le _) hlt hq hne }
  | none =>
    have hfc : ∀ i j : Fin n, q i = q j → a i = a j := by
      intro i j hq
      by_cases hlt : i.val < j.val
      · exact findMinCollisionFrom_none q a n 0 h i j (Nat.zero_le _) (by have := i.isLt; omega) hlt hq
      · by_cases heq : i.val = j.val
        · exact congrArg a (Fin.ext heq)
        · exact (findMinCollisionFrom_none q a n 0 h j i (Nat.zero_le _)
            (by have := j.isLt; omega) (by omega) hq.symm).symm
    Sum.inl (factorOfFibreConstant q a hfc)

/-- Exact equivalence: `Nonempty (Factor q a) ↔ ∀ i j, q i = q j → a i = a j`. -/
theorem nonempty_factor_iff_fibre_constant {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (q : Fin n → Q) (a : Fin n → A) :
    Nonempty (Factor q a) ↔ ∀ i j : Fin n, q i = q j → a i = a j := by
  constructor
  · rintro ⟨F⟩
    exact factor_implies_fibre_constant F
  · intro hfc
    exact ⟨factorOfFibreConstant q a hfc⟩

/-- Exact equivalence for `MinResidue q a` inhabitation. -/
theorem nonempty_minResidue_iff_not_fibre_constant {n : Nat} {Q A : Type}
    [DecidableEq Q] [DecidableEq A] (q : Fin n → Q) (a : Fin n → A) :
    Nonempty (MinResidue q a) ↔ ∃ i j : Fin n, q i = q j ∧ a i ≠ a j := by
  constructor
  · rintro ⟨R⟩
    exact ⟨R.i, R.j, R.same_report, R.diff_readout⟩
  · rintro ⟨i, j, hq, hne⟩
    cases h : decideTable n q a with
    | inl F => exact absurd (factor_implies_fibre_constant F i j hq) hne
    | inr R => exact ⟨R⟩

/-- Explicit Stage A operational / binding refusal codes (never conflated with Stage B `MinResidue`). -/
inductive StageARefusal : Type where
  | missingScope
  | digestMismatch
  | slotTransplant
  | invalidTerms
  | capacityExceeded
  deriving DecidableEq

/-- 3-way authoritative gate outcome enforcing Stage A before Stage B precedence. -/
inductive GateOutcome (n : Nat) (Q A : Type) [DecidableEq Q] (q : Fin n → Q) (a : Fin n → A) : Type where
  | stageARefused (err : StageARefusal)
  | stageBFactor (w : Factor q a)
  | stageBResidue (r : MinResidue q a)

/-- Authoritative 3-way gate evaluator: runs Stage A first; runs `decideTable` only when Stage A passes. -/
def evaluateGate {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (stageA : Option StageARefusal) (q : Fin n → Q) (a : Fin n → A) :
    GateOutcome n Q A q a :=
  match stageA with
  | some err => GateOutcome.stageARefused err
  | none =>
    match decideTable n q a with
    | Sum.inl w => GateOutcome.stageBFactor w
    | Sum.inr r => GateOutcome.stageBResidue r

/-- Strict Stage A precedence (`DER-15050`): whenever Stage A refuses, the gate returns
`stageARefused err` and NEVER emits a Stage B `Factor` or fabricates a Stage B `MinResidue`. -/
theorem stageA_refusal_never_emits_stageB {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (err : StageARefusal) (q : Fin n → Q) (a : Fin n → A) :
    evaluateGate (some err) q a = GateOutcome.stageARefused err ∧
    (∀ w : Factor q a, evaluateGate (some err) q a ≠ GateOutcome.stageBFactor w) ∧
    (∀ r : MinResidue q a, evaluateGate (some err) q a ≠ GateOutcome.stageBResidue r) := by
  refine ⟨rfl, (fun w h => by cases h), (fun r h => by cases h)⟩

/-- When Stage A passes (`none`), `evaluateGate` emits `stageBFactor` iff fibre-constant and
`stageBResidue` iff colliding. -/
theorem stageB_total_when_stageA_ok {n : Nat} {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (q : Fin n → Q) (a : Fin n → A) :
    ((∃ w : Factor q a, evaluateGate none q a = GateOutcome.stageBFactor w) ↔
      ∀ i j : Fin n, q i = q j → a i = a j) ∧
    ((∃ r : MinResidue q a, evaluateGate none q a = GateOutcome.stageBResidue r) ↔
      ∃ i j : Fin n, q i = q j ∧ a i ≠ a j) := by
  unfold evaluateGate
  cases h : decideTable n q a with
  | inl w =>
    have hfc := factor_implies_fibre_constant w
    constructor
    · exact ⟨fun _ => hfc, fun _ => ⟨w, rfl⟩⟩
    · constructor
      · rintro ⟨r, hr⟩; cases hr
      · rintro ⟨i, j, hq, hne⟩; exact absurd (hfc i j hq) hne
  | inr r =>
    constructor
    · constructor
      · rintro ⟨w, hw⟩; cases hw
      · intro hfc; exact absurd (hfc r.i r.j r.same_report) r.diff_readout
    · exact ⟨fun _ => ⟨r.i, r.j, r.same_report, r.diff_readout⟩, fun _ => ⟨r, rfl⟩⟩

/-! ## 3. Adapters to `DER-14502` (`LocalGlobalObstructionSchema`) and `DER-13002..13004` -/

/-- Adapter to `ReportDescent` (`DER-13002`) and `ReportClosure` (`DER-13004`) when
`Same F i j ↔ q i = q j`. -/
theorem factor_iff_recoverable_and_descends {f n r : Nat} {Q : Type} [DecidableEq Q]
    (F : Fin f → Fin n → Fin r) (q : Fin n → Q) (a : Fin n → Int)
    (hSame : ∀ i j : Fin n, Same F i j ↔ q i = q j) :
    (Nonempty (Factor q a) ↔ Recoverable F a) ∧
    (Nonempty (Factor q a) ↔ Descends q a) ∧
    (Nonempty (MinResidue q a) ↔ ¬ Recoverable F a) := by
  have hfc_iff : (∀ i j : Fin n, q i = q j → a i = a j) ↔ (∀ i j : Fin n, Same F i j → a i = a j) :=
    ⟨fun h i j hs => h i j ((hSame i j).mp hs), fun h i j hq => h i j ((hSame i j).mpr hq)⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [nonempty_factor_iff_fibre_constant, closure_iff]
    exact hfc_iff
  · rw [nonempty_factor_iff_fibre_constant, descends_iff_fibre_constant]
    exact Iff.rfl
  · rw [nonempty_minResidue_iff_not_fibre_constant, residue_iff]
    constructor
    · rintro ⟨i, j, hq, hne⟩; exact ⟨i, j, (hSame i j).mpr hq, hne⟩
    · rintro ⟨i, j, hs, hne⟩; exact ⟨i, j, (hSame i j).mp hs, hne⟩

/-- Constructive map from a Stage B `MinResidue q a` into `DER-14502`'s
`reasoningClosureInstance F a` obstruction witness type. -/
def minResidueToSchemaObstruction {f n r : Nat} {Q : Type}
    (F : Fin f → Fin n → Fin r) (q : Fin n → Q) (a : Fin n → Int)
    (hSame : ∀ i j : Fin n, Same F i j ↔ q i = q j)
    (R : MinResidue q a) : (reasoningClosureInstance F a).ObstructionWitness :=
  ⟨(R.i, R.j), (hSame R.i R.j).mpr R.same_report, R.diff_readout⟩

/-- Constructive map from a Stage B `Factor q a` into `DER-14502`'s
`reasoningClosureInstance F a` global section type. -/
def factorToSchemaGlobalSec {f n r : Nat} {Q : Type} [DecidableEq Q]
    (F : Fin f → Fin n → Fin r) (q : Fin n → Q) (a : Fin n → Int)
    (hSame : ∀ i j : Fin n, Same F i j ↔ q i = q j)
    (W : Factor q a) : (reasoningClosureInstance F a).GlobalSec :=
  have hc : ∀ x y : Fin n, Same F x y → a x = a y := fun x y hs =>
    factor_implies_fibre_constant W x y ((hSame x y).mp hs)
  ⟨fun v => findJoint F a v n, fun x => (findJoint_spec F a hc x n x.isLt).symm⟩

/-- Full adapter equivalence linking `EngineObstructionGate` directly to `DER-14502`
(`LocalGlobalObstructionSchema.reasoningClosureCompleteInstance`). -/
theorem adapter_to_localGlobalObstructionSchema {f n r : Nat} {Q : Type} [DecidableEq Q]
    (F : Fin f → Fin n → Fin r) (q : Fin n → Q) (a : Fin n → Int)
    (hSame : ∀ i j : Fin n, Same F i j ↔ q i = q j) :
    (Nonempty (Factor q a) ↔ (reasoningClosureInstance F a).GlobalExists) ∧
    (Nonempty (MinResidue q a) ↔ Nonempty (reasoningClosureInstance F a).ObstructionWitness) := by
  refine ⟨?_, ?_⟩
  · rw [reasoningClosure_global_iff_recoverable]
    exact (factor_iff_recoverable_and_descends F q a hSame).1
  · constructor
    · rintro ⟨R⟩
      exact ⟨minResidueToSchemaObstruction F q a hSame R⟩
    · rintro ⟨⟨⟨i, j⟩, hs, hne⟩⟩
      exact (nonempty_minResidue_iff_not_fibre_constant q a).mpr ⟨i, j, (hSame i j).mp hs, hne⟩

/-- Concrete adapter witness on `ReportClosure.r12` vs `a3`:
singleton `r12 0` yields `Sum.inr` with exact lex-first `MinResidue` pair `(0, 1)` (refuting
`Recoverable`), whereas joint `(r12 0, r12 1)` yields `Sum.inl` with 3 observed rows and returns
`none` on the unseen pair `(1, 0)`. -/
def r12JointProj (x : Fin 3) : Fin 2 × Fin 2 := (r12 0 x, r12 1 x)

theorem adapter_r12_decideTable :
    (∃ R : MinResidue (r12 0) a3,
      decideTable 3 (r12 0) a3 = Sum.inr R ∧ R.i = ⟨0, by decide⟩ ∧ R.j = ⟨1, by decide⟩) ∧
    ¬ Recoverable (fun _ : Fin 1 => r12 0) a3 ∧
    (∃ W : Factor r12JointProj a3,
      decideTable 3 r12JointProj a3 = Sum.inl W ∧
      W.rows.length = 3 ∧
      lookupRow W.rows (⟨0, by decide⟩, ⟨0, by decide⟩) = some 0 ∧
      lookupRow W.rows (⟨0, by decide⟩, ⟨1, by decide⟩) = some 1 ∧
      lookupRow W.rows (⟨1, by decide⟩, ⟨1, by decide⟩) = some 0 ∧
      lookupRow W.rows (⟨1, by decide⟩, ⟨0, by decide⟩) = none) := by
  refine ⟨?_, combined_reports.1, ?_⟩
  · cases h : decideTable 3 (r12 0) a3 with
    | inl W =>
      have hne : a3 ⟨0, by decide⟩ ≠ a3 ⟨1, by decide⟩ := by decide
      exact absurd (factor_implies_fibre_constant W ⟨0, by decide⟩ ⟨1, by decide⟩ rfl) hne
    | inr R =>
      let h01 : MinResidue (r12 0) a3 :=
        { i := ⟨0, by decide⟩
          j := ⟨1, by decide⟩
          lt := by decide
          same_report := rfl
          diff_readout := by decide
          lex_min := by
            intro i' j' hlt' _ _
            by_cases hi0 : i'.val = 0
            · right
              change 0 = i'.val ∧ 1 ≤ j'.val
              exact ⟨hi0.symm, by omega⟩
            · left
              change 0 < i'.val
              omega }
      obtain ⟨hi, hj⟩ := minResidue_unique_pair R h01
      exact ⟨R, rfl, hi, hj⟩
  · cases h : decideTable 3 r12JointProj a3 with
    | inr R =>
      have hsame : Same r12 R.i R.j := fun k =>
        match k with
        | ⟨0, _⟩ => congrArg Prod.fst R.same_report
        | ⟨1, _⟩ => congrArg Prod.snd R.same_report
      exact absurd ((closure_iff r12 a3).mp combined_reports.2.2 R.i R.j hsame) R.diff_readout
    | inl W =>
      have hlen : W.rows.length = 3 := by
        have hrows : W.rows = buildFactorRowsAux r12JointProj a3 0 [] 3 := by
          unfold decideTable at h
          split at h
          · cases h
          · injection h with hW
            rw [← hW]; rfl
        rw [hrows]; decide
      refine ⟨W, rfl, hlen,
        W.sound_hit ⟨0, by decide⟩,
        W.sound_hit ⟨1, by decide⟩,
        W.sound_hit ⟨2, by decide⟩,
        W.only_observed (⟨1, by decide⟩, ⟨0, by decide⟩) (by decide)⟩

/-! ## 4. `F_2` parity solution / dual-mask soundness and declared conjunction soundness -/

/-- Exact `F_2` parity sum over a `List Bool`. -/
def xorList : List Bool → Bool
  | [] => false
  | b :: bs => xor b (xorList bs)

private theorem xorList_map_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorList (l.map fun x => xor (f x) (g x)) = xor (xorList (l.map f)) (xorList (l.map g)) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, xorList, ih]
    cases f a <;> cases g a <;> cases xorList (rest.map f) <;> cases xorList (rest.map g) <;> rfl

private theorem xorList_map_false {α : Type} (l : List α) :
    xorList (l.map fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons _ rest ih => simp only [List.map_cons, xorList, ih]; rfl

private theorem xorList_map_and_left {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    xorList (l.map fun x => c && f x) = (c && xorList (l.map f)) := by
  induction l with
  | nil => cases c <;> rfl
  | cons a rest ih =>
    simp only [List.map_cons, xorList, ih]
    cases c <;> cases f a <;> cases xorList (rest.map f) <;> rfl

private theorem xorList_map_and_right {α : Type} (l : List α) (f : α → Bool) (c : Bool) :
    xorList (l.map fun x => f x && c) = (xorList (l.map f) && c) := by
  induction l with
  | nil => cases c <;> rfl
  | cons a rest ih =>
    simp only [List.map_cons, xorList, ih]
    cases c <;> cases f a <;> cases xorList (rest.map f) <;> rfl

private theorem xorList_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Bool) :
    xorList (l1.map fun a => xorList (l2.map fun b => f a b)) =
    xorList (l2.map fun b => xorList (l1.map fun a => f a b)) := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, xorList]
    symm
    exact xorList_map_false l2
  | cons a rest ih =>
    simp only [List.map_cons, xorList, ih]
    rw [← xorList_map_xor l2 (fun b => f a b) (fun b => xorList (rest.map fun x => f x b))]

/-- Exact `F_2` inner product `u · v = ⊕_{k} (u k && v k)`. -/
def dotF2 {k : Nat} (u v : Fin k → Bool) : Bool :=
  xorList ((List.finRange k).map fun i => u i && v i)

theorem dotF2_zero_left {k : Nat} (v : Fin k → Bool) :
    dotF2 (fun _ => false) v = false := by
  unfold dotF2
  have h : ((List.finRange k).map fun i => false && v i) = ((List.finRange k).map fun _ => false) := by
    apply List.map_congr_left
    intro _ _; rfl
  rw [h]
  exact xorList_map_false _

/-- Exact `F_2` matrix-vector transpose identity: `w^T (A x) = (w^T A) x`. -/
theorem dotF2_transpose {m k : Nat} (w : Fin m → Bool)
    (A : Fin m → Fin k → Bool) (x : Fin k → Bool) :
    dotF2 w (fun r => dotF2 (A r) x) = dotF2 (fun c => dotF2 w (fun r => A r c)) x := by
  unfold dotF2
  have hL : ((List.finRange m).map fun r => w r && xorList ((List.finRange k).map fun c => A r c && x c)) =
      ((List.finRange m).map fun r => xorList ((List.finRange k).map fun c => w r && (A r c && x c))) := by
    apply List.map_congr_left
    intro r _
    exact (xorList_map_and_left (w r) (List.finRange k) (fun c => A r c && x c)).symm
  have hR : ((List.finRange k).map fun c => xorList ((List.finRange m).map fun r => w r && A r c) && x c) =
      ((List.finRange k).map fun c => xorList ((List.finRange m).map fun r => (w r && A r c) && x c)) := by
    apply List.map_congr_left
    intro c _
    exact (xorList_map_and_right (List.finRange m) (fun r => w r && A r c) (x c)).symm
  have hassoc : ∀ (r : Fin m) (c : Fin k), (w r && (A r c && x c)) = ((w r && A r c) && x c) := by
    intro r c; cases w r <;> cases A r c <;> cases x c <;> rfl
  rw [hL, hR, xorList_swap]
  congr 1
  apply List.map_congr_left
  intro c _
  congr 1
  apply List.map_congr_left
  intro r _
  exact hassoc r c

/-- Positive `F_2` parity solution certificate `A x = b`. -/
structure ParitySolution {m k : Nat} (A : Fin m → Fin k → Bool) (b : Fin m → Bool) where
  x : Fin k → Bool
  solves : ∀ r : Fin m, dotF2 (A r) x = b r

/-- Negative `F_2` parity dual-mask certificate (`w^T A = 0` and `w^T b = 1`). -/
structure ParityDualMask {m k : Nat} (A : Fin m → Fin k → Bool) (b : Fin m → Bool) where
  w : Fin m → Bool
  annihilates_A : ∀ c : Fin k, dotF2 w (fun r => A r c) = false
  witnesses_b : dotF2 w b = true

/-- `F_2` dual-mask soundness (`DER-15050`): `(w^T A = 0 ∧ w^T b = 1) → ∀ x, A x ≠ b`. -/
theorem parity_dual_mask_sound {m k : Nat}
    {A : Fin m → Fin k → Bool} {b : Fin m → Bool}
    (w : Fin m → Bool)
    (hann : ∀ c : Fin k, dotF2 w (fun r => A r c) = false)
    (hb : dotF2 w b = true) :
    ∀ x : Fin k → Bool, ¬ (∀ r : Fin m, dotF2 (A r) x = b r) := by
  intro x hsol
  have h1 : dotF2 w (fun r => dotF2 (A r) x) = dotF2 w b := by
    have hfun : (fun r => dotF2 (A r) x) = b := funext hsol
    rw [hfun]
  have h2 : (fun c => dotF2 w (fun r => A r c)) = (fun _ => false) := funext hann
  rw [dotF2_transpose, h2, dotF2_zero_left, hb] at h1
  exact Bool.noConfusion h1

/-- Mutual exclusion between `ParitySolution A b` and `ParityDualMask A b`. -/
theorem parity_solution_dual_mask_exclusive {m k : Nat}
    {A : Fin m → Fin k → Bool} {b : Fin m → Bool}
    (S : ParitySolution A b) (D : ParityDualMask A b) : False :=
  parity_dual_mask_sound D.w D.annihilates_A D.witnesses_b S.x S.solves

/-- 3-cycle inconsistent `F_2` system: `x + y = 0, y + z = 0, z + x = 1` (zero report collisions
when each row carries its distinct equation index, yet `ParityDualMask` `w = (1, 1, 1)` certifies
no solution exists). -/
def cycle3A : Fin 3 → Fin 3 → Bool
  | ⟨0, _⟩, ⟨0, _⟩ => true  | ⟨0, _⟩, ⟨1, _⟩ => true  | ⟨0, _⟩, ⟨2, _⟩ => false
  | ⟨1, _⟩, ⟨0, _⟩ => false | ⟨1, _⟩, ⟨1, _⟩ => true  | ⟨1, _⟩, ⟨2, _⟩ => true
  | ⟨2, _⟩, ⟨0, _⟩ => true  | ⟨2, _⟩, ⟨1, _⟩ => false | ⟨2, _⟩, ⟨2, _⟩ => true

def cycle3b : Fin 3 → Bool
  | ⟨0, _⟩ => false | ⟨1, _⟩ => false | ⟨2, _⟩ => true

def cycle3Dual : ParityDualMask cycle3A cycle3b where
  w := fun _ => true
  annihilates_A := by decide
  witnesses_b := by decide

theorem cycle3_parity_dual_mask_witness :
    Nonempty (ParityDualMask cycle3A cycle3b) ∧
    ¬ Nonempty (ParitySolution cycle3A cycle3b) :=
  ⟨⟨cycle3Dual⟩, fun ⟨S⟩ => parity_solution_dual_mask_exclusive S cycle3Dual⟩

/-- 6-context, 9-variable Mermin-Peres `F_2` parity matrix (3 rows + 3 columns of a 3×3 grid). -/
def merminPeresA : Fin 6 → Fin 9 → Bool
  | ⟨0, _⟩, ⟨c, _⟩ => decide (c = 0 ∨ c = 1 ∨ c = 2)
  | ⟨1, _⟩, ⟨c, _⟩ => decide (c = 3 ∨ c = 4 ∨ c = 5)
  | ⟨2, _⟩, ⟨c, _⟩ => decide (c = 6 ∨ c = 7 ∨ c = 8)
  | ⟨3, _⟩, ⟨c, _⟩ => decide (c = 0 ∨ c = 3 ∨ c = 6)
  | ⟨4, _⟩, ⟨c, _⟩ => decide (c = 1 ∨ c = 4 ∨ c = 7)
  | ⟨5, _⟩, ⟨c, _⟩ => decide (c = 2 ∨ c = 5 ∨ c = 8)

def merminPeresOddB : Fin 6 → Bool
  | ⟨5, _⟩ => true
  | _ => false

def merminPeresEvenB : Fin 6 → Bool := fun _ => false

def merminPeresDual : ParityDualMask merminPeresA merminPeresOddB where
  w := fun _ => true
  annihilates_A := by decide
  witnesses_b := by decide

def merminPeresEvenSol : ParitySolution merminPeresA merminPeresEvenB where
  x := fun _ => false
  solves := by decide

theorem mermin_peres_parity_separation :
    Nonempty (ParityDualMask merminPeresA merminPeresOddB) ∧
    ¬ Nonempty (ParitySolution merminPeresA merminPeresOddB) ∧
    Nonempty (ParitySolution merminPeresA merminPeresEvenB) :=
  ⟨⟨merminPeresDual⟩,
   fun ⟨S⟩ => parity_solution_dual_mask_exclusive S merminPeresDual,
   ⟨merminPeresEvenSol⟩⟩

/-- Declared conjunction certificate requiring BOTH positive witnesses (`Factor` and `ParitySolution`). -/
structure ConjunctionWitness {n m k : Nat} {Q A : Type} [DecidableEq Q]
    (q : Fin n → Q) (a : Fin n → A)
    (M : Fin m → Fin k → Bool) (b : Fin m → Bool) where
  factor : Factor q a
  parity : ParitySolution M b

/-- Declared conjunction obstruction: either a Stage B report residue or an `F_2` dual mask. -/
inductive ConjunctionObstruction {n m k : Nat} {Q A : Type}
    (q : Fin n → Q) (a : Fin n → A)
    (M : Fin m → Fin k → Bool) (b : Fin m → Bool) : Type where
  | reportResidue (r : MinResidue q a)
  | parityDual (d : ParityDualMask M b)

theorem conjunction_witness_obstruction_exclusive {n m k : Nat} {Q A : Type} [DecidableEq Q]
    {q : Fin n → Q} {a : Fin n → A} {M : Fin m → Fin k → Bool} {b : Fin m → Bool}
    (W : ConjunctionWitness q a M b) (O : ConjunctionObstruction q a M b) : False := by
  cases O with
  | reportResidue r => exact factor_minResidue_exclusive W.factor r
  | parityDual d => exact parity_solution_dual_mask_exclusive W.parity d

theorem conjunction_requires_both_positive {n m k : Nat} {Q A : Type}
    [DecidableEq Q] [DecidableEq A]
    (q : Fin n → Q) (a : Fin n → A)
    (M : Fin m → Fin k → Bool) (b : Fin m → Bool) :
    Nonempty (ConjunctionWitness q a M b) ↔
      (∀ i j : Fin n, q i = q j → a i = a j) ∧
      (∃ x : Fin k → Bool, ∀ r : Fin m, dotF2 (M r) x = b r) := by
  constructor
  · rintro ⟨W⟩
    exact ⟨factor_implies_fibre_constant W.factor, ⟨W.parity.x, W.parity.solves⟩⟩
  · rintro ⟨hfc, ⟨x, hx⟩⟩
    exact ⟨{ factor := factorOfFibreConstant q a hfc, parity := { x := x, solves := hx } }⟩

/-! ## 5. Dependency audit (`#print axioms`, strictly within `{propext, Quot.sound}`) -/

#print axioms lookupRow_nil
#print axioms mem_of_lookupRow_eq_some
#print axioms lookupRow_eq_none_iff_not_mem_keys
#print axioms lookupRow_append_of_some
#print axioms lookupRow_append_of_none
#print axioms factor_empty_over_empty_carrier
#print axioms factor_unseen_none
#print axioms factor_implies_fibre_constant
#print axioms factor_minResidue_exclusive
#print axioms minResidue_unique_pair
#print axioms nonempty_factor_iff_fibre_constant
#print axioms nonempty_minResidue_iff_not_fibre_constant
#print axioms stageA_refusal_never_emits_stageB
#print axioms stageB_total_when_stageA_ok
#print axioms factor_iff_recoverable_and_descends
#print axioms adapter_to_localGlobalObstructionSchema
#print axioms adapter_r12_decideTable
#print axioms dotF2_zero_left
#print axioms dotF2_transpose
#print axioms parity_dual_mask_sound
#print axioms parity_solution_dual_mask_exclusive
#print axioms cycle3_parity_dual_mask_witness
#print axioms mermin_peres_parity_separation
#print axioms conjunction_witness_obstruction_exclusive
#print axioms conjunction_requires_both_positive

end WitnessedDifference.EngineObstructionGate
