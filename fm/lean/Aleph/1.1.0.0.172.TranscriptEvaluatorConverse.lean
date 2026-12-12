import WitnessedDifference.ProbeAcquisition

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/TranscriptEvaluatorConverse.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# TranscriptEvaluatorConverse: Constructive Discharge of `OWE-18` (`DER-14801`)

Layer: formal distinction and operational specification on the `ProbeAcquisition` (`DER-122`)
carrier. Nothing here is a performed witnessing or empirical claim.

Context (`R4`, Stage 8 Problem 2A, retiring `OWE-18` `transcript_evaluator_converse_terms` as
`DISCHARGED_BY DER-14801` with `holds_on: ["S0_lean_core_host"]`):
1. **Transcript-Computed Closure Representative and Evaluator (`cls`, `closureEval`):**
   Defines `cls : Tr → Nat → Nat` directly by structural recursion on the probe transcript `T`
   (with zero actor parameter and zero choice principle), merging the classes of `u` and `v`
   on every `(u, v, true)` entry and leaving `cls` unchanged on `(u, v, false)`, together with
   `closureEval (T : Tr) : Eval := fun x y => decide (cls T x = cls T y)`.
2. **Equivalence-Closure Characterization (`EqvSame`, `closureEval_eq_true_iff_eqvSame`):**
   Shows `closureEval T x y = true` holds iff `(x, y)` lies in `EqvSame T`, the inductive
   reflexive-symmetric-transitive closure of pairs answered `true` in `T`.
3. **Constructive Converse of `acquires_implies_fixes` (`fixes_implies_closureEval_acquires`,
   `closureEval_acquires_iff_fixes`):**
   - `consistent_factors_cls`: every actor `p` consistent with `T` is constant on `cls T` classes
     (`cls T x = cls T y → p x = p y`).
   - `consistent_cls_of_consistent`: whenever at least one consistent actor `p` exists, `cls T`
     is itself consistent with `T` (`Consistent T (cls T)`).
   - Instantiating `Fixes n T` at `p` and `cls T` yields `Sharp n (closureEval T) p` for all
     `n : Nat`, `T : Tr`, and `p : Nat → Nat`, establishing the exact biconditional
     `(∀ p, Consistent T p → Sharp n (closureEval T) p) ↔ Fixes n T`.
4. **Executable Decidability of Transcript Consistency and `Fixes n T` (`transcriptConsistentBool`,
   `fixesBool`):**
   Characterizes `∃ p, Consistent T p` via `transcriptConsistentBool T = true` and `Fixes n T`
   via `fixesBool n T = true` (every pair `i < j < n` not merged by `cls T` has a `false` entry
   linking their `cls T` components).
5. **Sharp Negative Controls and Finite Censuses (`27` at `n = 3`, `729` at `n = 4`):**
   - `chain_transcript_separates_sameT`: `T_chain = [(0, 1, true), (1, 2, true)]` fixes `n = 3`
     in `2 < 3` probes; `closureEval` is sharp, whereas `sameT` fails at `(0, 2)`.
   - `out_of_range_bridge_breaks_restricted_closure`: `T_bridge = [(0, 2, true), (1, 2, true)]`
     fixes `n = 2` via auxiliary point `2 ≥ n`; `closureEval` is sharp on `0..1`, whereas
     restricting closure to pairs `< n` fails at `(0, 1)`.
   - `two_false_probes_do_not_fix`: `[(0, 1, false), (1, 2, false)]` at `n = 3` fails `Fixes 3`.
   - Exhaustive single-pass partial-transcript censuses: at `n = 3` (`27` transcripts: `24`
     consistent, `3` inconsistent, `14` consistent fixing, `11` where `sameT` suffices, `3`
     requiring transitive closure); at `n = 4` (`729` transcripts: `470` consistent, `259`
     inconsistent, `250` consistent fixing, `250 / 250` acquired by `closureEval`, `129 / 250`
     acquired by `sameT`).

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.TranscriptEvaluatorConverse

open WitnessedDifference.ProbeAcquisition

/-! ## 1. Transcript-Computed Class Representative and Equivalence Closure -/

/-- Structural component-merging representative computed from the transcript `T` alone. -/
def cls : Tr → Nat → Nat
  | [] => fun z => z
  | (u, v, b) :: rest =>
      let c := cls rest
      if b then fun z => if c z = c v then c u else c z
      else c

/-- Transcript-computed closure evaluator returning `"same class"` under `cls T`. -/
def closureEval (T : Tr) : Eval :=
  fun x y => decide (cls T x = cls T y)

/-- Inductive reflexive-symmetric-transitive closure of pairs answered `true` in `T`. -/
inductive EqvSame (T : Tr) : Nat → Nat → Prop where
  | refl (x : Nat) : EqvSame T x x
  | step {u v : Nat} : (u, v, true) ∈ T → EqvSame T u v
  | symm {x y : Nat} : EqvSame T x y → EqvSame T y x
  | trans {x y z : Nat} : EqvSame T x y → EqvSame T y z → EqvSame T x z

theorem eqvSame_mono_cons (e : Nat × Nat × Bool) {T : Tr} {x y : Nat}
    (h : EqvSame T x y) : EqvSame (e :: T) x y := by
  induction h with
  | refl z => exact .refl z
  | step hm => exact .step (List.Mem.tail _ hm)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem cls_congr_cons (e : Nat × Nat × Bool) (rest : Tr) {x y : Nat}
    (h : cls rest x = cls rest y) : cls (e :: rest) x = cls (e :: rest) y := by
  rcases e with ⟨u, v, b⟩
  cases b
  · exact h
  · simp only [cls, ↓reduceIte, h]

theorem cls_merges_head_true (u v : Nat) (rest : Tr) :
    cls ((u, v, true) :: rest) u = cls ((u, v, true) :: rest) v := by
  simp only [cls, ↓reduceIte]
  by_cases huv : cls rest u = cls rest v <;> simp [huv]

theorem cls_merges_mem_true {T : Tr} {u v : Nat} (hm : (u, v, true) ∈ T) :
    cls T u = cls T v := by
  induction T with
  | nil => cases hm
  | cons e rest ih =>
      cases hm with
      | head => exact cls_merges_head_true u v rest
      | tail _ hrest => exact cls_congr_cons e rest (ih hrest)

theorem cls_eq_of_eqvSame {T : Tr} {x y : Nat} (h : EqvSame T x y) :
    cls T x = cls T y := by
  induction h with
  | refl _ => rfl
  | step hm => exact cls_merges_mem_true hm
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem eqvSame_of_cls_eq : ∀ (T : Tr) {x y : Nat}, cls T x = cls T y → EqvSame T x y
  | [], x, y, h => by
      simp only [cls] at h
      rw [h]
      exact .refl y
  | (u, v, false) :: rest, x, y, h => by
      simp only [cls, Bool.false_eq_true, ↓reduceIte] at h
      exact eqvSame_mono_cons (u, v, false) (eqvSame_of_cls_eq rest h)
  | (u, v, true) :: rest, x, y, h => by
      simp only [cls, ↓reduceIte] at h
      have huv : EqvSame ((u, v, true) :: rest) u v := .step (List.Mem.head _)
      by_cases hxv : cls rest x = cls rest v
      · rw [if_pos hxv] at h
        by_cases hyv : cls rest y = cls rest v
        · have hxy : cls rest x = cls rest y := hxv.trans hyv.symm
          exact eqvSame_mono_cons (u, v, true) (eqvSame_of_cls_eq rest hxy)
        · rw [if_neg hyv] at h
          have hxv' := eqvSame_mono_cons (u, v, true) (eqvSame_of_cls_eq rest hxv)
          have huy' := eqvSame_mono_cons (u, v, true) (eqvSame_of_cls_eq rest h)
          exact .trans hxv' (.trans (.symm huv) huy')
      · rw [if_neg hxv] at h
        by_cases hyv : cls rest y = cls rest v
        · rw [if_pos hyv] at h
          have hxu' := eqvSame_mono_cons (u, v, true) (eqvSame_of_cls_eq rest h)
          have hyv' := eqvSame_mono_cons (u, v, true) (eqvSame_of_cls_eq rest hyv)
          exact .trans hxu' (.trans huv (.symm hyv'))
        · rw [if_neg hyv] at h
          exact eqvSame_mono_cons (u, v, true) (eqvSame_of_cls_eq rest h)

/-- `closureEval` computes the exact equivalence closure `EqvSame T` of `true`-answered pairs. -/
theorem closureEval_eq_true_iff_eqvSame (T : Tr) (x y : Nat) :
    closureEval T x y = true ↔ EqvSame T x y := by
  unfold closureEval
  rw [decide_eq_true_eq]
  exact ⟨eqvSame_of_cls_eq T, cls_eq_of_eqvSame⟩

/-! ## 2. Constructive Converse of `acquires_implies_fixes` (`OWE-18` Discharge) -/

/-- Every actor `p` consistent with `T` agrees on every pair identified by `cls T`. -/
theorem consistent_factors_cls : ∀ {T : Tr} {p : Nat → Nat},
    Consistent T p → ∀ {x y : Nat}, cls T x = cls T y → p x = p y
  | [], _, _, _, _, h => by
      simp only [cls] at h
      rw [h]
  | (u, v, false) :: rest, p, hp, x, y, h => by
      simp only [cls, Bool.false_eq_true, ↓reduceIte] at h
      exact consistent_factors_cls (fun e hm => hp e (List.Mem.tail _ hm)) h
  | (u, v, true) :: rest, p, hp, x, y, h => by
      have hrest : Consistent rest p := fun e hm => hp e (List.Mem.tail _ hm)
      have hpuv : p u = p v := of_decide_eq_true (hp (u, v, true) (List.Mem.head _))
      simp only [cls, ↓reduceIte] at h
      by_cases hxv : cls rest x = cls rest v
      · rw [if_pos hxv] at h
        have hpxv : p x = p v := consistent_factors_cls hrest hxv
        by_cases hyv : cls rest y = cls rest v
        · have hpyv : p y = p v := consistent_factors_cls hrest hyv
          exact hpxv.trans hpyv.symm
        · rw [if_neg hyv] at h
          have hpuy : p u = p y := consistent_factors_cls hrest h
          exact hpxv.trans (hpuv.symm.trans hpuy)
      · rw [if_neg hxv] at h
        by_cases hyv : cls rest y = cls rest v
        · rw [if_pos hyv] at h
          have hpxu : p x = p u := consistent_factors_cls hrest h
          have hpyv : p y = p v := consistent_factors_cls hrest hyv
          exact hpxu.trans (hpuv.trans hpyv.symm)
        · rw [if_neg hyv] at h
          exact consistent_factors_cls hrest h

/-- Whenever `T` admits at least one consistent actor `p`, the transcript-computed representative
    `cls T` is itself consistent with `T`. -/
theorem consistent_cls_of_consistent {T : Tr} {p : Nat → Nat} (hp : Consistent T p) :
    Consistent T (cls T) := by
  intro e hm
  rcases e with ⟨u, v, b⟩
  cases b with
  | true =>
      exact decide_eq_true (cls_merges_mem_true hm)
  | false =>
      apply decide_eq_false
      intro hc
      have hpu : p u = p v := consistent_factors_cls hp hc
      have hdec := hp (u, v, false) hm
      rw [decide_eq_true hpu] at hdec
      cases hdec

/-- **Discharge of `OWE-18`:** For every `n : Nat`, every transcript `T : Tr` satisfying `Fixes n T`,
    and every actor `p : Nat → Nat` consistent with `T`, the transcript-computed evaluator
    `closureEval T` is sharp for `p` on `0..n-1`. -/
theorem fixes_implies_closureEval_acquires (n : Nat) (T : Tr) (hfix : Fixes n T) :
    ∀ p : Nat → Nat, Consistent T p → Sharp n (closureEval T) p := by
  intro p hp x hx y hy
  have hcls : Consistent T (cls T) := consistent_cls_of_consistent hp
  unfold closureEval
  rw [decide_eq_true_eq]
  exact (hfix p (cls T) hp hcls x hx y hy).trans Iff.rfl |> Iff.symm

/-- Bidirectional equivalence combining `DER-122` (`acquires_implies_fixes`) and `DER-14801`:
    `closureEval T` acquires every consistent actor on `0..n-1` if and only if `Fixes n T`. -/
theorem closureEval_acquires_iff_fixes (n : Nat) (T : Tr) :
    (∀ p : Nat → Nat, Consistent T p → Sharp n (closureEval T) p) ↔ Fixes n T :=
  ⟨acquires_implies_fixes n T (closureEval T), fixes_implies_closureEval_acquires n T⟩

/-- Existential evaluator equivalence: some evaluator `E` acquires every consistent actor on
    `0..n-1` if and only if `Fixes n T` (witnessed canonically by `closureEval T`). -/
theorem fixes_iff_exists_sharp_eval (n : Nat) (T : Tr) :
    Fixes n T ↔ ∃ E : Eval, ∀ p : Nat → Nat, Consistent T p → Sharp n E p :=
  ⟨fun hf => ⟨closureEval T, fixes_implies_closureEval_acquires n T hf⟩,
   fun ⟨E, hE⟩ => acquires_implies_fixes n T E hE⟩

/-! ## 3. Constructive Boolean Decision Procedures for `Consistent` Inhabitation and `Fixes` -/

/-- Executable check whether `T` admits at least one consistent actor (`Consistent T (cls T)`). -/
def transcriptConsistentBool (T : Tr) : Bool :=
  T.all (fun e => decide (cls T e.1 = cls T e.2.1) == e.2.2)

theorem transcriptConsistentBool_iff_consistent_cls (T : Tr) :
    transcriptConsistentBool T = true ↔ Consistent T (cls T) := by
  unfold transcriptConsistentBool Consistent
  rw [List.all_eq_true]
  constructor
  · intro h e hm
    exact beq_iff_eq.mp (h e hm)
  · intro h e hm
    exact beq_iff_eq.mpr (h e hm)

theorem transcriptConsistentBool_iff_exists_consistent (T : Tr) :
    transcriptConsistentBool T = true ↔ ∃ p : Nat → Nat, Consistent T p := by
  rw [transcriptConsistentBool_iff_consistent_cls]
  exact ⟨fun hc => ⟨cls T, hc⟩, fun ⟨_, hp⟩ => consistent_cls_of_consistent hp⟩

/-- Executable check whether `T` holds a `false`-entry separating the `cls T` classes of `x` and `y`. -/
def apartWitnessedBool (T : Tr) (x y : Nat) : Bool :=
  T.any (fun e =>
    !e.2.2 &&
      ((decide (cls T e.1 = cls T x) && decide (cls T e.2.1 = cls T y)) ||
        (decide (cls T e.1 = cls T y) && decide (cls T e.2.1 = cls T x))))

theorem apartWitnessedBool_separates {T : Tr} {x y : Nat}
    (haw : apartWitnessedBool T x y = true) {p : Nat → Nat} (hp : Consistent T p) :
    p x ≠ p y := by
  unfold apartWitnessedBool at haw
  rw [List.any_eq_true] at haw
  obtain ⟨⟨u, v, b⟩, hm, hcond⟩ := haw
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨hb, hmatch⟩ := hcond
  subst hb
  have hpuv : p u ≠ p v := by
    intro heq
    have hd := hp (u, v, false) hm
    rw [decide_eq_true heq] at hd
    cases hd
  rcases hmatch with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
  · have h1 := consistent_factors_cls hp hux
    have h2 := consistent_factors_cls hp hvy
    intro hpxy
    exact hpuv (h1.trans (hpxy.trans h2.symm))
  · have h1 := consistent_factors_cls hp huy
    have h2 := consistent_factors_cls hp hvx
    intro hpxy
    exact hpuv (h1.trans (hpxy.symm.trans h2.symm))

/-- Actor obtained from `cls T` by merging the `cls T`-class of `y` into the `cls T`-class of `x`. -/
def mergeCls (T : Tr) (x y : Nat) (z : Nat) : Nat :=
  if cls T z = cls T y then cls T x else cls T z

theorem mergeCls_consistent {T : Tr} {x y : Nat}
    (hcons : Consistent T (cls T)) (hnaw : apartWitnessedBool T x y = false) :
    Consistent T (mergeCls T x y) := by
  intro e hm
  rcases e with ⟨u, v, b⟩
  cases b with
  | true =>
      have hcuv : cls T u = cls T v := cls_merges_mem_true hm
      apply decide_eq_true
      unfold mergeCls
      rw [hcuv]
  | false =>
      have hcne : cls T u ≠ cls T v := by
        intro heq
        have hd := hcons (u, v, false) hm
        rw [decide_eq_true heq] at hd
        cases hd
      have hnotPair :
          ¬ ((cls T u = cls T x ∧ cls T v = cls T y) ∨
            (cls T u = cls T y ∧ cls T v = cls T x)) := by
        intro hpair
        have haw : apartWitnessedBool T x y = true := by
          unfold apartWitnessedBool
          rw [List.any_eq_true]
          refine ⟨(u, v, false), hm, ?_⟩
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        rw [haw] at hnaw
        cases hnaw
      apply decide_eq_false
      unfold mergeCls
      by_cases huy : cls T u = cls T y
      · rw [if_pos huy]
        by_cases hvy : cls T v = cls T y
        · exact absurd (huy.trans hvy.symm) hcne
        · rw [if_neg hvy]
          intro hxv
          exact hnotPair (Or.inr ⟨huy, hxv.symm⟩)
      · rw [if_neg huy]
        by_cases hvy : cls T v = cls T y
        · rw [if_pos hvy]
          intro hux
          exact hnotPair (Or.inl ⟨hux, hvy⟩)
        · rw [if_neg hvy]
          exact hcne

/-- Polynomial-time executable decision procedure for `Fixes n T` computed from `T` alone. -/
def fixesBool (n : Nat) (T : Tr) : Bool :=
  !transcriptConsistentBool T ||
    (allPairs n).all (fun pr => closureEval T pr.1 pr.2 || apartWitnessedBool T pr.1 pr.2)

theorem fixesBool_iff_fixes (n : Nat) (T : Tr) :
    fixesBool n T = true ↔ Fixes n T := by
  unfold fixesBool
  by_cases htc : transcriptConsistentBool T = true
  · simp only [htc, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true]
    have hcons : Consistent T (cls T) := (transcriptConsistentBool_iff_consistent_cls T).mp htc
    constructor
    · intro hall p p' hp hp' x hx y hy
      by_cases hxy : x = y
      · subst hxy; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · cases Nat.lt_or_gt_of_ne hxy with
        | inl hlt =>
            have hmem : (x, y) ∈ allPairs n := (mem_allPairs x y n).mpr ⟨hlt, hy⟩
            rcases hall (x, y) hmem with hsame | hapart
            · unfold closureEval at hsame
              have hc : cls T x = cls T y := of_decide_eq_true hsame
              have hp1 := consistent_factors_cls hp hc
              have hp2 := consistent_factors_cls hp' hc
              exact ⟨fun _ => hp2, fun _ => hp1⟩
            · have hp1 := apartWitnessedBool_separates hapart hp
              have hp2 := apartWitnessedBool_separates hapart hp'
              exact ⟨fun e => absurd e hp1, fun e => absurd e hp2⟩
        | inr hgt =>
            have hmem : (y, x) ∈ allPairs n := (mem_allPairs y x n).mpr ⟨hgt, hx⟩
            rcases hall (y, x) hmem with hsame | hapart
            · unfold closureEval at hsame
              have hc : cls T x = cls T y := (of_decide_eq_true hsame).symm
              have hp1 := consistent_factors_cls hp hc
              have hp2 := consistent_factors_cls hp' hc
              exact ⟨fun _ => hp2, fun _ => hp1⟩
            · have hp1 := apartWitnessedBool_separates hapart hp
              have hp2 := apartWitnessedBool_separates hapart hp'
              exact ⟨fun e => absurd e.symm hp1, fun e => absurd e.symm hp2⟩
    · intro hfix pr hmem
      rcases pr with ⟨x, y⟩
      obtain ⟨hlt, hy⟩ := (mem_allPairs x y n).mp hmem
      have hx : x < n := Nat.lt_trans hlt hy
      cases hce : closureEval T x y with
      | true => exact Or.inl rfl
      | false =>
          cases haw : apartWitnessedBool T x y with
          | true => exact Or.inr rfl
          | false =>
              exfalso
              have hne : cls T x ≠ cls T y := by
                intro heq
                unfold closureEval at hce
                rw [decide_eq_true heq] at hce
                cases hce
              have hmcons : Consistent T (mergeCls T x y) := mergeCls_consistent hcons haw
              have hmEq : mergeCls T x y x = mergeCls T x y y := by
                unfold mergeCls
                rw [if_neg hne, if_pos rfl]
              have hsame := (hfix (cls T) (mergeCls T x y) hcons hmcons x hx y hy).mpr hmEq
              exact hne hsame
  · have htcFalse : transcriptConsistentBool T = false := Bool.eq_false_iff.mpr htc
    simp only [htcFalse, Bool.not_false, Bool.true_or, true_iff]
    intro p _ hp
    exfalso
    have hex : transcriptConsistentBool T = true :=
      (transcriptConsistentBool_iff_exists_consistent T).mpr ⟨p, hp⟩
    exact htc hex

/-! ## 4. Negative Controls Separating `sameT`, Restricted `< n` Closure, and Unfixed Transcripts -/

/-- Evaluator that filters `T` down to entries strictly inside `0..n-1` before taking closure. -/
def restrictedClosureEval (n : Nat) (T : Tr) : Eval :=
  closureEval (T.filter (fun e => decide (e.1 < n ∧ e.2.1 < n)))

/-- Transitive chain `[(0, 1, true), (1, 2, true)]` on `n = 3` (`2 < 3` probes):
    `Fixes 3` holds and `closureEval` is sharp on `fun _ => 0`, whereas `sameT` fails at `(0, 2)`. -/
def chainTranscript3 : Tr := [(0, 1, true), (1, 2, true)]

theorem chain_transcript_separates_sameT :
    fixesBool 3 chainTranscript3 = true ∧
    Fixes 3 chainTranscript3 ∧
    Sharp 3 (closureEval chainTranscript3) (fun _ => 0) ∧
    sameT chainTranscript3 0 2 = false ∧
    ¬ Sharp 3 (sameT chainTranscript3) (fun _ => 0) := by
  refine ⟨by decide, (fixesBool_iff_fixes 3 chainTranscript3).mp (by decide), by decide,
    by decide, ?_⟩
  intro hsh
  have h := (hsh 0 (by decide) 2 (by decide)).mpr rfl
  revert h
  decide

/-- Out-of-range bridge `[(0, 2, true), (1, 2, true)]` at `n = 2`:
    `Fixes 2` holds via point `2 ≥ n` and `closureEval` is sharp on `0..1`, whereas restricting
    closure to `< n` drops both entries and fails sharpness on `fun _ => 0`. -/
def bridgeTranscript2 : Tr := [(0, 2, true), (1, 2, true)]

theorem out_of_range_bridge_breaks_restricted_closure :
    fixesBool 2 bridgeTranscript2 = true ∧
    Fixes 2 bridgeTranscript2 ∧
    Sharp 2 (closureEval bridgeTranscript2) (fun _ => 0) ∧
    restrictedClosureEval 2 bridgeTranscript2 0 1 = false ∧
    ¬ Sharp 2 (restrictedClosureEval 2 bridgeTranscript2) (fun _ => 0) := by
  refine ⟨by decide, (fixesBool_iff_fixes 2 bridgeTranscript2).mp (by decide), by decide,
    by decide, ?_⟩
  intro hsh
  have h := (hsh 0 (by decide) 1 (by decide)).mpr rfl
  revert h
  decide

instance decConsistent (T : Tr) (p : Nat → Nat) : Decidable (Consistent T p) := by
  unfold Consistent
  infer_instance

/-- Two `false` answers `[(0, 1, false), (1, 2, false)]` on `n = 3` do not force `0` and `2` equal:
    `fixesBool 3 = false`, `¬ Fixes 3`, and no evaluator is sharp for both `id` and `mergeAct 0 2`. -/
def twoFalseTranscript3 : Tr := [(0, 1, false), (1, 2, false)]

theorem two_false_probes_do_not_fix :
    fixesBool 3 twoFalseTranscript3 = false ∧
    ¬ Fixes 3 twoFalseTranscript3 ∧
    Consistent twoFalseTranscript3 (fun z => z) ∧
    Consistent twoFalseTranscript3 (mergeAct 0 2) ∧
    ∀ E : Eval, ¬ (Sharp 3 E (fun z => z) ∧ Sharp 3 E (mergeAct 0 2)) := by
  refine ⟨by decide, ?_, by decide, by decide, ?_⟩
  · intro hf
    have hb := (fixesBool_iff_fixes 3 twoFalseTranscript3).mpr hf
    revert hb
    decide
  · intro E ⟨h1, h2⟩
    have he1 : E 0 2 = true ↔ (0 : Nat) = 2 := h1 0 (by decide) 2 (by decide)
    have he2 : E 0 2 = true ↔ mergeAct 0 2 0 = mergeAct 0 2 2 := h2 0 (by decide) 2 (by decide)
    have hm02 : mergeAct 0 2 0 = mergeAct 0 2 2 := merge_merges (by decide)
    exact absurd (he1.mp (he2.mpr hm02)) (by decide)

/-! ## 5. Exhaustive Partial-Transcript Censuses (`n = 3`: `27`, `n = 4`: `729`, and `20` 3-Link Subsets) -/

/-- Executable Boolean sharpness check on `0..n-1`. -/
def sharpBool (n : Nat) (E : Eval) (p : Nat → Nat) : Bool :=
  (List.range n).all (fun x => (List.range n).all (fun y => E x y == decide (p x = p y)))

theorem sharpBool_iff_sharp (n : Nat) (E : Eval) (p : Nat → Nat) :
    sharpBool n E p = true ↔ Sharp n E p := by
  unfold sharpBool Sharp
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h x hx y hy
    rw [h x hx y hy, decide_eq_true_eq]
  · intro h x hx y hy
    cases hE : E x y with
    | true =>
        have hp : p x = p y := (h x hx y hy).mp hE
        exact (decide_eq_true hp).symm
    | false =>
        apply (decide_eq_false ?_).symm
        intro hp
        have ht : E x y = true := (h x hx y hy).mpr hp
        rw [hE] at ht
        cases ht

/-- Decode base-3 code `c < 3^m` over `pairs : List (Nat × Nat)`:
    digit `0` = unasked, digit `1` = asked `true`, digit `2` = asked `false`. -/
def decodePartialTranscript : List (Nat × Nat) → Nat → Tr
  | [], _ => []
  | pr :: rest, code =>
      let tail := decodePartialTranscript rest (code / 3)
      match code % 3 with
      | 1 => (pr.1, pr.2, true) :: tail
      | 2 => (pr.1, pr.2, false) :: tail
      | _ => tail

/-- Single-code tally step updating `(tot, cons, incons, cfix, csharp, ssharp)`. -/
def stepTranscriptCode (n : Nat) (pairs : List (Nat × Nat)) (code : Nat)
    (acc : Nat × Nat × Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let (tot, cons, incons, cfix, csharp, ssharp) := acc
  let T := decodePartialTranscript pairs code
  let isCons := transcriptConsistentBool T
  let isFix := fixesBool n T
  let cons' := if isCons then cons + 1 else cons
  let incons' := if isCons then incons else incons + 1
  let cfix' := if isCons && isFix then cfix + 1 else cfix
  let csharp' :=
    if isCons && isFix && sharpBool n (closureEval T) (cls T) then csharp + 1 else csharp
  let ssharp' :=
    if isCons && isFix && sharpBool n (sameT T) (cls T) then ssharp + 1 else ssharp
  (tot + 1, cons', incons', cfix', csharp', ssharp')

/-- Two-level `chunk × blocks` loop keeping recursion depth at `≤ 27` for `729 = 27 × 27`. -/
def partialTranscriptInner (n : Nat) (pairs : List (Nat × Nat)) :
    Nat → Nat → (Nat × Nat × Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat × Nat × Nat)
  | 0, _, acc => acc
  | k + 1, code, acc =>
      partialTranscriptInner n pairs k (code + 1) (stepTranscriptCode n pairs code acc)

def partialTranscriptOuter (n : Nat) (pairs : List (Nat × Nat)) (chunk : Nat) :
    Nat → Nat → (Nat × Nat × Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat × Nat × Nat)
  | 0, _, acc => acc
  | b + 1, base, acc =>
      let acc' := partialTranscriptInner n pairs chunk base acc
      partialTranscriptOuter n pairs chunk b (base + chunk) acc'

/-- Summary tuple `(total, consistent, inconsistent, consistentFixing, closureSharpOnCls, sameTSharpOnCls)`. -/
def partialTranscriptCensus3 : Nat × Nat × Nat × Nat × Nat × Nat :=
  partialTranscriptInner 3 (allPairs 3) 27 0 (0, 0, 0, 0, 0, 0)

def partialTranscriptCensus4 : Nat × Nat × Nat × Nat × Nat × Nat :=
  partialTranscriptOuter 4 (allPairs 4) 27 27 0 (0, 0, 0, 0, 0, 0)

/-- Detailed `n = 3` (`27`-transcript) `swarm3` split `(totalFixingIncludingVacuous, rawSameTNontransitive)`:
    `17` satisfy `fixesBool 3` (`14` consistent + `3` vacuous inconsistent), and raw `sameT`
    differs from `closureEval` on `6` transcripts (`3` consistent 2-link chains + `3` inconsistent
    triangles). -/
def n3VacuousAndSameTDiffCensus : Nat × Nat :=
  let pairs := allPairs 3
  (List.range 27).foldl (fun (allFix, diffSameT) code =>
    let T := decodePartialTranscript pairs code
    let af := if fixesBool 3 T then allFix + 1 else allFix
    let hasDiff := (List.range 3).any (fun x =>
      (List.range 3).any (fun y => sameT T x y != closureEval T x y))
    let ds := if hasDiff then diffSameT + 1 else diffSameT
    (af, ds)) (0, 0)

/-- Count of `3`-link positive (`true`-only) subsets of `allPairs 4` (`C(6, 3) = 20`):
    `16` spanning trees (`fixesBool 4 T = true`) and `4` triangles (`fixesBool 4 T = false`). -/
def positiveThreeLinkSubsets4 : Nat × Nat × Nat :=
  let pairs := allPairs 4
  (List.range 64).foldl (fun (tot3, trees, nonTrees) mask =>
    let chosen := (List.range 6).filterMap (fun idx =>
      if (mask / (2 ^ idx)) % 2 == 1 then
        match pairs.drop idx with
        | pr :: _ => some (pr.1, pr.2, true)
        | [] => none
      else none)
    if chosen.length == 3 then
      if fixesBool 4 chosen then (tot3 + 1, trees + 1, nonTrees)
      else (tot3 + 1, trees, nonTrees + 1)
    else (tot3, trees, nonTrees)) (0, 0, 0)

/-- Exhaustive censuses matching `swarm3` verification:
    - `n = 3` (`27` partial transcripts): `24` consistent, `3` inconsistent, `14` consistent fixing
      (`17` total fixing with `3` vacuous), `14 / 14` acquired by `closureEval`, `11 / 14` acquired
      by `sameT`, and `6 / 27` raw `sameT` nontransitive transcripts.
    - `n = 4` (`729` partial transcripts): `470` consistent, `259` inconsistent, `250` consistent
      fixing, `250 / 250` acquired by `closureEval`, `129 / 250` acquired by `sameT`, and `16 / 20`
      spanning trees among `3`-link positive transcripts. -/
theorem partialTranscript_censuses_n3_and_n4 :
    partialTranscriptCensus3 = (27, 24, 3, 14, 14, 11) ∧
    n3VacuousAndSameTDiffCensus = (17, 6) ∧
    partialTranscriptCensus4 = (729, 470, 259, 250, 250, 129) ∧
    positiveThreeLinkSubsets4 = (20, 16, 4) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end WitnessedDifference.TranscriptEvaluatorConverse
