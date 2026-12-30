import Aleph.«0.1.4.0.0.SeparationProgress»
import InternalMetatheory

/-!
# Regime4 admission acyclicity and instance retention

Source: 19L57G1 at revision 217130a, three units merged into one slice:
* `research/g012_typed_translation/lean/NativeAdmission.lean`
  (`step_identity_or_weight_increases`, `trace_cycle_is_identity`,
  `no_roundtrip_commuting_trace_cycle`);
* `research/native_bridge/lean/ResearchNativeBridge/Admission.lean`
  (`stepE_keep_or_grow`, `admission_cycle`);
* `research/local_reuse/lean/LocalReuse.lean`
  (`replayE_retains_instance`, `no_admission_reversal`).

Layer: structural obstruction. The module states that the Omega admission
kernel `applyItem4` / `applyDelta4` on `Regime4` has no nontrivial cycle and
never removes an instance, and carries the operational consequences (no
reversal from the left-instance state to the right-instance state, no
left-invertible encoding of a two-cycle into accepted traces).

Carrier difference (this is a three-move analogue, not a port). The legacy
sealed `Regime` (19L57G1 `lean4/Derivation/Basic.lean`) carries a uniform-rule
store `rules`, and the legacy `Event` type has six kinds (`supply`,
`admitDatum`, `admitForm`, `admitInst`, `admitRuleAll`, `impose`). Omega's `Item4` has only `newDatum`, `newForm` and `newInst`,
and `Regime4` has no rule field. The keep branch of the dichotomy therefore
comes only from re-admitting a present instance (`insertNew4` is idempotent),
not from supply events. The weight is Omega's `regime4Measure` from
`InternalMetatheory`, which also counts `reqs`; no item changes `reqs`.

Admissions used: `S0_lean_core_host` (Lean 4 core, `decide` kernel
evaluation, `propext` and `Quot.sound`) and `M3_step_history_dynamics`
(the step/history semantics of `applyItem4` and `applyDelta4` as given in
`MinimalSeparation`). No other admission is used. No minimum is claimed.
-/
set_option autoImplicit false

namespace OmegaCodex.AdmissionAcyclicity

open OmegaCodex.MinimalSeparation
open OmegaCodex.InternalMetatheory

/-! ## Section 1: Single-item keep-or-grow dichotomy -/

/-- One accepted item either returns the regime unchanged or strictly raises
`regime4Measure`. -/
theorem applyItem4_keep_or_grow (r s : Regime4) (it : Item4)
    (h : applyItem4 r it = some s) :
    s = r ∨ regime4Measure r < regime4Measure s := by
  cases it with
  | newDatum =>
      simp only [applyItem4, Option.some.injEq] at h
      subst h
      exact Or.inr (regime4Measure_newDatum_lt r)
  | newForm a =>
      simp only [applyItem4] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact Or.inr (regime4Measure_newForm_lt r a)
      · cases h
  | newInst f args =>
      simp only [applyItem4] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        unfold insertNew4
        by_cases hm : (f, args) ∈ r.insts
        · left
          rw [if_pos hm]
        · right
          rw [if_neg hm]
          simp only [regime4Measure, List.length_append, List.length_singleton]
          omega
      · cases h

/-! ## Section 2: Replay keep-or-grow and cycle collapse -/

/-- An accepted item sequence either returns the regime unchanged or strictly
raises `regime4Measure`. -/
theorem applyDelta4_keep_or_grow (δ : List Item4) (r s : Regime4)
    (h : applyDelta4 r δ = some s) :
    s = r ∨ regime4Measure r < regime4Measure s := by
  induction δ generalizing r with
  | nil =>
      left
      simp only [applyDelta4, List.foldlM, pure, Option.some.injEq] at h
      exact h.symm
  | cons it rest ih =>
      unfold applyDelta4 at h
      simp only [List.foldlM] at h
      cases hstep : applyItem4 r it with
      | none => simp [hstep] at h
      | some t =>
          simp only [hstep, Option.bind_eq_bind, Option.bind_some] at h
          rcases applyItem4_keep_or_grow r t it hstep with ht | ht
          · subst ht
            exact ih t h
          · rcases ih t h with hs | hs
            · subst hs
              exact Or.inr ht
            · exact Or.inr (Nat.lt_trans ht hs)

/-- Accepted traces `r → s` and `s → r` force `s = r`: the admission kernel has
no cycle through two distinct `Regime4` states. -/
theorem applyDelta4_cycle_eq (forward backward : List Item4) (r s : Regime4)
    (hf : applyDelta4 r forward = some s) (hb : applyDelta4 s backward = some r) :
    s = r := by
  rcases applyDelta4_keep_or_grow forward r s hf with he | hi
  · exact he
  rcases applyDelta4_keep_or_grow backward s r hb with he | hj
  · exact he.symm
  exact absurd (Nat.lt_trans hi hj) (Nat.lt_irrefl _)

/-- A trace that returns to its start passes only through its start: every
accepted prefix of a returning trace ends at `r`. -/
theorem applyDelta4_return_prefix_fixed (δ : List Item4) (r : Regime4)
    (h : applyDelta4 r δ = some r) (n : Nat) :
    applyDelta4 r (δ.take n) = some r := by
  have hsplit : applyDelta4 r δ =
      (applyDelta4 r (δ.take n)).bind (fun t => applyDelta4 t (δ.drop n)) := by
    conv => lhs; rw [← List.take_append_drop n δ]
    unfold applyDelta4
    rw [List.foldlM_append]
    rfl
  rw [hsplit] at h
  cases hp : applyDelta4 r (δ.take n) with
  | none => simp [hp] at h
  | some t =>
      simp only [hp, Option.bind_some] at h
      rw [applyDelta4_cycle_eq (δ.take n) (δ.drop n) r t hp h]

/-! ## Section 3: Strict-step no-return through `strict_measure_no_return` -/

/-- A proper admission step: one accepted item that changes the regime. -/
def ProperStep4 (r s : Regime4) : Prop :=
  ∃ it : Item4, applyItem4 r it = some s ∧ s ≠ r

theorem properStep4_measure_lt (r s : Regime4) (h : ProperStep4 r s) :
    regime4Measure r < regime4Measure s := by
  obtain ⟨it, hit, hne⟩ := h
  rcases applyItem4_keep_or_grow r s it hit with he | hl
  · exact absurd he hne
  · exact hl

/-- No non-empty chain of proper admission steps returns to its start. -/
theorem properStep4_no_return (r : Regime4) : ¬ PlusStep ProperStep4 r r :=
  strict_measure_no_return ProperStep4 regime4Measure properStep4_measure_lt r

/-! ## Section 4: Instance retention and no admission reversal -/

theorem applyItem4_retains_instance (r s : Regime4) (it : Item4) (i : Inst4)
    (h : applyItem4 r it = some s) (hi : i ∈ r.insts) : i ∈ s.insts := by
  cases it with
  | newDatum =>
      simp only [applyItem4, Option.some.injEq] at h
      subst h
      exact hi
  | newForm a =>
      simp only [applyItem4] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact hi
      · cases h
  | newInst f args =>
      simp only [applyItem4] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact (mem_insertNew4_iff r.insts (f, args) i).mpr (Or.inl hi)
      · cases h

/-- No accepted item sequence removes an instance. -/
theorem applyDelta4_retains_instance (δ : List Item4) (r s : Regime4) (i : Inst4)
    (h : applyDelta4 r δ = some s) (hi : i ∈ r.insts) : i ∈ s.insts := by
  induction δ generalizing r with
  | nil =>
      simp only [applyDelta4, List.foldlM, pure, Option.some.injEq] at h
      subst h
      exact hi
  | cons it rest ih =>
      unfold applyDelta4 at h
      simp only [List.foldlM] at h
      cases hstep : applyItem4 r it with
      | none => simp [hstep] at h
      | some t =>
          simp only [hstep, Option.bind_eq_bind, Option.bind_some] at h
          exact ih t h (applyItem4_retains_instance r t it i hstep hi)

/-- No item sequence maps the left-instance two-datum state `U0_4` to the
right-instance state `U1_4`. -/
theorem no_admission_reversal4 :
    ¬ ∃ δ : List Item4, applyDelta4 U0_4 δ = some U1_4 := by
  rintro ⟨δ, h⟩
  have hkeep := applyDelta4_retains_instance δ U0_4 U1_4 (0, [0]) h (by decide)
  have hnot : (0, [0]) ∉ U1_4.insts := by decide
  exact hnot hkeep

/-! ## Section 5: No encoded two-cycle -/

/-- No left-invertible encoding `encode : α → Regime4` carries a two-cycle
`a → b → a` between distinct points into accepted traces. -/
theorem no_encoded_two_cycle {α : Type} (encode : α → Regime4) (decode : Regime4 → α)
    (roundtrip : ∀ x, decode (encode x) = x) (a b : α) (hab : a ≠ b)
    (forward backward : List Item4)
    (hf : applyDelta4 (encode a) forward = some (encode b))
    (hb : applyDelta4 (encode b) backward = some (encode a)) : False := by
  have he := applyDelta4_cycle_eq forward backward (encode a) (encode b) hf hb
  have hd := congrArg decode he
  rw [roundtrip, roundtrip] at hd
  exact hab hd.symm

/-! ## Section 6: Negative fixture, the keep branch is inhabited -/

/-- Re-admitting a present, well-typed instance is the identity, so the
strict-growth branch alone does not cover every accepted item. -/
theorem newInst_present_identity (r : Regime4) (f : Nat) (args : List Nat)
    (hf : f < r.forms.length) (hlen : args.length = r.forms.getD f 0)
    (hargs : ∀ x ∈ args, x < r.data) (hmem : (f, args) ∈ r.insts) :
    applyItem4 r (.newInst f args) = some r := by
  simp only [applyItem4]
  rw [if_pos ⟨hf, hlen, hargs⟩]
  unfold insertNew4
  rw [if_pos hmem]

/-- Concrete fixture on `U0_4`: repeating the present instance `(0, [0])` is
accepted and returns `U0_4` itself, while the fresh instance `(0, [1])` is
appended. -/
theorem repeated_newInst_fixture :
    applyItem4 U0_4 (.newInst 0 [0]) = some U0_4 ∧
    applyDelta4 U0_4 [.newInst 0 [0], .newInst 0 [0]] = some U0_4 ∧
    applyItem4 U0_4 (.newInst 0 [1]) =
      some ⟨2, [1], [(0, [0]), (0, [1])], [(0, 1)]⟩ := by
  decide

end OmegaCodex.AdmissionAcyclicity
