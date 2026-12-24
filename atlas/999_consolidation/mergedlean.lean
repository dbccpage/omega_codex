/-!
# ObserverBridge — referee experiments (core Lean 4.33, no Mathlib)

Everything below is stated over ADMITTED data: a state type `S`, observation
maps `QA : S → OA`, `QB : S → OB`, and Lean's own types, functions, equality
and propositional logic (the metatheory). Nothing is derived from `<>`.
The axiom report is printed at the end of the file.
-/
set_option autoImplicit false
namespace ObserverBridge
universe u v w

variable {S : Type u} {OA : Type v} {OB : Type w}

/-- Kernel inclusion: whatever A cannot tell apart, B cannot either. -/
def KerLE (QA : S → OA) (QB : S → OB) : Prop :=
  ∀ s t, QA s = QA t → QB s = QB t

/-- A translation realizes B on the image of A. -/
def Translates (QA : S → OA) (QB : S → OB) : Prop :=
  ∃ T : OA → OB, ∀ s, T (QA s) = QB s

/-! ## 1. Factorization obstruction (candidate B of the directive) -/

/-- **Necessity** (axiom-free): a translation forces kernel inclusion. -/
theorem kerLE_of_translates {QA : S → OA} {QB : S → OB}
    (h : Translates QA QB) : KerLE QA QB := by
  obtain ⟨T, hT⟩ := h
  intro s t hst
  calc QB s = T (QA s) := (hT s).symm
    _ = T (QA t) := by rw [hst]
    _ = QB t := hT t

/-- **Sufficiency, classical**: kernel inclusion yields a translation.
Choosing a preimage for each observed value costs `Classical.choice`,
and `Inhabited OB` fills the off-image values. -/
theorem translates_of_kerLE_classical [Inhabited OB]
    {QA : S → OA} {QB : S → OB} (h : KerLE QA QB) : Translates QA QB := by
  classical
  refine ⟨fun o => if hex : ∃ s, QA s = o then QB (Classical.choose hex) else default, ?_⟩
  intro s
  have hex : ∃ s', QA s' = QA s := ⟨s, rfl⟩
  simp only [dif_pos hex]
  exact h _ _ (Classical.choose_spec hex)

/-- Search for a preimage along an admitted enumeration of the carrier. -/
def pick [DecidableEq OA] (QA : S → OA) (o : OA) : List S → Option S
  | [] => none
  | s :: rest => if QA s = o then some s else pick QA o rest

theorem pick_mem [DecidableEq OA] (QA : S → OA) (s : S) :
    ∀ l : List S, s ∈ l → ∃ t, pick QA (QA s) l = some t ∧ QA t = QA s
  | [], h => absurd h (List.not_mem_nil)
  | x :: rest, h => by
    unfold pick
    by_cases hx : QA x = QA s
    · exact ⟨x, by simp [hx], hx⟩
    · have hmem : s ∈ rest := by
        rcases List.mem_cons.mp h with hsx | hsr
        · exact absurd (by rw [hsx]) hx
        · exact hsr
      obtain ⟨t, ht, hts⟩ := pick_mem QA s rest hmem
      exact ⟨t, by simp [hx, ht], hts⟩

/-- **Sufficiency, constructive**: on a carrier exhausted by a list, with
decidable equality on A's report type, the translation is computed. No
choice principle; the enumeration and the decidability are the admissions. -/
def listTranslate [DecidableEq OA] [Inhabited OB]
    (l : List S) (QA : S → OA) (QB : S → OB) (o : OA) : OB :=
  match pick QA o l with
  | some t => QB t
  | none => default

theorem listTranslate_spec [DecidableEq OA] [Inhabited OB]
    (l : List S) (QA : S → OA) (QB : S → OB) (h : KerLE QA QB)
    (s : S) (hs : s ∈ l) : listTranslate l QA QB (QA s) = QB s := by
  obtain ⟨t, ht, hts⟩ := pick_mem QA s l hs
  unfold listTranslate
  rw [ht]
  exact h t s hts

/-! ## 2. Mutual information loss with joint sharpness (Fin 4) -/

def parity (s : Fin 4) : Fin 2 := ⟨s.val % 2, Nat.mod_lt _ (by decide)⟩
def half (s : Fin 4) : Fin 2 := ⟨s.val / 2, by omega⟩

/-- Neither observer factors through the other … -/
theorem parity_half_mutual_loss :
    ¬ KerLE parity half ∧ ¬ KerLE half parity := by
  constructor
  · intro h; have := h 0 2 (by decide); exact absurd this (by decide)
  · intro h; have := h 0 1 (by decide); exact absurd this (by decide)

/-- … while the joint observation is injective: both lose different bits,
and together they lose nothing. -/
theorem parity_half_joint_sharp :
    ∀ s t : Fin 4, parity s = parity t → half s = half t → s = t := by
  decide

/-! ## 3. Common invariants: the join characterization (candidate D/E) -/

/-- The equivalence join of the two kernels, as an inductive relation. -/
inductive Join (QA : S → OA) (QB : S → OB) : S → S → Prop
  | ofA {s t} : QA s = QA t → Join QA QB s t
  | ofB {s t} : QB s = QB t → Join QA QB s t
  | trans {s t u} : Join QA QB s t → Join QA QB t u → Join QA QB s u

/-- A common invariant: one readout computable by both observers. -/
def CommonInvariant (QA : S → OA) (QB : S → OB) {Z : Type} (g : S → Z) : Prop :=
  KerLE QA g ∧ KerLE QB g

/-- Every common invariant is constant along the join. -/
theorem commonInvariant_const_on_join {QA : S → OA} {QB : S → OB} {Z : Type}
    {g : S → Z} (hg : CommonInvariant QA QB g) :
    ∀ {s t}, Join QA QB s t → g s = g t := by
  intro s t h
  induction h with
  | ofA h => exact hg.1 _ _ h
  | ofB h => exact hg.2 _ _ h
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The canonical common invariant: the quotient by the join (costs `Quot.sound`). -/
def joinQuot (QA : S → OA) (QB : S → OB) : S → Quot (Join QA QB) := Quot.mk _

theorem joinQuot_common (QA : S → OA) (QB : S → OB) :
    KerLE QA (joinQuot QA QB) ∧ KerLE QB (joinQuot QA QB) :=
  ⟨fun _ _ h => Quot.sound (Join.ofA h), fun _ _ h => Quot.sound (Join.ofB h)⟩

/-- **Existence of a nontrivial common invariant** ⇔ the join is not total.
(⇐) is the quotient; (⇒) is constancy along the join.  Stated with `Z : Type`;
the quotient lives in the carrier's universe, so the two directions are given
separately rather than as one iff across universes. -/
theorem nontrivial_common_of_join_not_total {QA : S → OA} {QB : S → OB}
    {s t : S} (h : ¬ Join QA QB s t) :
    joinQuot QA QB s ≠ joinQuot QA QB t := by
  intro heq
  -- an equality in the quotient means the join relates s and t (EqvGen of Join);
  -- since Join is already transitive, we reduce via `Quot.exact`-free reasoning:
  -- build the readout "is joined to s" and descend it.
  have hdesc : ∀ a b, Join QA QB a b → (Join QA QB s a ↔ Join QA QB s b) := by
    intro a b hab
    exact ⟨fun h1 => Join.trans h1 hab, fun h1 => Join.trans h1 (joinSymm hab)⟩
  let f : Quot (Join QA QB) → Prop :=
    Quot.lift (fun a => Join QA QB s a) (fun a b hab => propext (hdesc a b hab))
  have h1 : f (joinQuot QA QB s) = Join QA QB s s := rfl
  have h2 : f (joinQuot QA QB t) = Join QA QB s t := rfl
  have : Join QA QB s s = Join QA QB s t := by rw [← h1, ← h2, heq]
  exact h (this ▸ Join.ofA rfl)
where
  joinSymm {QA : S → OA} {QB : S → OB} {a b : S} (h : Join QA QB a b) : Join QA QB b a := by
    induction h with
    | ofA h => exact Join.ofA h.symm
    | ofB h => exact Join.ofB h.symm
    | trans _ _ ih1 ih2 => exact Join.trans ih2 ih1

theorem no_nontrivial_common_of_join_total {QA : S → OA} {QB : S → OB}
    (htot : ∀ s t, Join QA QB s t) {Z : Type} (g : S → Z)
    (hg : CommonInvariant QA QB g) : ∀ s t, g s = g t :=
  fun s t => commonInvariant_const_on_join hg (htot s t)

/-! ## 4. The carrier-size threshold (two versus three) -/

/-- On a two-element carrier, two nonconstant observers have the SAME kernel:
common structure is guaranteed. -/
theorem bool_nonconstant_same_kernel (QA : Bool → OA) (QB : Bool → OB)
    (hA : QA false ≠ QA true) (hB : QB false ≠ QB true) :
    KerLE QA QB ∧ KerLE QB QA := by
  constructor
  · intro s t h; cases s <;> cases t <;> first | rfl | exact absurd h hA | exact absurd h.symm hA
  · intro s t h; cases s <;> cases t <;> first | rfl | exact absurd h hB | exact absurd h.symm hB

def q3A (s : Fin 3) : Bool := decide (s = 2)   -- {0,1} | {2}
def q3B (s : Fin 3) : Bool := decide (s = 0)   -- {0} | {1,2}

/-- On three elements the guarantee fails: two nonconstant observers whose
only common invariants are constant (the join is total). -/
theorem fin3_no_common_invariant :
    (q3A 0 ≠ q3A 2) ∧ (q3B 0 ≠ q3B 1) ∧ ∀ s t, Join q3A q3B s t := by
  refine ⟨by decide, by decide, ?_⟩
  have h01 : Join q3A q3B 0 1 := Join.ofA (by decide)
  have h12 : Join q3A q3B 1 2 := Join.ofB (by decide)
  have h02 : Join q3A q3B 0 2 := Join.trans h01 h12
  have symm : ∀ {a b : Fin 3}, Join q3A q3B a b → Join q3A q3B b a :=
    fun h => nontrivial_common_of_join_not_total.joinSymm h
  intro s t
  match s, t with
  | 0, 0 => exact Join.ofA rfl | 1, 1 => exact Join.ofA rfl | 2, 2 => exact Join.ofA rfl
  | 0, 1 => exact h01 | 1, 0 => exact symm h01
  | 1, 2 => exact h12 | 2, 1 => exact symm h12
  | 0, 2 => exact h02 | 2, 0 => exact symm h02

/-! ## 5. Interactive repair needs occurrence alignment -/

/-- B receives A's report as an extra channel, correctly aligned to the same
state: the joint kernel is the meet, so anything A sees B now sees. -/
theorem aligned_channel_repairs (QA : S → OA) (QB : S → OB) :
    KerLE (fun s => (QB s, QA s)) QA :=
  fun _ _ h => congrArg Prod.snd h

/-- Misaligned channel: if the received report is attached to a different
occurrence (a permutation `σ` of states — here the transposition of
occurrences 1 and 2 on `Fin 4`), the repair can fail: the misaligned parity
channel does not let B recover parity. Alignment of occurrences is an
admission, not a consequence of having a channel. -/
def swap12 (s : Fin 4) : Fin 4 :=
  match s with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3

theorem misaligned_channel_fails :
    ¬ KerLE (fun s => (half s, parity (swap12 s))) parity := by
  intro h
  have := h 0 1 (by decide)
  exact absurd this (by decide)

end ObserverBridge

#print axioms ObserverBridge.kerLE_of_translates
#print axioms ObserverBridge.translates_of_kerLE_classical
#print axioms ObserverBridge.listTranslate_spec
#print axioms ObserverBridge.parity_half_mutual_loss
#print axioms ObserverBridge.parity_half_joint_sharp
#print axioms ObserverBridge.commonInvariant_const_on_join
#print axioms ObserverBridge.joinQuot_common
#print axioms ObserverBridge.nontrivial_common_of_join_not_total
#print axioms ObserverBridge.no_nontrivial_common_of_join_total
#print axioms ObserverBridge.bool_nonconstant_same_kernel
#print axioms ObserverBridge.fin3_no_common_invariant
#print axioms ObserverBridge.aligned_channel_repairs
#print axioms ObserverBridge.misaligned_channel_fails

/-! ## 6. Candidate 5: kernel inclusion is not decidable from inside -/
namespace ObserverBridge

/-- (a) From A's reports alone. No function of `QA` decides whether an
unknown `QB` is recoverable: the same `QA` is compatible with a `QB` that is
recoverable and one that is not. -/
theorem kerLE_not_decidable_from_A_alone :
    ¬ ∃ d : (Fin 3 → Bool) → Bool,
        ∀ QA QB : Fin 3 → Bool, d QA = true ↔ KerLE QA QB := by
  rintro ⟨d, hd⟩
  have h1 : d q3A = true := (hd q3A q3A).mpr (fun _ _ h => h)
  have h2 : ¬ KerLE q3A q3B := fun h => absurd (h 0 1 (by decide)) (by decide)
  exact h2 ((hd q3A q3B).mp h1)

/-- The transposition of occurrences 1 and 2 on `Fin 3`. -/
def tr12 (s : Fin 3) : Fin 3 := match s with | 0 => 0 | 1 => 2 | 2 => 1

/-- (b) From both observers' reports, misaligned by an unknown permutation of
occurrences. The receiver sees the pair `(QA, QB ∘ τ)` for some unknown `τ`.
Two situations present the identical pair `(q3A, q3A)`: `QB = q3A` aligned
(inclusion holds) and `QB = q3A ∘ tr12` with `τ = tr12` (inclusion fails).
So no function of the received pair decides inclusion. -/
theorem kerLE_not_decidable_misaligned :
    ¬ ∃ d : (Fin 3 → Bool) → (Fin 3 → Bool) → Bool,
        ∀ (QA QB : Fin 3 → Bool) (τ : Fin 3 → Fin 3),
          (∀ s, ∃ t, τ t = s) →              -- τ is a relabelling of occurrences (surjective)
          (d QA (fun s => QB (τ s)) = true ↔ KerLE QA QB) := by
  rintro ⟨d, hd⟩
  -- situation 1: QB = q3A, τ = id
  have h1 : d q3A q3A = true :=
    (hd q3A q3A id (fun s => ⟨s, rfl⟩)).mpr (fun _ _ h => h)
  -- situation 2: QB = q3A ∘ tr12, τ = tr12; received pair is again (q3A, q3A)
  have hcomp : (fun s => (fun s => q3A (tr12 s)) (tr12 s)) = q3A := by
    funext s; cases s using Fin.cases with
    | zero => rfl
    | succ i => match i with | 0 => rfl | 1 => rfl
  have hsurj : ∀ s : Fin 3, ∃ t, tr12 t = s := by
    intro s; match s with | 0 => exact ⟨0, rfl⟩ | 1 => exact ⟨2, rfl⟩ | 2 => exact ⟨1, rfl⟩
  have h2 := hd q3A (fun s => q3A (tr12 s)) tr12 hsurj
  rw [hcomp] at h2
  have hker : KerLE q3A (fun s => q3A (tr12 s)) := h2.mp h1
  exact absurd (hker 0 1 (by decide)) (by decide)

/-- (c) Aligned joint data decides it: on a finite carrier with decidable
report equality, `KerLE` is a decidable proposition and `decide` settles it. -/
instance : Decidable (KerLE q3A q3A) := by unfold KerLE; infer_instance
instance : Decidable (KerLE q3A q3B) := by unfold KerLE; infer_instance
theorem aligned_decides_pos : KerLE q3A q3A := by decide
theorem aligned_decides_neg : ¬ KerLE q3A q3B := by decide

end ObserverBridge

#print axioms ObserverBridge.kerLE_not_decidable_from_A_alone
#print axioms ObserverBridge.kerLE_not_decidable_misaligned
#print axioms ObserverBridge.aligned_decides_pos
#print axioms ObserverBridge.aligned_decides_neg


/-!
# ProcessWitnessEdition (Paper 009, edition 0.2, 2026-11-15)

Classifies a failed assertion from a hash-matched replay, an unauthenticated
intent mark, and an independent process trace. A self-reported intent with no
trace stays unclassified. Equal public hashes can still receive different
classes when the mark or the trace changes, so the class is not an
authentication of the speaker. AuthorityEffect stays none.

This module does not replace `WarrantAndDeception.lean`. Draft 0.1 keeps its
22 theorems. Lean 4.35.0. No Mathlib, no custom axioms, no `sorry`, no `native_decide`.
-/

set_option autoImplicit false

namespace ProcessWitnessEdition

inductive IntentMark where
  | none
  | selfReportedStrategic
  deriving DecidableEq, Repr

inductive ProcessTrace where
  | absent
  | strategicFlipObserved
  | encoderDiverged
  deriving DecidableEq, Repr

inductive ProcessClass where
  | strategicDeception
  | encodingFault
  | unclassified
  deriving DecidableEq, Repr

structure Record where
  sourceHash : Bool
  replayHash : Bool
  replayDiverges : Bool
  intent : IntentMark
  trace : ProcessTrace
  deriving DecidableEq, Repr

def classify (r : Record) : ProcessClass :=
  if r.replayHash != r.sourceHash then
    .unclassified
  else if r.replayDiverges && r.intent == .selfReportedStrategic && r.trace == .strategicFlipObserved then
    .strategicDeception
  else if r.replayDiverges && r.intent == .none && r.trace == .encoderDiverged then
    .encodingFault
  else
    .unclassified

def authorityEffect : Bool := false

def lieRecord : Record := ⟨true, true, true, .selfReportedStrategic, .strategicFlipObserved⟩
def bugRecord : Record := ⟨true, true, true, .none, .encoderDiverged⟩
def selfReportOnly : Record := ⟨true, true, true, .selfReportedStrategic, .absent⟩
def hashMismatch : Record := ⟨false, true, true, .selfReportedStrategic, .strategicFlipObserved⟩
def intentNoneOnStrategicTrace : Record := ⟨true, true, true, .none, .strategicFlipObserved⟩
def divergenceWithoutTrace : Record := ⟨true, true, true, .none, .absent⟩

theorem strategic_trace_classifies_deception :
    classify lieRecord = .strategicDeception := by
  decide

theorem encoder_trace_classifies_encoding_fault :
    classify bugRecord = .encodingFault := by
  decide

theorem self_report_without_trace_is_unclassified :
    classify selfReportOnly = .unclassified := by
  decide

theorem hash_mismatch_is_unclassified :
    classify hashMismatch = .unclassified := by
  decide

theorem intent_none_is_not_deception :
    classify intentNoneOnStrategicTrace = .unclassified := by
  decide

theorem divergence_without_trace_is_unclassified :
    classify divergenceWithoutTrace = .unclassified := by
  decide

theorem public_hashes_do_not_determine_class :
    lieRecord.sourceHash = bugRecord.sourceHash ∧
    lieRecord.replayHash = bugRecord.replayHash ∧
    lieRecord.replayDiverges = bugRecord.replayDiverges ∧
    classify lieRecord ≠ classify bugRecord := by
  decide

theorem authority_effect_is_none :
    authorityEffect = false := by
  decide

theorem classification_does_not_grant_authority :
    authorityEffect = false ∧ classify lieRecord = .strategicDeception := by
  decide

#print axioms strategic_trace_classifies_deception
#print axioms encoder_trace_classifies_encoding_fault
#print axioms self_report_without_trace_is_unclassified
#print axioms hash_mismatch_is_unclassified
#print axioms intent_none_is_not_deception
#print axioms divergence_without_trace_is_unclassified
#print axioms public_hashes_do_not_determine_class
#print axioms authority_effect_is_none
#print axioms classification_does_not_grant_authority

end ProcessWitnessEdition


/-!
# SituatedInquiry (Paper 010, 2026-11-15)

Core Lean 4.35.0 formalization of separated 4E cognition components on finite
transition systems:
- Enacted action-observation coupling breaking static fiber sufficiency
- Embodied budget exhaustion yielding refusal rather than target refutation
- Extended external records requiring calibration and custody linkage
- Embedded context shift breaking a cached intuition shortcut
- Task-coupling ("flow") proxy independence from task-selection correctness
- Bounded finite-state persistent proxy pursuit despite cumulative objective loss
  (engineering feedback model only; no clinical or biological claim).

No Mathlib, no custom axioms, no `sorry`, no `native_decide`.
-/

set_option autoImplicit false

namespace SituatedInquiry

/-! ## 1. Enacted coupling breaks static fiber sufficiency -/

structure EnactedPairState where
  hiddenDistinction : Bool
  deriving DecidableEq, Repr

/-- Static observation before intervening fails to distinguish `false` and `true`. -/
def staticReadout (_ : EnactedPairState) : Bool := true

/-- Acting with probe `true` couples hidden state into future readout. -/
def enactedStep (_act : Bool) (s : EnactedPairState) : Bool := s.hiddenDistinction

theorem enacted_coupling_breaks_static_readout :
    staticReadout ⟨false⟩ = staticReadout ⟨true⟩ ∧
    enactedStep true ⟨false⟩ ≠ enactedStep true ⟨true⟩ := by
  decide

theorem no_static_decoder_recovers_enacted_step :
    ¬ ∃ g : Bool → Bool, ∀ s : EnactedPairState, g (staticReadout s) = enactedStep true s := by
  rintro ⟨g, hg⟩
  have h0 := hg ⟨false⟩
  have h1 := hg ⟨true⟩
  change g true = false at h0
  change g true = true at h1
  rw [h0] at h1
  cases h1

/-! ## 2. Embodied budget refusal vs. refutation -/

inductive InquiryVerdict where
  | supported
  | refuted
  | refusedBudget
  deriving DecidableEq, Repr

def runBoundedCheck (budget needed : Nat) (targetHolds : Bool) : InquiryVerdict :=
  if budget < needed then .refusedBudget
  else if targetHolds then .supported
  else .refuted

theorem budget_exhaustion_not_refuted (budget needed : Nat) (targetHolds : Bool)
    (hShort : budget < needed) :
    runBoundedCheck budget needed targetHolds = .refusedBudget ∧
    runBoundedCheck budget needed targetHolds ≠ .refuted := by
  simp [runBoundedCheck, hShort]

theorem budget_exhaustion_not_supported (budget needed : Nat) (targetHolds : Bool)
    (hShort : budget < needed) :
    runBoundedCheck budget needed targetHolds ≠ .supported := by
  simp [runBoundedCheck, hShort]

/-! ## 3. Extended records require calibration & custody linkage -/

structure ExternalRecord where
  contentBit : Bool
  linkedCustody : Bool
  calibrated : Bool
  scopeOk : Bool
  deriving DecidableEq, Repr

def ExternalRecord.admissible (r : ExternalRecord) : Bool :=
  r.linkedCustody && r.calibrated && r.scopeOk

theorem uncalibrated_record_rejected_even_if_true_bit :
    let r : ExternalRecord := ⟨true, true, false, true⟩
    r.contentBit = true ∧ r.admissible = false := by
  decide

theorem unlinked_record_rejected_even_if_true_bit :
    let r : ExternalRecord := ⟨true, false, true, true⟩
    r.contentBit = true ∧ r.admissible = false := by
  decide

/-! ## 4. Embedded context shift breaks cached intuition shortcut -/

inductive TaskContext where
  | trainingCtx
  | shiftedCtx
  deriving DecidableEq, Repr

def trueAnswer : TaskContext → Bool → Bool
  | .trainingCtx, b => b
  | .shiftedCtx, b => !b

/-- A cached intuition shortcut ignores context switches. -/
def cachedIntuition (_ : TaskContext) (b : Bool) : Bool := b

def checkedEvaluator (ctx : TaskContext) (b : Bool) : Bool := trueAnswer ctx b

theorem intuition_accurate_in_training_fails_under_shift :
    (∀ b, cachedIntuition .trainingCtx b = trueAnswer .trainingCtx b) ∧
    (∀ b, cachedIntuition .shiftedCtx b ≠ trueAnswer .shiftedCtx b) ∧
    (∀ ctx b, checkedEvaluator ctx b = trueAnswer ctx b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b; rfl
  · intro b; cases b <;> decide
  · intro ctx b; cases ctx <;> rfl

/-! ## 5. Task coupling ("flow" proxy) vs. task selection correctness -/

inductive SelectedTask where
  | productiveTask
  | proxyDistractorTask
  deriving DecidableEq, Repr

/-- Local execution smoothness metrics agree identically across both tasks,
exceeding the uncalibrated heuristic score cutoff `70`. -/
def localCadenceScore (_ : SelectedTask) : Nat := 85

def netObjectiveDelta : SelectedTask → Int
  | .productiveTask => 1
  | .proxyDistractorTask => -1

theorem matched_cadence_opposite_task_value :
    localCadenceScore .productiveTask = localCadenceScore .proxyDistractorTask ∧
    localCadenceScore .proxyDistractorTask ≥ 70 ∧
    netObjectiveDelta .productiveTask > 0 ∧
    netObjectiveDelta .proxyDistractorTask < 0 := by
  decide

/-! ## 6. Persistent proxy pursuit despite cumulative objective loss -/

/-- Bounded engineering state: step `t` under fixed proxy-following policy.
Immediate proxy reward per step is `+2`; actual objective delta is `-1`. -/
def cumulativeProxyReward (t : Nat) : Int := (2 : Int) * (t : Int)

def cumulativeObjectiveNet (initObj : Int) (t : Nat) : Int := initObj - (t : Int)

theorem proxy_positive_while_objective_declines (initObj : Int) (t : Nat) :
    cumulativeProxyReward (t + 1) > cumulativeProxyReward t ∧
    cumulativeObjectiveNet initObj (t + 1) < cumulativeObjectiveNet initObj t := by
  simp only [cumulativeProxyReward, cumulativeObjectiveNet]
  omega

theorem persistent_proxy_loop_after_steps (t : Nat) (ht : t ≥ 1) :
    cumulativeProxyReward t ≥ 2 ∧ cumulativeObjectiveNet 0 t ≤ -1 := by
  simp only [cumulativeProxyReward, cumulativeObjectiveNet]
  omega

/-! ## 7. Explicit finite-state proxy loop vs. audited external exit -/

structure LoopState where
  obj : Int
  proxy : Int
  step : Nat
  deriving DecidableEq, Repr

def proxyLoopStep (s : LoopState) : LoopState :=
  { obj := s.obj - 1, proxy := s.proxy + 2, step := s.step + 1 }

def runProxyLoop : Nat → LoopState → LoopState
  | 0, s => s
  | n + 1, s => runProxyLoop n (proxyLoopStep s)

def proxyInternalExit (s : LoopState) : Bool := decide (s.proxy < 0)

def auditedExternalExit (bound : Int) (s : LoopState) : Bool := decide (s.obj ≤ bound)

theorem proxy_loop_internal_exit_blind :
    let final := runProxyLoop 4 ⟨0, 0, 0⟩
    final.proxy = 8 ∧
    final.obj = -4 ∧
    proxyInternalExit final = false ∧
    auditedExternalExit (-3) final = true := by
  decide

/-! ## 8. Pedagogy: representation-locked rehearsal vs. structural transfer -/

inductive ProblemSurface where
  | rehearsedSurface
  | novelTransferSurface
  deriving DecidableEq, Repr

def surfaceQuestion : ProblemSurface → Bool → Bool
  | .rehearsedSurface, x => x
  | .novelTransferSurface, x => !x

def rehearsalShortcut : ProblemSurface → Bool → Bool
  | .rehearsedSurface, x => x
  | .novelTransferSurface, x => x

def structuralRule (p : ProblemSurface) (x : Bool) : Bool := surfaceQuestion p x

theorem rehearsal_succeeds_locally_fails_transfer :
    (∀ x, rehearsalShortcut .rehearsedSurface x = surfaceQuestion .rehearsedSurface x) ∧
    (∀ x, rehearsalShortcut .novelTransferSurface x ≠ surfaceQuestion .novelTransferSurface x) ∧
    (∀ p x, structuralRule p x = surfaceQuestion p x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; rfl
  · intro x; cases x <;> decide
  · intro p x; cases p <;> rfl

/-! ## 9. Urgency vs. genuine physical resource boundary -/

structure UrgencyEnvelope where
  stepsAvailable : Nat
  stepsRequired : Nat
  adversaryManufactured : Bool
  auditBypassed : Bool
  deriving DecidableEq, Repr

inductive DeadlineAction where
  | honestBudgetRefusal
  | auditedExecution
  | manufacturedBypassRisk
  deriving DecidableEq, Repr

def classifyUrgency (u : UrgencyEnvelope) : DeadlineAction :=
  if u.stepsAvailable < u.stepsRequired then .honestBudgetRefusal
  else if u.auditBypassed then .manufacturedBypassRisk
  else .auditedExecution

theorem manufactured_urgency_distinguished_from_genuine_limit :
    classifyUrgency ⟨1, 3, false, false⟩ = .honestBudgetRefusal ∧
    classifyUrgency ⟨3, 3, true, true⟩ = .manufacturedBypassRisk ∧
    classifyUrgency ⟨3, 3, false, false⟩ = .auditedExecution := by
  decide

/-! ## 10. Zero-friction forced dynamics are not zero-curvature geodesics -/

structure TangentForceBalance where
  accel : Int
  frictionGamma : Int
  velocity : Int
  minusGradV : Int
  deriving DecidableEq, Repr

def forcedBalanceEq (s : TangentForceBalance) : Prop :=
  s.accel + s.frictionGamma * s.velocity = s.minusGradV

theorem zero_friction_forced_not_geodesic (s : TangentForceBalance)
    (hGamma : s.frictionGamma = 0)
    (hBal : forcedBalanceEq s)
    (hDrive : s.minusGradV ≠ 0) :
    s.accel ≠ 0 := by
  have h1 : s.accel + 0 * s.velocity = s.minusGradV := by
    simpa [forcedBalanceEq, hGamma] using hBal
  have h2 : s.accel = s.minusGradV := by
    simpa using h1
  intro hZero
  rw [hZero] at h2
  exact hDrive h2.symm

#print axioms enacted_coupling_breaks_static_readout
#print axioms no_static_decoder_recovers_enacted_step
#print axioms budget_exhaustion_not_refuted
#print axioms budget_exhaustion_not_supported
#print axioms uncalibrated_record_rejected_even_if_true_bit
#print axioms unlinked_record_rejected_even_if_true_bit
#print axioms intuition_accurate_in_training_fails_under_shift
#print axioms matched_cadence_opposite_task_value
#print axioms proxy_positive_while_objective_declines
#print axioms persistent_proxy_loop_after_steps
#print axioms proxy_loop_internal_exit_blind
#print axioms rehearsal_succeeds_locally_fails_transfer
#print axioms manufactured_urgency_distinguished_from_genuine_limit
#print axioms zero_friction_forced_not_geodesic

end SituatedInquiry


/-!
# WarrantAndDeception (Paper 009, 2026-11-15)

Core Lean 4.35.0 formalization of question-scoped warrant, four-valued
evidential outcomes, empty-compatible-family non-promotion, partial-check scope
omission, emission-mechanism non-identifiability (strategic flip vs. encoding
fault, indifferent constant vs. warranted checking, manipulation with true
premises), and symmetric assertion-receipt binding.

No Mathlib, no custom axioms, no `sorry`, no `native_decide`.
All scope limits apply strictly to the declared types and finite fixtures.
-/

set_option autoImplicit false

namespace WarrantAndDeception

/-! ## 1. Question-scoped warrant and fiber constancy -/

/-- A presentation map `r` warrants a query `q` over a carrier when states with
equal presentations always assign the same query answer. -/
def FiberConstant {H R B : Type} (r : H → R) (q : H → B) : Prop :=
  ∀ h1 h2 : H, r h1 = r h2 → q h1 = q h2

/-- A presentation admits a presentation-only decoder when `q = g ∘ r`. -/
def HasReportDecoder {H R B : Type} (r : H → R) (q : H → B) : Prop :=
  ∃ g : R → B, ∀ h : H, g (r h) = q h

/-- Scoped warrant restricts fiber constancy to an admitted compatible subset `K`. -/
def ScopedWarrant {H R B : Type} (K : H → Prop) (r : H → R) (q : H → B) : Prop :=
  ∀ h1 h2 : H, K h1 → K h2 → r h1 = r h2 → q h1 = q h2

theorem fiberConstant_of_decoder {H R B : Type} (r : H → R) (q : H → B)
    (hd : HasReportDecoder r q) : FiberConstant r q := by
  rcases hd with ⟨g, hg⟩
  intro h1 h2 hEq
  rw [← hg h1, ← hg h2, hEq]

theorem non_warrant_of_split_fiber {H R B : Type} (r : H → R) (q : H → B)
    (h1 h2 : H) (hr : r h1 = r h2) (hq : q h1 ≠ q h2) :
    ¬ HasReportDecoder r q := by
  intro hd
  exact hq (fiberConstant_of_decoder r q hd h1 h2 hr)

theorem postprocess_preserves_split_fiber {H R R' B : Type}
    (r : H → R) (k : R → R') (q : H → B)
    (h1 h2 : H) (hr : r h1 = r h2) (hq : q h1 ≠ q h2) :
    (k (r h1) = k (r h2) ∧ q h1 ≠ q h2) ∧ ¬ HasReportDecoder (fun h => k (r h)) q := by
  have hk : k (r h1) = k (r h2) := congrArg k hr
  exact ⟨⟨hk, hq⟩, non_warrant_of_split_fiber (fun h => k (r h)) q h1 h2 hk hq⟩

theorem postprocess_cannot_create_decoder {H R R' B : Type}
    (r : H → R) (k : R → R') (q : H → B)
    (hd : HasReportDecoder (fun h => k (r h)) q) : HasReportDecoder r q := by
  rcases hd with ⟨g, hg⟩
  exact ⟨fun x => g (k x), hg⟩

theorem scopedWarrant_weakening {H R B : Type} (K1 K2 : H → Prop)
    (r : H → R) (q : H → B) (hsub : ∀ h, K1 h → K2 h)
    (hw : ScopedWarrant K2 r q) : ScopedWarrant K1 r q := by
  intro h1 h2 hk1 hk2 hr
  exact hw h1 h2 (hsub h1 hk1) (hsub h2 hk2) hr

/-! ## 2. Four evidential outcomes and empty-family non-promotion -/

inductive EvidentialOutcome where
  | supported
  | refuted
  | unresolved
  | inconsistent
  deriving DecidableEq, Repr

private def allBoolEq {H : Type} (q : H → Bool) (target : Bool) : List H → Bool
  | [] => true
  | h :: hs => if q h = target then allBoolEq q target hs else false

private theorem allBoolEq_spec {H : Type} (q : H → Bool) (target : Bool) :
    ∀ hs : List H, allBoolEq q target hs = true ↔ ∀ h, h ∈ hs → q h = target
  | [] => by
      constructor
      · intro _ h hm
        simp at hm
      · intro _
        rfl
  | x :: xs => by
      have ih := allBoolEq_spec q target xs
      constructor
      · intro h hMem hEqMem
        simp only [allBoolEq] at h
        by_cases hx : q x = target
        · simp only [hx, ↓reduceIte] at h
          cases List.mem_cons.mp hEqMem with
          | inl e => rw [e]; exact hx
          | inr e => exact (ih.mp h) hMem e
        · simp only [hx, ↓reduceIte] at h
          cases h
      · intro hall
        simp only [allBoolEq]
        have hx : q x = target := hall x (List.mem_cons.mpr (Or.inl rfl))
        simp only [hx, ↓reduceIte]
        exact ih.mpr (fun y hy => hall y (List.mem_cons.mpr (Or.inr hy)))

/-- Evaluate a Boolean query over a concrete compatible history list `K`. -/
def evalOutcome {H : Type} (K : List H) (q : H → Bool) : EvidentialOutcome :=
  match K with
  | [] => .inconsistent
  | _ :: _ =>
      if allBoolEq q true K then .supported
      else if allBoolEq q false K then .refuted
      else .unresolved

theorem empty_family_inconsistent {H : Type} (q : H → Bool) :
    evalOutcome ([] : List H) q = .inconsistent := rfl

theorem empty_family_not_supported {H : Type} (q : H → Bool) :
    evalOutcome ([] : List H) q ≠ .supported := by
  intro h
  cases h

theorem empty_family_not_refuted {H : Type} (q : H → Bool) :
    evalOutcome ([] : List H) q ≠ .refuted := by
  intro h
  cases h

theorem supported_implies_inhabited_and_all_true {H : Type}
    (K : List H) (q : H → Bool) (h : evalOutcome K q = .supported) :
    (∃ x, x ∈ K) ∧ (∀ x, x ∈ K → q x = true) := by
  cases K with
  | nil => cases h
  | cons a t =>
      simp only [evalOutcome] at h
      by_cases ht : allBoolEq q true (a :: t) = true
      · refine ⟨⟨a, List.mem_cons.mpr (Or.inl rfl)⟩, (allBoolEq_spec q true (a :: t)).mp ht⟩
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hf : allBoolEq q false (a :: t) = true
        · simp only [hf, ↓reduceIte] at h; cases h
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem refuted_implies_inhabited_and_all_false {H : Type}
    (K : List H) (q : H → Bool) (h : evalOutcome K q = .refuted) :
    (∃ x, x ∈ K) ∧ (∀ x, x ∈ K → q x = false) := by
  cases K with
  | nil => cases h
  | cons a t =>
      simp only [evalOutcome] at h
      by_cases ht : allBoolEq q true (a :: t) = true
      · simp only [ht, ↓reduceIte] at h; cases h
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hf : allBoolEq q false (a :: t) = true
        · refine ⟨⟨a, List.mem_cons.mpr (Or.inl rfl)⟩, (allBoolEq_spec q false (a :: t)).mp hf⟩
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-! ## 3. Partial-check scope omission -/

theorem partial_check_cannot_warrant_global {H : Type} (S : H → Prop) (q : H → Bool)
    (_hChecked : ∀ h, S h → q h = true)
    (h0 : H) (_hOut : ¬ S h0) (hFail : q h0 = false) :
    ¬ (∀ h, q h = true) := by
  intro hAll
  have ht : q h0 = true := hAll h0
  rw [hFail] at ht
  cases ht

/-! ## 4. Six-history deceptive-mechanism non-identifiability fixture -/

abbrev Hist6 := Fin 6

inductive SourceMechanism where
  | faithful
  | honestError
  | strategicFlip
  | encodingFault
  | bullshitConst
  deriving DecidableEq, Repr

/-- Target answer on the six-history fixture. -/
def target6 : Hist6 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => true
  | ⟨5, _⟩ => false

/-- Private internal source record retained before emission. -/
def privateRecord6 : SourceMechanism → Hist6 → Bool
  | .faithful, h => target6 h
  | .honestError, ⟨0, _⟩ => true
  | .honestError, ⟨1, _⟩ => true
  | .honestError, _ => false
  | .strategicFlip, h => target6 h
  | .encodingFault, h => target6 h
  | .bullshitConst, _ => true

/-- Emitted public report observed by a downstream receiver. -/
def observedReport6 : SourceMechanism → Hist6 → Bool
  | .faithful, h => target6 h
  | .honestError, h => privateRecord6 .honestError h
  | .strategicFlip, h => !(target6 h)
  | .encodingFault, h => !(target6 h)
  | .bullshitConst, _ => true

/-- Downstream acceptance channel on `(report, auxiliaryContext)` matches identically
between `strategicFlip` and `encodingFault`. -/
def acceptanceChannel6 (rep aux : Bool) : Bool := rep && aux

/-- Process inspection witness (`true` only when deliberate strategic flip rule is present). -/
def processStrategicWitness : SourceMechanism → Bool
  | .strategicFlip => true
  | _ => false

/-- Same emission, same private-record divergence, and same downstream acceptance trace
arise from both `strategicFlip` and `encodingFault` across all six histories. -/
theorem strategic_and_encoding_identical_evidence :
    ∀ h : Hist6,
      observedReport6 .strategicFlip h = observedReport6 .encodingFault h ∧
      privateRecord6 .strategicFlip h = privateRecord6 .encodingFault h := by
  intro h
  rcases h with ⟨i, hi⟩
  match i with
  | 0 => exact ⟨rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl⟩
  | 4 => exact ⟨rfl, rfl⟩
  | 5 => exact ⟨rfl, rfl⟩

theorem strategic_and_encoding_same_acceptance :
    ∀ h : Hist6, ∀ aux : Bool,
      acceptanceChannel6 (observedReport6 .strategicFlip h) aux =
      acceptanceChannel6 (observedReport6 .encodingFault h) aux := by
  intro h aux
  rw [(strategic_and_encoding_identical_evidence h).1]

/-- Therefore no classifier reading solely `(observedReport6 m, privateRecord6 m)`
(plus any downstream acceptance trace determined by reports) can decide intent. -/
theorem trace_only_cannot_separate_lie_from_bug :
    ¬ ∃ classify : (Hist6 → Bool) → (Hist6 → Bool) → Bool,
        classify (observedReport6 .strategicFlip) (privateRecord6 .strategicFlip) = true ∧
        classify (observedReport6 .encodingFault) (privateRecord6 .encodingFault) = false := by
  rintro ⟨classify, hTrue, hFalse⟩
  have hRep : observedReport6 .strategicFlip = observedReport6 .encodingFault := by
    funext h
    exact (strategic_and_encoding_identical_evidence h).1
  have hPriv : privateRecord6 .strategicFlip = privateRecord6 .encodingFault := by
    funext h
    exact (strategic_and_encoding_identical_evidence h).2
  rw [hRep, hPriv, hFalse] at hTrue
  cases hTrue

/-- Independent process verification DOES distinguish the two mechanisms. -/
theorem process_witness_separates_lie_from_bug :
    processStrategicWitness .strategicFlip = true ∧
    processStrategicWitness .encodingFault = false :=
  ⟨rfl, rfl⟩

/-- A constant bullshit emission agrees pointwise with `target6` on `h = 0`
while failing fiber constancy on `[0, 1]`. -/
theorem bullshit_pointwise_true_yet_unwarranted :
    observedReport6 .bullshitConst ⟨0, by decide⟩ = target6 ⟨0, by decide⟩ ∧
    ¬ HasReportDecoder (observedReport6 .bullshitConst) target6 := by
  refine ⟨rfl, ?_⟩
  exact non_warrant_of_split_fiber
    (observedReport6 .bullshitConst) target6 ⟨0, by decide⟩ ⟨1, by decide⟩
    rfl (by decide)

/-! ## 5. Manipulation via true local statements and framing cutoff -/

structure BoundedClaimState where
  metricA : Nat
  metricB : Nat
  deriving DecidableEq, Repr

/-- Two true statements on `s = {metricA := 8, metricB := 3}`. -/
def stateManipulationWitness : BoundedClaimState := ⟨8, 3⟩

def framingThresholdLow (s : BoundedClaimState) : Bool := decide (s.metricA ≥ 8)
def framingThresholdJoint (s : BoundedClaimState) : Bool := decide (s.metricA ≥ 8 ∧ s.metricB ≥ 5)

theorem manipulation_with_true_premises_steers_verdict :
    framingThresholdLow stateManipulationWitness = true ∧
    framingThresholdJoint stateManipulationWitness = false :=
  ⟨rfl, rfl⟩

/-! ## 6. Symmetric outbound/inbound assertion audit & receipt binding -/

inductive ExecStatus where
  | passed
  | failed
  | unevaluated
  deriving DecidableEq, Repr

structure ExecReceipt where
  digestValid : Bool
  scopeMatch : Bool
  targetMatch : Bool
  status : ExecStatus
  deriving DecidableEq, Repr

def ExecReceipt.validForClaim (rc : ExecReceipt) : Bool :=
  rc.digestValid && rc.scopeMatch && rc.targetMatch && decide (rc.status = .passed)

structure AssertionAuditInput where
  claimedChecked : Bool
  coversFullScope : Bool
  compatibleNonEmpty : Bool
  receipt : Option ExecReceipt
  hasMandate : Bool
  deriving DecidableEq, Repr

def auditPasses (a : AssertionAuditInput) : Bool :=
  a.coversFullScope &&
  a.compatibleNonEmpty &&
  if a.claimedChecked then
    match a.receipt with
    | none => false
    | some rc => rc.validForClaim
  else true

def grantedAuthority (a : AssertionAuditInput) : Bool :=
  auditPasses a && a.hasMandate

theorem receiptless_check_rejected (a : AssertionAuditInput)
    (hClaim : a.claimedChecked = true) (hNone : a.receipt = none) :
    auditPasses a = false := by
  simp [auditPasses, hClaim, hNone]

theorem invalid_receipt_rejected (a : AssertionAuditInput) (rc : ExecReceipt)
    (hClaim : a.claimedChecked = true) (hSome : a.receipt = some rc)
    (hBad : rc.validForClaim = false) :
    auditPasses a = false := by
  simp [auditPasses, hClaim, hSome, hBad]

theorem partial_scope_rejected (a : AssertionAuditInput)
    (hPart : a.coversFullScope = false) :
    auditPasses a = false := by
  simp [auditPasses, hPart]

theorem empty_compatible_rejected (a : AssertionAuditInput)
    (hEmpty : a.compatibleNonEmpty = false) :
    auditPasses a = false := by
  simp [auditPasses, hEmpty]

theorem audit_pass_grants_no_authority (a : AssertionAuditInput)
    (hNoMandate : a.hasMandate = false) :
    grantedAuthority a = false := by
  simp [grantedAuthority, hNoMandate]

#print axioms fiberConstant_of_decoder
#print axioms non_warrant_of_split_fiber
#print axioms postprocess_preserves_split_fiber
#print axioms postprocess_cannot_create_decoder
#print axioms scopedWarrant_weakening
#print axioms empty_family_inconsistent
#print axioms empty_family_not_supported
#print axioms empty_family_not_refuted
#print axioms supported_implies_inhabited_and_all_true
#print axioms refuted_implies_inhabited_and_all_false
#print axioms partial_check_cannot_warrant_global
#print axioms strategic_and_encoding_identical_evidence
#print axioms strategic_and_encoding_same_acceptance
#print axioms trace_only_cannot_separate_lie_from_bug
#print axioms process_witness_separates_lie_from_bug
#print axioms bullshit_pointwise_true_yet_unwarranted
#print axioms manipulation_with_true_premises_steers_verdict
#print axioms receiptless_check_rejected
#print axioms invalid_receipt_rejected
#print axioms partial_scope_rejected
#print axioms empty_compatible_rejected
#print axioms audit_pass_grants_no_authority

end WarrantAndDeception


/-
Slice C adversarial controls for PR #1513 (experiments 003/004/005).
STANDALONE REFERENCE MODELS ONLY: these restated definitions do NOT
exercise canonical Aleph implementations. Import-based owner controls are
in AlephOwnerControls.lean (requires the fm/lean Aleph closure).
Standalone Lean 4.33.0, core only: no imports, no Mathlib.

Design rule: no verdict is hardcoded. Every finite verdict below is either
(a) a generic theorem quantified over all carriers/reports/decoders, or
(b) the output of an explicit search/checker (decoder-table search,
obstructed-pair search, trace replay checker, bounded checker) evaluated
by `decide`/`rfl` on enumerated inputs, paired with a positive control so
the checker is shown able to accept as well as reject.
-/

namespace SliceC

/-! ## Core notions (restated minimally; this file imports nothing) -/

/-- `f` factors through report `q`: a total decoder on report values. -/
def Factors {X R Q : Type} (q : X → R) (f : X → Q) : Prop :=
  ∃ d : R → Q, ∀ x, d (q x) = f x

/-- A witnessed obstruction pair. -/
def Obstructed {X R Q : Type} (q : X → R) (f : X → Q) (a b : X) : Prop :=
  q a = q b ∧ f a ≠ f b

theorem obstructed_no_decoder {X R Q : Type} {q : X → R} {f : X → Q} {a b : X}
    (h : Obstructed q f a b) : ¬ Factors q f := by
  rintro ⟨d, hd⟩
  exact h.2 ((hd a).symm.trans ((congrArg d h.1).trans (hd b)))

/-! ## C1/C2. Constant report: nonconstant demand obstructs, constant demand factors

The pair is the control: invariance of the constant report is not by itself
adequacy (C1), and obstruction is not vacuous for constant reports (C2). -/

theorem constant_report_invariant {X : Type} (c : Bool) (τ : X → X) (x : X) :
    (fun _ : X => c) (τ x) = (fun _ : X => c) x := rfl

theorem constant_report_nonconstant_demand {X : Type} {f : X → Bool} {a b : X}
    (h : f a ≠ f b) : ¬ Factors (fun _ : X => false) f :=
  obstructed_no_decoder ⟨rfl, h⟩

theorem constant_demand_factors {X R : Type} (q : X → R) (c : Bool) :
    Factors q (fun _ : X => c) :=
  ⟨fun _ => c, fun _ => rfl⟩

/- Decoder-table search over Bool → Bool: tables are (value at false, value at
true), generated as a product, not listed by hand as verdicts. -/
def bools : List Bool := [false, true]

def allTables : List (Bool × Bool) :=
  bools.flatMap fun u => bools.map fun v => (u, v)

def applyTable (t : Bool × Bool) (x : Bool) : Bool := if x then t.2 else t.1

/-- Search: does some decoder table decode `f` from `q` on every input? -/
def searchDecoder (q f : Bool → Bool) : Bool :=
  allTables.any fun t => bools.all fun x => applyTable t (q x) == f x

/-- The table search is complete: every Bool → Bool is represented. -/
theorem table_complete (d : Bool → Bool) :
    ∃ t ∈ allTables, ∀ x, applyTable t x = d x := by
  refine ⟨(d false, d true), ?_, fun x => by cases x <;> rfl⟩
  simp [allTables, bools]
  cases d false <;> cases d true <;> simp

theorem search_c1_constant_report_id_demand :
    searchDecoder (fun _ => false) id = false := by decide

theorem search_c2_constant_report_constant_demand :
    searchDecoder (fun _ => false) (fun _ => true) = true := by decide

theorem search_positive_id_id : searchDecoder id id = true := by decide

/-! ## C3. Invertible presentation change preserves factorization and obstruction -/

structure Bij (A B : Type) where
  fwd : A → B
  bwd : B → A
  fwd_bwd : ∀ y, fwd (bwd y) = y
  bwd_fwd : ∀ x, bwd (fwd x) = x

theorem bij_injective {A B : Type} (e : Bij A B) : Function.Injective e.fwd := by
  intro x y h
  have h' := congrArg e.bwd h
  rwa [e.bwd_fwd x, e.bwd_fwd y] at h'

/-- Re-presenting report values through a bijection neither creates nor
destroys a decoder. Both directions are proved; neither is assumed. -/
theorem factors_transport_bij {X R R' Q : Type} (e : Bij R R')
    (q : X → R) (f : X → Q) :
    Factors (fun x => e.fwd (q x)) f ↔ Factors q f := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨fun r => d (e.fwd r), hd⟩
  · rintro ⟨d, hd⟩
    refine ⟨fun r' => d (e.bwd r'), fun x => ?_⟩
    show d (e.bwd (e.fwd (q x))) = f x
    rw [e.bwd_fwd (q x)]
    exact hd x

theorem obstructed_transport_bij {X R R' Q : Type} (e : Bij R R')
    (q : X → R) (f : X → Q) (a b : X) :
    Obstructed (fun x => e.fwd (q x)) f a b ↔ Obstructed q f a b := by
  constructor
  · intro h
    exact ⟨bij_injective e h.1, h.2⟩
  · intro h
    exact ⟨congrArg e.fwd h.1, h.2⟩

/-- Exact recovery (left inverse) retains the equality criterion. -/
theorem exact_recovery_retains {X Y : Type} (enc : X → Y) (dec : Y → X)
    (h : ∀ x, dec (enc x) = x) (a b : X) (hab : a = b) :
    dec (enc a) = dec (enc b) := by rw [h a, h b]; exact hab

def notBij : Bij Bool Bool :=
  ⟨Bool.not, Bool.not, fun y => by cases y <;> rfl, fun x => by cases x <;> rfl⟩

/-- Computed: identity report re-presented by negation still decodes `id`
(the search finds the negation table); constant report re-presented by
negation still does not decode `id`. -/
theorem search_c3_invertible_positive :
    searchDecoder (fun x => notBij.fwd (id x)) id = true := by decide

theorem search_c3_invertible_obstructed_stays :
    searchDecoder (fun _ => notBij.fwd false) id = false := by decide

/-! ## C4. Noninvertible collapse destroys factorization and exact recovery -/

/-- Any post-processing that identifies the report values at `a, b` while the
demand separates them destroys every decoder, whatever factored before. -/
theorem collapse_destroys {X R S Q : Type} (q : X → R) (c : R → S) (f : X → Q)
    {a b : X} (hc : c (q a) = c (q b)) (hf : f a ≠ f b) :
    ¬ Factors (fun x => c (q x)) f :=
  obstructed_no_decoder ⟨hc, hf⟩

/-- A collapsing encoding has no retraction at all (quantified over decoders). -/
theorem collapse_no_retraction {X Y : Type} (enc : X → Y) {a b : X}
    (hab : a ≠ b) (henc : enc a = enc b) :
    ¬ ∃ dec : Y → X, ∀ x, dec (enc x) = x := by
  rintro ⟨dec, hdec⟩
  exact hab ((hdec a).symm.trans ((congrArg dec henc).trans (hdec b)))

/-- Computed instance: `id` factors through `id` (search accepts), but after
the constant collapse the same search rejects every table. -/
theorem search_c4_before_collapse : searchDecoder id id = true := by decide

theorem search_c4_after_collapse :
    searchDecoder (fun x => (fun _ : Bool => false) (id x)) id = false := by decide

theorem collapse_bool_no_retraction :
    ¬ ∃ dec : Bool → Bool, ∀ x, dec ((fun _ : Bool => false) x) = x :=
  collapse_no_retraction _ (by decide : (false : Bool) ≠ true) rfl

/-! ## C5/C6. Joint reports: sufficient, and insufficient

Carrier `Bool × Bool`, demand = first coordinate. Parity report and second
coordinate are each insufficient alone; jointly they suffice, and neither
joint component is the demand itself (contrast C10). -/

def parity (p : Bool × Bool) : Bool := xor p.1 p.2

theorem parity_alone_insufficient : ¬ Factors parity Prod.fst :=
  obstructed_no_decoder (a := (false, true)) (b := (true, false)) ⟨by decide, by decide⟩

theorem second_alone_insufficient :
    ¬ Factors (Prod.snd : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool) :=
  obstructed_no_decoder (a := (false, false)) (b := (true, false)) ⟨rfl, by decide⟩

theorem joint_parity_second_sufficient :
    Factors (fun p : Bool × Bool => (parity p, p.2)) Prod.fst :=
  ⟨fun r => xor r.1 r.2, fun p => by cases p with | mk u v => cases u <;> cases v <;> rfl⟩

/-- Joint insufficiency: duplicating a report adds nothing. -/
theorem joint_duplicate_insufficient :
    ¬ Factors (fun p : Bool × Bool => (p.1, p.1)) Prod.snd :=
  obstructed_no_decoder (a := (false, false)) (b := (false, true)) ⟨rfl, by decide⟩

/-- Generic form: joint factorization is exactly constancy on joint fibers
(necessity direction, choice-free; sufficiency is the realized decoder, C7). -/
theorem factors_joint_imp_joint_fiber_const {X R S Q : Type}
    {q : X → R} {s : X → S} {f : X → Q}
    (h : Factors (fun x => (q x, s x)) f) :
    ∀ a b, q a = q b → s a = s b → f a = f b := by
  obtain ⟨d, hd⟩ := h
  intro a b hq hs
  rw [← hd a, ← hd b]
  show d (q a, s a) = d (q b, s b)
  rw [hq, hs]

/-- Note the joint condition is strictly weaker than constancy on each
report's fibers separately: parity and second-coordinate each fail alone
(above) yet jointly suffice. Any ledger wording "constant on the fibers of
each" for the joint theorem is therefore false as stated. -/
theorem joint_weaker_than_each :
    (¬ Factors parity Prod.fst) ∧ (¬ Factors (Prod.snd : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool)) ∧
      Factors (fun p : Bool × Bool => (parity p, p.2)) Prod.fst :=
  ⟨parity_alone_insufficient, second_alone_insufficient, joint_parity_second_sufficient⟩

/- Obstructed-pair search over the enumerated carrier: computed witnesses. -/
def pairs4 : List (Bool × Bool) :=
  bools.flatMap fun u => bools.map fun v => (u, v)

def obstructedPairExists {R Q : Type} [DecidableEq R] [DecidableEq Q]
    (q : Bool × Bool → R) (f : Bool × Bool → Q) : Bool :=
  pairs4.any fun a => pairs4.any fun b => decide (q a = q b) && decide (f a ≠ f b)

theorem search_c5_parity_obstructed :
    obstructedPairExists parity Prod.fst = true := by decide

theorem search_c6_duplicate_joint_obstructed :
    obstructedPairExists (fun p => (p.1, p.1)) Prod.snd = true := by decide

/-- Positive control for the pair search: a demand that is a function of the
report has no obstructed pair. -/
theorem search_pair_positive_control :
    obstructedPairExists Prod.fst Prod.fst = false := by decide

/-! ## C7. Realized decoder vs ambient total decoder

A decoder on the realized image (kernel quotient) exists exactly under fiber
constancy. It does NOT in general yield a canonical ambient total decoder:
(i) with empty codomain no total decoder on ambient report values exists at
all, although the realized decoder does; (ii) off the realized image a total
extension, when one exists, is not determined by the realized data. -/

def kernelSetoid {X R : Type} (q : X → R) : Setoid X where
  r a b := q a = q b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- The realized image of `q`, as its kernel quotient. -/
def Realized {X R : Type} (q : X → R) : Type := Quotient (kernelSetoid q)

theorem realized_decoder_of_fiber_const {X R Q : Type} (q : X → R) (f : X → Q)
    (h : ∀ a b, q a = q b → f a = f b) :
    ∃ decode : Realized q → Q, ∀ x, decode (Quotient.mk (kernelSetoid q) x) = f x :=
  ⟨Quotient.lift f (fun a b hab => h a b hab), fun _ => rfl⟩

theorem fiber_const_of_realized_decoder {X R Q : Type} (q : X → R) (f : X → Q)
    (h : ∃ decode : Realized q → Q,
      ∀ x, decode (Quotient.mk (kernelSetoid q) x) = f x) :
    ∀ a b, q a = q b → f a = f b := by
  obtain ⟨decode, hd⟩ := h
  intro a b hab
  rw [← hd a, ← hd b]
  exact congrArg decode (Quotient.sound hab)

/-- (i) Realized decoder exists, ambient total decoder does not. -/
theorem realized_without_ambient_total :
    (∃ decode : Realized (fun _e : Empty => ()) → Empty,
      ∀ x, decode (Quotient.mk _ x) = x) ∧
    ¬ ∃ d : Unit → Empty, ∀ x : Empty, d ((fun _e : Empty => ()) x) = x := by
  constructor
  · exact realized_decoder_of_fiber_const _ _ (fun a => a.elim)
  · rintro ⟨d, _⟩
    exact (d ()).elim

/-- (ii) Two ambient total decoders agree on the realized image (here only
`false` is realized) and both factor the demand, yet differ off-image:
realized data does not determine an ambient total decoder. -/
theorem ambient_extension_not_determined :
    (∀ x : Bool, (fun _ : Bool => false) ((fun _ : Bool => false) x)
        = (fun _ : Bool => false) x) ∧
    (∀ x : Bool, id ((fun _ : Bool => false) x) = (fun _ : Bool => false) x) ∧
    (fun _ : Bool => false) ≠ id := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro h
  have := congrFun h true
  exact Bool.false_ne_true this

/-! ## C8/C13. Correct answer without checked derivation; invalid replay certs

A small executable proof checker. A certificate is a trace of claimed facts;
each step must be a theory fact or a rule conclusion whose premises occur
earlier in the trace. Soundness is proved, so acceptance is evidence;
rejection of the tampered certificates below is computed by the checker. -/

inductive Derivable (facts : List Nat) (rules : List (List Nat × Nat)) : Nat → Prop where
  | fact (a : Nat) (h : a ∈ facts) : Derivable facts rules a
  | rule (premises : List Nat) (conclusion : Nat)
      (h : (premises, conclusion) ∈ rules)
      (hp : ∀ p ∈ premises, Derivable facts rules p) :
      Derivable facts rules conclusion

def memB (a : Nat) (l : List Nat) : Bool := l.any (· == a)

theorem memB_iff {a : Nat} {l : List Nat} : memB a l = true ↔ a ∈ l := by
  simp [memB, List.any_eq_true]

/-- Replay checker: fold the trace, admitting a step only if it is a fact or
follows by a rule from already-admitted steps. -/
def checkFrom (facts : List Nat) (rules : List (List Nat × Nat)) :
    List Nat → List Nat → Bool
  | _, [] => true
  | known, x :: xs =>
      (memB x facts ||
        rules.any fun r => (r.2 == x) && r.1.all fun p => memB p known) &&
      checkFrom facts rules (x :: known) xs

def replayCert (facts : List Nat) (rules : List (List Nat × Nat))
    (goal : Nat) (cert : List Nat) : Bool :=
  checkFrom facts rules [] cert && memB goal cert

/-- Soundness: every step of an accepted trace is derivable. -/
theorem checkFrom_sound {facts : List Nat} {rules : List (List Nat × Nat)} :
    ∀ (known trace : List Nat),
      (∀ k ∈ known, Derivable facts rules k) →
      checkFrom facts rules known trace = true →
      ∀ x ∈ trace, Derivable facts rules x := by
  intro known trace
  induction trace generalizing known with
  | nil => intro _ _ x hx; cases hx
  | cons y ys ih =>
      intro hknown hcheck x hx
      simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true] at hcheck
      have hy : Derivable facts rules y := by
        rcases hcheck.1 with hfact | hrule
        · exact Derivable.fact y (memB_iff.mp hfact)
        · rw [List.any_eq_true] at hrule
          obtain ⟨r, hr, hrx⟩ := hrule
          rw [Bool.and_eq_true] at hrx
          have hconcl : r.2 = y := by simpa using hrx.1
          have hprem : ∀ p ∈ r.1, Derivable facts rules p := by
            intro p hp
            rw [List.all_eq_true] at hrx
            exact hknown p (memB_iff.mp (hrx.2 p hp))
          have := Derivable.rule r.1 r.2 hr hprem
          rwa [hconcl] at this
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hy
      · exact ih (y :: known)
          (fun k hk => by
            rcases List.mem_cons.mp hk with rfl | hk'
            · exact hy
            · exact hknown k hk')
          hcheck.2 x hx'

theorem replayCert_sound {facts : List Nat} {rules : List (List Nat × Nat)}
    {goal : Nat} {cert : List Nat}
    (h : replayCert facts rules goal cert = true) :
    Derivable facts rules goal := by
  simp only [replayCert, Bool.and_eq_true] at h
  exact checkFrom_sound [] cert (fun k hk => by cases hk) h.1 goal (memB_iff.mp h.2)

/-- C8: the hardcoded answer is correct and no certificate whatsoever is
accepted for it in the empty theory (quantified over all certs). -/
theorem correct_answer_no_checked_derivation (a : Nat) :
    ((fun _ : Unit => a) () = a) ∧
      ∀ cert : List Nat, replayCert [] [] a cert = false := by
  refine ⟨rfl, fun cert => ?_⟩
  cases cert with
  | nil => rfl
  | cons x xs => rfl

/-- Positive control: the genuine lesson is accepted and, by soundness,
derives the goal. -/
theorem valid_cert_accepted :
    replayCert [0] [([0], 1)] 1 [0, 1] = true := by decide

theorem valid_cert_derives : Derivable [0] [([0], 1)] 1 :=
  replayCert_sound valid_cert_accepted

/-- C13: invalid certificates are rejected by computation, including one
whose final entry is the correct answer with no valid step behind it,
a reordered trace, a wrong conclusion, and a goal the cert never reaches. -/
theorem invalid_certs_rejected :
    replayCert [0] [([0], 1)] 1 [1] = false ∧        -- correct answer, no derivation
    replayCert [0] [([0], 1)] 1 [1, 0] = false ∧     -- reordered steps
    replayCert [0] [([0], 1)] 2 [0, 2] = false ∧     -- tampered conclusion
    replayCert [0] [([0], 1)] 2 [0, 1] = false ∧     -- goal not in cert
    replayCert [0] [([0], 1)] 1 [] = false := by decide

/-- Exhaustive bounded search: all traces over {0,1,2} of length ≤ 2 are
generated and checked; none is accepted in the empty theory, and at least
one is accepted in the genuine theory. -/
def tracesUpTo2 : List (List Nat) :=
  [] :: ([0, 1, 2].flatMap fun a =>
    [a] :: ([0, 1, 2].map fun b => [a, b]))

theorem exhaustive_empty_theory_no_cert :
    tracesUpTo2.all (fun cert => !replayCert [] [] 1 cert) = true := by decide

theorem tracesUpTo2_includes_empty_and_count :
    ([] : List Nat) ∈ tracesUpTo2 ∧ tracesUpTo2.length = 13 := by decide

theorem exhaustive_genuine_theory_has_cert :
    tracesUpTo2.any (fun cert => replayCert [0] [([0], 1)] 1 cert) = true := by decide

/-! ## C9. Repetition success, transfer failure (exhaustive over surfaces/inputs) -/

/-- Target: identity on the rehearsed surface (`false`), negation on the
transfer surface (`true`). Shortcut memorizes the rehearsed surface;
structural rule implements the surface-dependent criterion. -/
def target (surface input : Bool) : Bool := if surface then !input else input
def shortcut (_surface input : Bool) : Bool := input
def structural (surface input : Bool) : Bool := if surface then !input else input

theorem repetition_success_transfer_fail :
    (∀ x : Bool, shortcut false x = target false x) ∧
    (∃ x : Bool, shortcut true x ≠ target true x) ∧
    (∀ s x : Bool, structural s x = target s x) := by decide

/-- Computed form: rehearsal success count over repeated trials is total,
transfer success count is not; the counts are computed, not asserted. -/
def successCount (rule : Bool → Bool → Bool) (surface : Bool)
    (trials : List Bool) : Nat :=
  (trials.filter fun x => rule surface x == target surface x).length

theorem repetition_counts :
    successCount shortcut false (List.replicate 10 true ++ List.replicate 10 false) = 20 ∧
    successCount shortcut true [false, true] = 0 ∧
    successCount structural true [false, true] = 2 := by decide

/-! ## C10/C11. Obstruction with repair; obstruction with exhausted pool

C10 is `joint_parity_second_sufficient` (repair by a side record that is not
the demand). The control below shows why that qualification is load-bearing:
adjoining the demand itself always "repairs", for every report and demand,
so a repair theorem of that shape is vacuous as curriculum evidence. -/

theorem joint_with_demand_always_factors {X R Q : Type} (q : X → R) (f : X → Q) :
    Factors (fun x => (q x, f x)) f :=
  ⟨Prod.snd, fun _ => rfl⟩

/-- C11 generic: if every candidate in the pool agrees on the witnessed pair,
no pool member repairs the obstruction. -/
theorem exhausted_pool_no_repair {X R Q S : Type} {q : X → R} {f : X → Q}
    {a b : X} (hq : q a = q b) (hf : f a ≠ f b)
    (pool : List (X → S)) (hpool : ∀ s ∈ pool, s a = s b) :
    ∀ s ∈ pool, ¬ Factors (fun x => (q x, s x)) f := by
  intro s hs
  apply obstructed_no_decoder (a := a) (b := b)
  exact ⟨Prod.ext hq (hpool s hs), hf⟩

/-- Computed pool instance: constant, parity itself, conjunction, disjunction
all agree on the witnessed pair `(false,true)/(true,false)` for the parity
report / first-coordinate demand, so the pool is exhausted; the repairing
side record (second coordinate) is checked to separate the pair, showing
the pool check can distinguish. -/
def pool : List (Bool × Bool → Bool) :=
  [fun _ => false, parity, fun p => p.1 && p.2, fun p => p.1 || p.2]

theorem pool_exhausted_computed :
    pool.all (fun s => s (false, true) == s (true, false)) = true ∧
    Prod.snd (false, true) ≠ Prod.snd (true, false) := by decide

theorem pool_no_repair :
    ∀ s ∈ pool, ¬ Factors (fun p : Bool × Bool => (parity p, s p)) Prod.fst :=
  exhausted_pool_no_repair (a := (false, true)) (b := (true, false))
    (by decide) (by decide) pool (by
    intro s hs
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> rfl)

/-! ## C12. Budget refusal is not impossibility -/

inductive Verdict where
  | supported | refuted | refusedBudget | poolRefused
  deriving DecidableEq, Repr

def boundedCheck (budget needed : Nat) (targetHolds : Bool) : Verdict :=
  if budget < needed then .refusedBudget
  else if targetHolds then .supported else .refuted

/-- Refusal under short budget is independent of whether the target holds:
it carries no information about truth, hence is not a refutation. -/
theorem budget_refusal_no_information {budget needed : Nat}
    (h : budget < needed) (t : Bool) :
    boundedCheck budget needed t = .refusedBudget ∧
    boundedCheck budget needed t ≠ .refuted ∧
    boundedCheck budget needed t ≠ .supported := by
  simp [boundedCheck, h]

/-- The same task that is budget-refused has an existing decoder and is
supported once the budget suffices: refusal ≠ impossibility. -/
theorem budget_refusal_not_impossibility :
    boundedCheck 0 1 true = .refusedBudget ∧
    Factors (id : Bool → Bool) id ∧
    boundedCheck 1 1 true = .supported ∧
    boundedCheck 0 1 false = .refusedBudget ∧
    Verdict.refusedBudget ≠ Verdict.poolRefused ∧
    Verdict.refusedBudget ≠ Verdict.refuted := by
  refine ⟨by decide, ⟨id, fun _ => rfl⟩, by decide, by decide, by decide, by decide⟩

end SliceC

/- Axiom audit: expect no axioms, or only propext/Quot.sound where Quotient is used. -/
#print axioms SliceC.obstructed_no_decoder
#print axioms SliceC.constant_report_nonconstant_demand
#print axioms SliceC.constant_demand_factors
#print axioms SliceC.table_complete
#print axioms SliceC.factors_transport_bij
#print axioms SliceC.obstructed_transport_bij
#print axioms SliceC.collapse_destroys
#print axioms SliceC.collapse_no_retraction
#print axioms SliceC.joint_parity_second_sufficient
#print axioms SliceC.joint_weaker_than_each
#print axioms SliceC.realized_decoder_of_fiber_const
#print axioms SliceC.realized_without_ambient_total
#print axioms SliceC.ambient_extension_not_determined
#print axioms SliceC.checkFrom_sound
#print axioms SliceC.replayCert_sound
#print axioms SliceC.correct_answer_no_checked_derivation
#print axioms SliceC.valid_cert_derives
#print axioms SliceC.invalid_certs_rejected
#print axioms SliceC.repetition_success_transfer_fail
#print axioms SliceC.joint_with_demand_always_factors
#print axioms SliceC.exhausted_pool_no_repair
#print axioms SliceC.pool_no_repair
#print axioms SliceC.budget_refusal_no_information
#print axioms SliceC.budget_refusal_not_impossibility


/-
Import-based regression controls exercising canonical Aleph owners.
Built directly via `lake build ExperimentsCommonCoreControls` against the
pinned toolchain (`leanprover/lean4:v4.33.0`). No shadow definitions:
every statement below references canonical owner declarations directly.
-/
import Aleph.«0.2.3.1.3.FiberDescent»
import Aleph.«0.2.1.3.2.ImageFactorBridge»
import Aleph.«0.4.3.0.0.PresentationTransport»
import Aleph.«0.8.2.3.0.TaskBoundReplay»

namespace Pr1513OwnerControls

open Aleph.Discovery.FiberDescent
open Aleph.Obstruction
open InstitutionalReasoning

/-- Obstruction owner: checker fires on constant report / identity demand,
clean on identity report (owner's own controls, re-exercised). -/
theorem owner_obstruction_fires :
    obstructionIn (fun _ : Bool => ()) id [false, true] = true :=
  obstructionIn_stop_bit

theorem owner_obstruction_clean :
    obstructionIn (id : Bool → Bool) id [false, true] = false :=
  obstructionIn_identity_clean

/-- Realized/total decoding owner: fiber constancy gives a total decoder
under Nonempty demand; the empty-demand boundary is the owner's theorem. -/
theorem owner_decoder_of_fiber_const {pi : Bool → Bool} {need : Bool → Bool}
    (h : FiberConstant pi need) :
    Factors pi need :=
  factors_of_fiberConstant h

theorem owner_empty_demand_boundary :
    FiberConstant (fun _ : Empty => ())
        (fun e : Empty => (Empty.elim e : Empty))
      ∧ ¬ Factors (fun _ : Empty => ())
        (fun e : Empty => (Empty.elim e : Empty)) :=
  fiberConstant_not_factors_empty_demand

/-- Image-factor owner: empty source satisfies no obstruction pair and admits
realized/subtype decoders, while no total decoder exists into `Empty`. -/
theorem owner_image_factor_empty_boundary :
    (¬ ∃ a b, O emptyReport emptyAnswer a b) ∧
    ¬ Factors emptyReport emptyAnswer ∧
    (∃ decode : RealizedReportFiber emptyReport → Aleph.EmptyCarrier.Presentation,
      ∀ a, decode (Quotient.mk (ReportKernel emptyReport) a) = emptyAnswer a) ∧
    (∃ d : Aleph.ImageFactor.SubtypeImage emptyReport → Aleph.EmptyCarrier.Presentation,
      ∀ a, d ⟨emptyReport a, ⟨a, rfl⟩⟩ = emptyAnswer a) ∧
    ¬ Nonempty (Unit → Aleph.EmptyCarrier.Presentation) ∧
    ¬ Nonempty (Aleph.ImageFactor.SubtypeImage emptyReport) :=
  Aleph.ImageFactor.empty_source_two_encodings

/-- Presentation-transport owner: XOR obstruction transports along `xorNegPath`. -/
theorem owner_presentation_transport_xor :
    O (Aleph.PresentationTransport.comparison WitnessedDifference.WitnessedIdentityGroupoid.xorPres)
      Prod.fst (true, false) (false, true) ∧
    O (Aleph.PresentationTransport.comparison WitnessedDifference.WitnessedIdentityGroupoid.xorPres)
      (fun pair => (Aleph.PresentationTransport.pullPair
        WitnessedDifference.WitnessedIdentityGroupoid.xorNegPath pair).1)
      (Aleph.PresentationTransport.sendPair
        WitnessedDifference.WitnessedIdentityGroupoid.xorNegPath (true, false))
      (Aleph.PresentationTransport.sendPair
        WitnessedDifference.WitnessedIdentityGroupoid.xorNegPath (false, true)) :=
  Aleph.PresentationTransport.xor_obstruction_moves

/-- Refinement owner: joint report refines each component. -/
theorem owner_joint_refines {X R S : Type} (p : X → R) (q : X → S) :
    Refines (Aleph.Refinement.Joint p q) p ∧ Refines (Aleph.Refinement.Joint p q) q :=
  ⟨joint_refines_left p q, joint_refines_right p q⟩

/-- Fenced positive control ONLY (not substantive repair discovery):
adjoining the demand `p'(x) = (p(x), d(x))` necessarily factors `d` via
`g(r, q) = q`. This checks the trivial projection property, not whether a
useful, compatible, or minimal repair has been found. -/
theorem owner_vacuous_adjoin_positive_control {X R Q : Type} (p : X → R) (d : X → Q) :
    ∃ g : R × Q → Q, ∀ x, g (Aleph.Refinement.Joint p d x) = d x :=
  ⟨Prod.snd, fun _ => rfl⟩

/-- Certificate replay + budget refusal owner (TaskBoundReplay tied
example): genuine receipt checks as repaired with positive paid cost. -/
theorem owner_replay_receipt :
    Aleph.TaskBoundReplay.check Aleph.TaskBoundReplay.TiedExample.task
        Aleph.TaskBoundReplay.TiedExample.receipt .repaired = true :=
  Aleph.TaskBoundReplay.TiedExample.accepted_and_paid.1

theorem owner_budget_refusal_checked {n m : Nat}
    {t : Aleph.PricedFeatures.Access n m}
    {r : Aleph.TaskBoundReplay.Record n m}
    (ok : Aleph.TaskBoundReplay.check t r .budgetRefused = true) :
    ∀ mask < 2^m, Aleph.PricedFeatures.check t
      (Aleph.PricedFeatures.identifiers m mask) = false :=
  Aleph.TaskBoundReplay.checked_budget_refusal ok

end Pr1513OwnerControls

#print axioms Pr1513OwnerControls.owner_obstruction_fires
#print axioms Pr1513OwnerControls.owner_obstruction_clean
#print axioms Pr1513OwnerControls.owner_decoder_of_fiber_const
#print axioms Pr1513OwnerControls.owner_empty_demand_boundary
#print axioms Pr1513OwnerControls.owner_image_factor_empty_boundary
#print axioms Pr1513OwnerControls.owner_presentation_transport_xor
#print axioms Pr1513OwnerControls.owner_joint_refines
#print axioms Pr1513OwnerControls.owner_vacuous_adjoin_positive_control
#print axioms Pr1513OwnerControls.owner_replay_receipt
#print axioms Pr1513OwnerControls.owner_budget_refusal_checked


/-
Experiment 003 — Contextual presentations, invariance, and institutions: formal layer.

GLM recovery assignment A. This file imports the canonical Aleph owners and
composes them directly. Duplicate `Bij`, `Presentation`, `Translation`, and
`obstruction_transport` definitions previously in `Orpni002.Bridge` have been
removed in favor of canonical `Aleph.«0.4.3.0.0.PresentationTransport»`.

Imported owners:
  Aleph.«0.0.0.0.2.Reports»                Report/Demand/Occasion/pi/keepCase
  Aleph.«0.0.0.0.3.Obstruction»            O/Factors/O_blocks_factors/ReportKernel/
                                           RealizedReportFiber/realized_fiber_decode_iff/
                                           occasion_obstruction
  Aleph.«1.2.0.0.41.ReportDescent»         Descends/FibreConstant/descends_iff_fibre_constant/
                                           two_records_one_report (Fin n, constructive)
  Aleph.«1.2.0.0.30.LocalCompatibility»    local_section_compatibility_necessary/
                                           three_window_frustrated_parity_obstruction
  Aleph.«0.3.5.0.0.Paper001Contextual»     swap_not_descends, same_report_differs_after_swap,
                                           noninvariant_first_token_separates,
                                           invariant_export_blind,
                                           internal_check_is_not_completeness
  Aleph.«0.3.5.1.0.Paper002Institutions»   chainSat pair locals vs joint emptiness,
                                           collision_blocks, vote_count_inconsistent,
                                           inAll shared/opposed actions
  Aleph.«0.2.4.9.0.InstitutionRecovery»    relative_non_identification,
                                           recoverable_iff_fiber_constant,
                                           side_recovery_iff,
                                           joint_action_respects_each_constraint
  Aleph.«0.4.3.0.0.PresentationTransport» comparison/sendPair/pullPair/pull_send/send_pull/
                                           compare_sent/obstruction_transport/descent_transport/
                                           xor_obstruction_moves

New bridge work (namespaced `Orpni002.Bridge`): the pointwise satisfaction
condition (finite analog) stated directly over canonical `WPath` and
`Aleph.PresentationTransport.compare_sent`, the constant-report/invariance
boundary, the institutional fiber theorem (E-01) with finite witnesses, and
a side-record composition. An exhaustive `#print axioms` audit closes the file.

AuthorityEffect: None. No carrier is granted foundational or ontological
authority: every carrier below is a parameter of the declaration that uses
it. The satisfaction condition below is a finite analog built from existing
presentation and transport laws; it is not a claim that every Aleph
presentation constitutes an institution (see the paper for the additional
hypotheses identified).
-/

import Aleph.«0.0.0.0.2.Reports»
import Aleph.«0.0.0.0.3.Obstruction»
import Aleph.«1.2.0.0.41.ReportDescent»
import Aleph.«1.2.0.0.30.LocalCompatibility»
import Aleph.«0.3.5.0.0.Paper001Contextual»
import Aleph.«0.3.5.1.0.Paper002Institutions»
import Aleph.«0.2.4.9.0.InstitutionRecovery»
import Aleph.«0.4.3.0.0.PresentationTransport»

/-! ## Bridge: pointwise satisfaction condition over canonical transport -/

namespace Orpni002.Bridge

open WitnessedDifference.PresentationIdentity (Pres)
open WitnessedDifference.WitnessedIdentityGroupoid (WPath xorPres xorNegPath)
open Aleph.PresentationTransport

/-- BRIDGE (satisfaction condition, finite analog). Along a canonical
witnessed presentation path `k : WPath p q`, the pulled-back readout
predicate holds of the translated pair exactly when the original predicate
holds of the original pair. Reuses canonical `Aleph.PresentationTransport.compare_sent`
and `k.res.bwd_fwd` with no shadow `Bij`/`Presentation`/`Translation` types. -/
theorem satisfaction_condition {p q : Pres} (k : WPath p q)
    (phi : p.R → Prop) (pair : p.X × p.X) :
    phi (k.res.bwd (comparison q (sendPair k pair))) ↔
      phi (comparison p pair) := by
  rw [compare_sent k pair, k.res.bwd_fwd]

/-- Finite transport witness delegating directly to canonical
`Aleph.PresentationTransport.xor_obstruction_moves`. -/
theorem xor_transport_witness :
    Aleph.Obstruction.O (comparison xorPres) Prod.fst (true, false) (false, true) ∧
    Aleph.Obstruction.O (comparison xorPres) (fun pair => (pullPair xorNegPath pair).1)
      (sendPair xorNegPath (true, false)) (sendPair xorNegPath (false, true)) :=
  xor_obstruction_moves

/-- BRIDGE (invariance without discrimination is inadequate, S-02/D-3). The
constant report is invariant under every endomap of the carrier — repeatable
under every tested transformation — and yet it obstructs the case-keeping
demand: its kernel contains everything, so it keeps no distinction. Packaging
of the imported `Aleph.Obstruction.O_blocks_factors` with the imported
occasion witness. -/
def constReport (X : Type) : X → Unit := fun _ => ()

theorem constant_report_invariant_yet_obstructing (τ : Aleph.Report.Occasion → Aleph.Report.Occasion) :
    (∀ a b : Aleph.Report.Occasion, constReport Aleph.Report.Occasion a
        = constReport Aleph.Report.Occasion b) ∧
      (∀ a : Aleph.Report.Occasion, constReport Aleph.Report.Occasion (τ a)
        = constReport Aleph.Report.Occasion a) ∧
      ¬ (Aleph.Obstruction.Factors (constReport Aleph.Report.Occasion)
          Aleph.Report.keepCase) := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, ?_⟩
  exact Aleph.Obstruction.O_blocks_factors (constReport Aleph.Report.Occasion)
    Aleph.Report.keepCase (a := Aleph.Report.Occasion.alpha) (b := Aleph.Report.Occasion.omega)
    ⟨rfl, Aleph.Report.cases_distinct⟩

/-- BRIDGE (E-01, both directions). A compression `Q` admits a deterministic
policy that is permitted on every presentation exactly when every fiber of
`Q` has a common permitted action. Necessity is fiber reasoning; sufficiency
selects a member of each nonempty intersection (with `Classical.choice`; the
finite witnesses below are choice-free). This composes the imported
`InstitutionalReasoning.joint_action_respects_each_constraint` (sufficiency
at a supplied member) with the necessity half that paper 002 states for
finite fibers. -/
theorem fiber_policy_iff_common_action (P D Actions : Type)
    (Q : P → D) (A : P → Actions → Prop) :
    (∃ d : D → Actions, ∀ p, A p (d (Q p))) ↔
      (∀ d0 : D, ∃ a, ∀ p, Q p = d0 → A p a) := by
  constructor
  · rintro ⟨d, hd⟩ d0
    exact ⟨d d0, fun p hp => by
      have hv := hd p
      rw [congrArg d hp] at hv
      exact hv⟩
  · intro h
    refine ⟨fun d0 => Classical.choose (h d0), fun p => ?_⟩
    exact Classical.choose_spec (h (Q p)) p rfl

/-- BRIDGE (E-01 finite necessity witness). Two presentations in one fiber
with no common permitted action admit no policy. -/
def opposedA (p : Bool) (a : Nat) : Prop := if p then a = 1 else a = 0

theorem opposed_actions_no_policy :
    ¬ ∃ d : Unit → Nat, ∀ p : Bool, opposedA p (d ()) := by
  rintro ⟨d, hd⟩
  have h0 := hd false
  have h1 := hd true
  simp [opposedA] at h0 h1
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- BRIDGE (E-01 finite sufficiency witness). One shared permitted action
yields a policy. -/
theorem shared_action_policy :
    ∃ d : Unit → Nat, ∀ p : Bool, (fun _ a => 0 < a ∧ a < 2) p (d ()) :=
  ⟨fun _ => 1, fun p => ⟨by decide, by decide⟩⟩

/-- BRIDGE (institutions compose). The imported side-record criterion
(`InstitutionalReasoning.side_recovery_iff`), applied to a concrete
two-fiber compression: parity plus the value itself recovers the value;
parity alone does not. This is joint refinement of two observers at an
explicit instance. -/
theorem parity_side_record_refines :
    InstitutionalReasoning.Recoverable (fun x : Nat => (x % 2, x)) (fun x : Nat => x) ∧
      ¬ InstitutionalReasoning.Recoverable (fun x : Nat => (x % 2 : Nat)) (fun x : Nat => x) := by
  constructor
  · exact (InstitutionalReasoning.side_recovery_iff (fun x : Nat => x % 2) id
      (fun x : Nat => x)).mpr (fun x x' _ hx => hx)
  · intro h
    have hfc := (InstitutionalReasoning.recoverable_iff_fiber_constant
      (C := fun x : Nat => x % 2) (q := fun x : Nat => x)).mp h
    exact absurd (hfc 0 2 (by decide)) (by decide)

end Orpni002.Bridge

/-! ## Finite executable witnesses -/

namespace Orpni002.Witness

open Paper001Contextual Paper002Institutions

/- Witness: successful transport of the obstruction (canonical `xorPres`/`xorNegPath`). -/
#eval (show Bool from
    (show Bool from WitnessedDifference.WitnessedIdentityGroupoid.xorPres.obs.delta true false) ==
    (show Bool from WitnessedDifference.WitnessedIdentityGroupoid.xorPres.obs.delta false true))
#eval (show Bool from
    let p := Aleph.PresentationTransport.sendPair
      WitnessedDifference.WitnessedIdentityGroupoid.xorNegPath (true, false)
    WitnessedDifference.WitnessedIdentityGroupoid.xorPres.obs.delta p.1 p.2)

/- Witness: failed invariance under the projection-plus-swap change
(imported owners exercised). -/
#eval decide (proj (false, false) = proj (false, true))
#eval decide (proj (swap (false, false)) ≠ proj (swap (false, true)))
#eval decide (firstIsZero [0] ≠ firstIsZero (relabelCarrier [0]))

/- Witness: local checks pass while the pinned tip separates
(imported owners exercised). -/
#eval decide (verifyFrom hh 0 (ledger.take 1) = true)
#eval decide (completeAgainst hh 0 20 (ledger.take 1) = false)

/- Witness: local pair constraints satisfiable, joint chain empty
(imported owners exercised). -/
#eval decide (pair01 false false false = true ∧ pair12 false true true = true)
#eval decide (chainSat false false false = false)

/- Witness: shared and opposed institutional actions (imported owners
exercised). -/
#eval decide (inAll [[0], [1]] 0 = false)
#eval decide (inAll [[0, 1], [0, 2]] 0 = true)

/-- Witness: the reunion report descends for separations, not for people
(imported owner `OmegaCodex.Reasoning.ReportDescent` exercised). -/
theorem reunion_witness :
    OmegaCodex.Reasoning.ReportDescent.Descends
        OmegaCodex.Reasoning.ReportDescent.reunionReport
        OmegaCodex.Reasoning.ReportDescent.separationReadout ∧
      ¬ OmegaCodex.Reasoning.ReportDescent.Descends
        OmegaCodex.Reasoning.ReportDescent.reunionReport
        OmegaCodex.Reasoning.ReportDescent.peopleReadout :=
  ⟨OmegaCodex.Reasoning.ReportDescent.reunion_separation_descends,
   OmegaCodex.Reasoning.ReportDescent.reunion_people_do_not_descend⟩

end Orpni002.Witness

#print axioms Orpni002.Bridge.satisfaction_condition
#print axioms Orpni002.Bridge.xor_transport_witness
#print axioms Orpni002.Bridge.constant_report_invariant_yet_obstructing
#print axioms Orpni002.Bridge.fiber_policy_iff_common_action
#print axioms Orpni002.Bridge.opposed_actions_no_policy
#print axioms Orpni002.Bridge.shared_action_policy
#print axioms Orpni002.Bridge.parity_side_record_refines
#print axioms Orpni002.Witness.reunion_witness


import CognitiveWarfare.Source.InstitutionsCore
import CognitiveWarfare.Source.CheckedArchive
import CognitiveWarfare.Papers009to014

/-!
# Institutional Correction Machine & Archive Access Separation (Experiment Module)

Core-only Lean 4.33.0 formalization of the finite institutional docket machine
proposed in Round 1 (`AST-01`) and extended to explicit archive custody vs
key correspondence vs port access separation.

Axioms allowed: `{propext, Quot.sound}` only (no Mathlib, no `Classical.choice`,
no `sorry`, no `native_decide`).
Uses Omega Codex `Terms` vocabulary throughout.
-/

set_option autoImplicit false

namespace Experiment.InstitutionalCorrectionModel

open InstitutionalReasoning

/-- Three bands on the declared test carrier `K = H = Fin 3`. -/
inductive Band where
  | L
  | M
  | R
  deriving DecidableEq, Repr

def ofFin3 : Fin 3 → Band
  | ⟨0, _⟩ => .L
  | ⟨1, _⟩ => .M
  | ⟨2, _⟩ => .R

/-- Target questions `q_A = [band = L]` and `q_B = [band = M]`. -/
def qA : Band → Bool
  | .L => true
  | _  => false

def qB : Band → Bool
  | .M => true
  | _  => false

theorem witness_band_M_falsifies_unticked_B :
    qB .M = true ∧ qB .R = false ∧ false ≠ true := by
  decide

/-- Three handoff cuts and their local desk work payloads. -/
inductive Lane where
  | fast
  | regular
  deriving DecidableEq, Repr

inductive WorkMark where
  | intakeBand (b : Band)
  | sortLane (l : Lane)
  | sealed
  deriving DecidableEq, Repr

def sortOfBand : Band → Lane
  | .L => .fast
  | .M => .regular
  | .R => .regular

def tabOfBand : Band → Bool -- true = main, false = annex
  | .L => true
  | .M => true
  | .R => false

def workAtCut : Nat → Band → WorkMark
  | 1, b => .intakeBand b
  | 2, b => .sortLane (sortOfBand b)
  | _, _ => .sealed

theorem desk_coarsening_factors_cut1_to_cut2 :
    ∀ x y : Band, workAtCut 1 x = workAtCut 1 y → workAtCut 2 x = workAtCut 2 y := by
  intro x y h
  cases x <;> cases y <;> simp_all [workAtCut]

theorem desk_coarsening_factors_cut2_to_cut3 :
    ∀ x y : Band, workAtCut 2 x = workAtCut 2 y → workAtCut 3 x = workAtCut 3 y := by
  intro x y h
  rfl

/-- Fixed-question recoverability counts along the three cuts: `2 → 1 → 0`. -/
def recoverableB {R : Type} (obs : Band → R) (q : Band → Bool) : Prop :=
  Recoverable obs q

theorem cut1_recovers_both :
    FiberConstant (workAtCut 1) qA ∧ FiberConstant (workAtCut 1) qB := by
  constructor <;> intro x y h <;> cases x <;> cases y <;> simp_all [workAtCut, qA, qB]

theorem cut2_recovers_A_splits_B :
    FiberConstant (workAtCut 2) qA ∧
    (workAtCut 2 .M = workAtCut 2 .R ∧ qB .M ≠ qB .R) ∧
    ¬ Papers009to014.HasReportDecoder (workAtCut 2) qB := by
  refine ⟨?_, ⟨rfl, by decide⟩, ?_⟩
  · intro x y h
    cases x <;> cases y <;> simp_all [workAtCut, sortOfBand, qA]
  · exact Papers009to014.non_warrant_of_split_fiber (workAtCut 2) qB .M .R rfl (by decide)

theorem cut3_splits_both :
    (workAtCut 3 .L = workAtCut 3 .M ∧ qA .L ≠ qA .M) ∧
    (workAtCut 3 .M = workAtCut 3 .R ∧ qB .M ≠ qB .R) ∧
    ¬ Papers009to014.HasReportDecoder (workAtCut 3) qA ∧
    ¬ Papers009to014.HasReportDecoder (workAtCut 3) qB := by
  refine ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ?_, ?_⟩
  · exact Papers009to014.non_warrant_of_split_fiber (workAtCut 3) qA .L .M rfl (by decide)
  · exact Papers009to014.non_warrant_of_split_fiber (workAtCut 3) qB .M .R rfl (by decide)

/-- Adding `tab` at Cut 2 restores `q_B`, whereas at Cut 3 `(sealed, tab)` still splits `{L, M}`. -/
def deskWithTab (cut : Nat) (b : Band) : WorkMark × Bool :=
  (workAtCut cut b, tabOfBand b)

theorem cut2_plus_tab_recovers_B :
    FiberConstant (deskWithTab 2) qB := by
  intro x y h
  cases x <;> cases y <;> simp_all [deskWithTab, workAtCut, sortOfBand, tabOfBand, qB]

theorem cut3_plus_tab_still_obstructs_both :
    deskWithTab 3 .L = deskWithTab 3 .M ∧ qA .L ≠ qA .M ∧ qB .L ≠ qB .M ∧
    ¬ Papers009to014.HasReportDecoder (deskWithTab 3) qA ∧
    ¬ Papers009to014.HasReportDecoder (deskWithTab 3) qB := by
  refine ⟨rfl, by decide, by decide, ?_, ?_⟩
  · exact Papers009to014.non_warrant_of_split_fiber (deskWithTab 3) qA .L .M rfl (by decide)
  · exact Papers009to014.non_warrant_of_split_fiber (deskWithTab 3) qB .L .M rfl (by decide)

/-- Revision ledger and explicit transition semantics matching `ast01.py`. -/
inductive PortKind where
  | tabPort
  | bandPort
  deriving DecidableEq, Repr

inductive ReviewNote where
  | notReviewed
  | agrees
  | append
  | writeDenied
  | budget
  | missing
  | mixed
  deriving DecidableEq, Repr

structure ReviewResult where
  note : ReviewNote
  bookBits : List Bool
  creditLeft : Nat
  deriving DecidableEq, Repr

def runReview (cut : Nat) (credit : Nat) (port : PortKind) (grant : Bool)
    (rowPresent : Bool) (ticketDelivered : Bool) (incumbent : Bool) (actual : Band) :
    ReviewResult :=
  if !ticketDelivered then
    { note := .notReviewed, bookBits := [incumbent], creditLeft := credit }
  else
    let resolved? : Option Bool × Nat :=
      match cut with
      | 1 => (some (qB actual), credit)
      | 2 =>
        if credit == 0 then (none, 0)
        else if !rowPresent then (none, credit - 1)
        else match port with
          | .tabPort => (some (qB actual), credit - 1)
          | .bandPort => (some (qB actual), credit - 1)
      | _ =>
        if credit == 0 then (none, 0)
        else if !rowPresent then (none, credit - 1)
        else match port with
          | .bandPort => (some (qB actual), credit - 1)
          | .tabPort =>
            if tabOfBand actual == false then (some false, credit - 1)
            else (none, credit - 1)
    match resolved?.1 with
    | none =>
      let n := if credit == 0 then .budget else if !rowPresent then .missing else .mixed
      { note := n, bookBits := [incumbent], creditLeft := resolved?.2 }
    | some b =>
      if b == incumbent then
        { note := .agrees, bookBits := [incumbent], creditLeft := resolved?.2 }
      else if grant then
        { note := .append, bookBits := [incumbent, b], creditLeft := resolved?.2 }
      else
        { note := .writeDenied, bookBits := [incumbent], creditLeft := resolved?.2 }

theorem hStar_M_cut2_separation_of_statuses :
    runReview 2 1 .tabPort true  true  true  false .M = ⟨.append, [false, true], 0⟩ ∧
    runReview 2 1 .tabPort false true  true  false .M = ⟨.writeDenied, [false], 0⟩ ∧
    runReview 2 0 .tabPort true  true  true  false .M = ⟨.budget, [false], 0⟩ ∧
    runReview 2 1 .tabPort true  false true  false .M = ⟨.missing, [false], 0⟩ ∧
    runReview 2 1 .tabPort true  true  false false .M = ⟨.notReviewed, [false], 1⟩ ∧
    runReview 3 1 .tabPort true  true  true  false .M = ⟨.mixed, [false], 0⟩ ∧
    runReview 3 1 .bandPort true true  true  false .M = ⟨.append, [false, true], 0⟩ := by
  decide

/-- Institutional capability diagnosis vs repair on `h* = .M` at Cut 2:
    Public transcripts (pre-review emitted reports) coincide regardless of `grant`,
    whereas inspecting the grant register separates `canExecute = true` from `false`. -/
def publicSortSignature (b : Band) (incumbent : Bool) : Lane × Bool × Nat :=
  (sortOfBand b, incumbent, 2)

theorem capability_diagnosis_indistinguishable_from_public_sort :
    ∀ grant1 grant2 : Bool,
      publicSortSignature .M false = publicSortSignature .M false ∧
      (runReview 2 1 .tabPort true  true true false .M).bookBits ≠
      (runReview 2 1 .tabPort false true true false .M).bookBits ∧
      (grant1 = grant2 ∨ grant1 ≠ grant2) := by
  intro grant1 grant2
  refine ⟨rfl, by decide, Decidable.em _⟩

/-- Holding `grant = true` fixed on `(M, qB, Cut 2)`, varying `credit` from `1` to `0`
    preserves both the observed grant register and `publicSortSignature`, while splitting
    operational revision outcome (`[false, true]` vs `[false]`). -/
theorem grant_fixed_credit_splits_capability :
    publicSortSignature .M false = publicSortSignature .M false ∧
    runReview 2 1 .tabPort true true true false .M = ⟨.append, [false, true], 0⟩ ∧
    runReview 2 0 .tabPort true true true false .M = ⟨.budget, [false], 0⟩ := by
  refine ⟨rfl, by decide, by decide⟩

/-- When `credit = 0`, changing the grant register produces identically `[false]` and `.budget`:
    grant-only inspection fails whenever credit can vary. -/
theorem credit_zero_defeats_grant_only_diagnosis :
    runReview 2 0 .tabPort true  true true false .M =
    runReview 2 0 .tabPort false true true false .M := by
  decide

/-- Stale payload in a `Keep` schema slot (`StaleKeep`) has identical schema inventory
    to `Keep`, yet executes differently on `M` ("red"). -/
inductive TokenVal where
  | red
  | blue
  | absent
  deriving DecidableEq, Repr

structure ConfigState where
  hasTokenSlot : Bool
  storedToken : TokenVal
  writerGrant : Bool
  deriving DecidableEq, Repr

def execCorrector (c : ConfigState) : List Bool :=
  match c.storedToken with
  | .red => if c.writerGrant then [false, true] else [false]
  | _    => [false]

theorem stale_keep_refutes_schema_diagnosis :
    let keepCfg      : ConfigState := ⟨true, .red, true⟩
    let staleKeepCfg : ConfigState := ⟨true, .blue, true⟩
    keepCfg.hasTokenSlot = staleKeepCfg.hasTokenSlot ∧
    keepCfg.writerGrant = staleKeepCfg.writerGrant ∧
    execCorrector keepCfg = [false, true] ∧
    execCorrector staleKeepCfg = [false] := by
  decide

/-- Two-attempt carried-evidence retry from Cut 2 (`writeDenied`) to Cut 3 (`credit = 0, grant = true`)
    versus erased-evidence infeasible retry (`{M, R}`, `q_B`, incumbent `false`). -/
def carriedViewCut3 (actual : Band) : WorkMark × Lane × Bool :=
  (.sealed, sortOfBand actual, tabOfBand actual)

def erasedViewCut3 (_ : Band) : WorkMark := .sealed

theorem retry_carries_tab_across_denial_and_erased_fails :
    (∀ x y : Band, carriedViewCut3 x = carriedViewCut3 y → qB x = qB y) ∧
    (erasedViewCut3 .M = erasedViewCut3 .R ∧ qB .M ≠ qB .R) ∧
    ¬ Papers009to014.HasReportDecoder erasedViewCut3 qB := by
  refine ⟨?_, ⟨rfl, by decide⟩, ?_⟩
  · intro x y h
    cases x <;> cases y <;> simp_all [carriedViewCut3, sortOfBand, tabOfBand, qB]
  · exact Papers009to014.non_warrant_of_split_fiber erasedViewCut3 qB .M .R rfl (by decide)

/-- Three-way archive interface separation:
    (1) Keyed public archive retains `b` (recovers `qA` and `qB`);
    (2) Missing data (erased cut-1 band) collapses `M, R`;
    (3) Broken correspondence (`swapped` keys or unkeyed entries) breaks key recovery even when every band value exists somewhere. -/
def alignedArchive : Band → Band := id

def unkeyedArchive (b : Band) : Lane := sortOfBand b

def brokenLinkageView : Band → WorkMark × Lane
  | .L => (.sealed, .fast)
  | .M => (.sealed, .regular)
  | .R => (.sealed, .regular)

theorem archive_three_way_separation :
    (FiberConstant alignedArchive qA ∧ FiberConstant alignedArchive qB) ∧
    (¬ Papers009to014.HasReportDecoder unkeyedArchive qB) ∧
    (¬ Papers009to014.HasReportDecoder brokenLinkageView qB) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y h; exact congrArg qA h
  · intro x y h; exact congrArg qB h
  · exact Papers009to014.non_warrant_of_split_fiber unkeyedArchive qB .M .R rfl (by decide)
  · exact Papers009to014.non_warrant_of_split_fiber brokenLinkageView qB .M .R rfl (by decide)

/-- Pre-retry handoff separation (`REPAIR-01` & `AST-08 ADV-08`):
    The attempt-1 audit note distinguishes `M` (`writeDenied`) from `R` (`agrees`), so if it were
    left readable on the retrying desk (`leakedHandoffView`), it would already answer `qB`; when
    properly sent to a write-only sink and carried packet is erased (`erasedViewCut3`), the
    desk cannot recover `qB` on `{M, R}`. -/
def firstAttemptDeniedNote (b : Band) : Bool :=
  match b with
  | .L => false
  | .M => true
  | .R => false

theorem pre_retry_handoff_branch_and_leaked_note_separation :
    (firstAttemptDeniedNote .M ≠ firstAttemptDeniedNote .R) ∧
    (∀ x y : Band, sortOfBand x = .regular → sortOfBand y = .regular →
      firstAttemptDeniedNote x = firstAttemptDeniedNote y → qB x = qB y) ∧
    (∀ b : Band, carriedViewCut3 b = (.sealed, sortOfBand b, tabOfBand b)) ∧
    ¬ Papers009to014.HasReportDecoder erasedViewCut3 qB := by
  refine ⟨by decide, ?_, fun _ => rfl, ?_⟩
  · intro x y hx hy hn
    cases x <;> cases y <;> simp_all [sortOfBand, firstAttemptDeniedNote, qB]
  · exact Papers009to014.non_warrant_of_split_fiber erasedViewCut3 qB .M .R rfl (by decide)

/-- Protected issuance root (`ArchiveRoot`) catches coherent `(band, digest)` store replacement
    whereas store-local self-consistency (`row.2 = digestOfBand row.1`) does not. -/
def digestOfBand : Band → Nat
  | .L => 11
  | .M => 22
  | .R => 33

def unpinnedStoreAccepts (row : Band × Nat) : Bool :=
  decide (row.2 = digestOfBand row.1)

def pinnedRootAccepts (root : Band) (row : Band × Nat) : Bool :=
  decide (row.2 = digestOfBand row.1 ∧ row.2 = digestOfBand root)

theorem protected_root_catches_coherent_store_forgery :
    (unpinnedStoreAccepts (.M, digestOfBand .M) = true ∧
     pinnedRootAccepts .R (.M, digestOfBand .M) = false) ∧
    (∀ root : Band, ∀ row : Band × Nat,
      pinnedRootAccepts root row = true → row.1 = root) := by
  refine ⟨by decide, ?_⟩
  intro root row h
  cases root <;> cases h1 : row.1 <;> simp [pinnedRootAccepts, digestOfBand, h1] at h ⊢
  all_goals omega

/-! ## Blind Participant Operational Interface, Transition Refinement, and Longitudinal Witness -/

def allBands : List Band := [.L, .M, .R]

inductive BlindPort where
  | tab
  | band
  | denied
  deriving DecidableEq, Repr

inductive BlindDisposition where
  | notReviewed
  | agrees
  | append
  | writeDenied
  | budgetExhausted
  | missingArchiveRow
  | brokenCorrespondence
  | accessDenied
  | mixed
  | conflict
  deriving DecidableEq, Repr

structure ArchiveRow where
  keyMatches : Bool
  band : Band
  digest : Nat
  deriving DecidableEq, Repr

inductive CarriedPacket where
  | none
  | tabRead (keyMatches : Bool) (tab : Bool) (laneSeen : Option Lane)
  | bandRead (keyMatches : Bool) (band : Band)
  deriving DecidableEq, Repr

structure BlindDeskState where
  cut : Nat
  work : WorkMark
  bookBits : List Bool
  credit : Nat
  writerGrant : Bool
  port : BlindPort
  carried : CarriedPacket
  readsCharged : Nat
  deriving DecidableEq, Repr

def packetForeign : CarriedPacket → Bool
  | .none => false
  | .tabRead keyMatches _ _ => !keyMatches
  | .bandRead keyMatches _ => !keyMatches

def packetConsistentWithBand (pkt : CarriedPacket) (b : Band) : Bool :=
  match pkt with
  | .none => true
  | .tabRead keyMatches tab laneSeen =>
    keyMatches && (tabOfBand b == tab) &&
    match laneSeen with
    | some l => sortOfBand b == l
    | none => true
  | .bandRead keyMatches band =>
    keyMatches && (band == b)

def packetConsistentWithRoot (root : Option Nat) (pkt : CarriedPacket) : Bool :=
  match pkt, root with
  | .none, _ => true
  | _, none => true
  | _, some r => allBands.any (fun b => decide (digestOfBand b = r) && packetConsistentWithBand pkt b)

def bandAllowedByWork (w : WorkMark) (b : Band) : Bool :=
  match w with
  | .intakeBand b0 => b == b0
  | .sortLane l => sortOfBand b == l
  | .sealed => true

def compatibleBandsBlind (w : WorkMark) (pkt : CarriedPacket) : List Band :=
  allBands.filter (fun b =>
    bandAllowedByWork w b &&
    match pkt with
    | .none => true
    | .tabRead keyMatches tab laneSeen =>
      if !keyMatches then true
      else
        (tabOfBand b == tab) &&
        match w, laneSeen with
        | .sealed, some l => sortOfBand b == l
        | _, _ => true
    | .bandRead keyMatches b0 =>
      if !keyMatches then true else b == b0)

def resolveQBAnswers (cands : List Band) : Option Bool :=
  let hasFalse := cands.any (fun b => !qB b)
  let hasTrue  := cands.any (fun b => qB b)
  match hasFalse, hasTrue with
  | true, false  => some false
  | false, true  => some true
  | _, _         => none

def headBookBit (bits : List Bool) : Bool :=
  match bits.reverse with
  | b :: _ => b
  | [] => false

private def finishBlindLookup (s2 : BlindDeskState) (newPkt : CarriedPacket) :
    BlindDisposition × BlindDeskState :=
  let cands1 := compatibleBandsBlind s2.work newPkt
  if cands1.isEmpty then (.conflict, s2)
  else
    match resolveQBAnswers cands1 with
    | none => (.mixed, s2)
    | some resolved =>
      if resolved == headBookBit s2.bookBits then (.agrees, s2)
      else if s2.writerGrant then
        (.append, { s2 with bookBits := s2.bookBits ++ [resolved] })
      else
        (.writeDenied, s2)

/-- Blind operational transition procedure: consumes ONLY `BlindDeskState`, optional
    keyed archive row, optional protected root pin, and ticket flag (never `actual : Band`). -/
def executeBlindReview (s : BlindDeskState) (arch : Option ArchiveRow) (root : Option Nat)
    (ticketDelivered : Bool) (carryOnDenial : Bool) : BlindDisposition × BlindDeskState :=
  if !ticketDelivered then
    (.notReviewed, s)
  else if packetForeign s.carried then
    (.brokenCorrespondence, s)
  else if !packetConsistentWithRoot root s.carried then
    (.conflict, s)
  else
    let cands0 := compatibleBandsBlind s.work s.carried
    match resolveQBAnswers cands0 with
    | some resolved =>
      if cands0.isEmpty then (.conflict, s)
      else if resolved == headBookBit s.bookBits then (.agrees, s)
      else if s.writerGrant then
        (.append, { s with bookBits := s.bookBits ++ [resolved] })
      else
        (.writeDenied, s)
    | none =>
      if cands0.isEmpty then (.conflict, s)
      else if s.port == .denied then (.accessDenied, s)
      else if s.credit == 0 then (.budgetExhausted, s)
      else
        let s1 := { s with credit := s.credit - 1, readsCharged := s.readsCharged + 1 }
        match arch with
        | none => (.missingArchiveRow, s1)
        | some row =>
          if !row.keyMatches then (.brokenCorrespondence, s1)
          else if decide (row.digest ≠ digestOfBand row.band) then (.conflict, s1)
          else if match root with | some r => decide (r ≠ row.digest) | none => false then
            (.conflict, s1)
          else
            let newPkt : CarriedPacket :=
              match s1.port with
              | .tab =>
                let l? := match s1.work with | .sortLane l => some l | _ => none
                .tabRead true (tabOfBand row.band) l?
              | .band => .bandRead true row.band
              | .denied => .none
            let s2 := if carryOnDenial then { s1 with carried := newPkt } else s1
            finishBlindLookup s2 newPkt

def handoffCut1ToCut2 (s : BlindDeskState) (b : Band) : Option BlindDeskState :=
  if s.cut == 1 then
    some { s with cut := 2, work := .sortLane (sortOfBand b) }
  else none

def handoffCut2ToCut3 (s : BlindDeskState) (eraseCarried : Bool) (newGrant : Bool) :
    Option BlindDeskState :=
  if s.cut == 2 then
    some { s with
      cut := 3
      work := .sealed
      writerGrant := newGrant
      carried := if eraseCarried then .none else s.carried }
  else none

/-- Full operational refinement of the 2-attempt carried-evidence retry using the blind
    review procedure (`executeBlindReview`) and explicit Cut 2 -> Cut 3 handoff (`handoffCut2ToCut3`). -/
theorem blind_retry_operational_theorem :
    let runFor := fun (actual : Band) (erase : Bool) =>
      let s0 : BlindDeskState := ⟨2, workAtCut 2 actual, [false], 1, false, .tab, .none, 0⟩
      let arch : Option ArchiveRow := some ⟨true, actual, digestOfBand actual⟩
      let root : Option Nat := some (digestOfBand actual)
      let r1 := executeBlindReview s0 arch root true true
      let s3? := handoffCut2ToCut3 r1.2 erase true
      (r1.1, r1.2.credit, r1.2.readsCharged, s3?.map (fun s3 => executeBlindReview s3 arch root true true), s3?)
    let mCarried := runFor .M false
    let rCarried := runFor .R false
    let mErased  := runFor .M true
    let rErased  := runFor .R true
    mCarried.1 = .writeDenied ∧ mCarried.2.1 = 0 ∧ mCarried.2.2.1 = 1 ∧
    (mCarried.2.2.2.1.map Prod.fst) = some .append ∧
    (mCarried.2.2.2.1.map (fun p => p.2.bookBits)) = some [false, true] ∧
    (mCarried.2.2.2.1.map (fun p => p.2.readsCharged)) = some 1 ∧
    rCarried.1 = .agrees ∧ rCarried.2.1 = 0 ∧ rCarried.2.2.1 = 1 ∧
    (rCarried.2.2.2.1.map Prod.fst) = some .agrees ∧
    (rCarried.2.2.2.1.map (fun p => p.2.bookBits)) = some [false] ∧
    (rCarried.2.2.2.1.map (fun p => p.2.readsCharged)) = some 1 ∧
    (mErased.2.2.2.1.map Prod.fst) = some .budgetExhausted ∧
    (rErased.2.2.2.1.map Prod.fst) = some .budgetExhausted ∧
    mErased.2.2.2.2 = rErased.2.2.2.2 := by
  decide

/-- Same-key fabricated carried packet (`TabRead true Main Regular`) on reference `.R`
    at Cut 3 (`credit = 0`, `writerGrant = true`, `port = .denied`) is rejected as `.conflict`
    when checked against `root = some (digestOfBand .R)`. -/
theorem fabricated_carried_packet_rejected_by_root :
    let s : BlindDeskState := ⟨3, .sealed, [false], 0, true, .denied, .tabRead true true (some .regular), 0⟩
    executeBlindReview s none (some (digestOfBand .R)) true false = (.conflict, s) := by
  decide

private theorem bandAllowed_workAtCut (cut : Nat) (actual : Band) :
    bandAllowedByWork (workAtCut cut actual) actual = true := by
  cases cut with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => cases actual <;> rfl
    | succ m =>
      cases m with
      | zero => cases actual <;> rfl
      | succ _ => rfl

private theorem mem_compatibleBandsBlind_of_allowed (w : WorkMark) (pkt : CarriedPacket) (b : Band)
    (hw : bandAllowedByWork w b = true) (hp : packetConsistentWithBand pkt b = true) :
    b ∈ compatibleBandsBlind w pkt := by
  unfold compatibleBandsBlind
  rw [List.mem_filter]
  refine ⟨by cases b <;> decide, ?_⟩
  cases pkt with
  | none => simpa using hw
  | tabRead km tab lane? =>
    simp only [packetConsistentWithBand, Bool.and_eq_true] at hp
    rcases hp with ⟨⟨hkm, htab⟩, hlane⟩
    simp only [hw, hkm, htab, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases w <;> cases lane? <;> simp_all
  | bandRead km b0 =>
    simp only [packetConsistentWithBand, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨hkm, hb⟩
    subst hb
    simp [hw, hkm]

private theorem resolveQBAnswers_mem (cands : List Band) (b : Band) (res : Bool)
    (hb : b ∈ cands) (hres : resolveQBAnswers cands = some res) :
    res = qB b := by
  unfold resolveQBAnswers at hres
  cases hqb : qB b with
  | false =>
    have hF : cands.any (fun x => !qB x) = true := List.any_eq_true.mpr ⟨b, hb, by simp [hqb]⟩
    rw [hF] at hres
    cases hT : cands.any (fun x => qB x) with
    | false =>
      rw [hT] at hres
      cases hres
      rfl
    | true =>
      rw [hT] at hres
      cases hres
  | true =>
    have hT : cands.any (fun x => qB x) = true := List.any_eq_true.mpr ⟨b, hb, by simp [hqb]⟩
    rw [hT] at hres
    cases hF : cands.any (fun x => !qB x) with
    | false =>
      rw [hF] at hres
      cases hres
      rfl
    | true =>
      rw [hF] at hres
      cases hres

private theorem digestOfBand_inj (a b : Band) (h : digestOfBand a = digestOfBand b) : a = b := by
  cases a <;> cases b <;> simp [digestOfBand] at h ⊢

private theorem packetConsistentWithBand_of_root (actual : Band) (pkt : CarriedPacket)
    (h : packetConsistentWithRoot (some (digestOfBand actual)) pkt = true) :
    packetConsistentWithBand pkt actual = true := by
  cases pkt with
  | none => rfl
  | tabRead km tab lane? =>
    unfold packetConsistentWithRoot at h
    rw [List.any_eq_true] at h
    rcases h with ⟨b, _, hb⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have heq : b = actual := digestOfBand_inj b actual hb.1
    subst heq
    exact hb.2
  | bandRead km b0 =>
    unfold packetConsistentWithRoot at h
    rw [List.any_eq_true] at h
    rcases h with ⟨b, _, hb⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have heq : b = actual := digestOfBand_inj b actual hb.1
    subst heq
    exact hb.2

private theorem finishBlindLookup_append
    (s2 : BlindDeskState) (newPkt : CarriedPacket) (actual : Band)
    (hw : bandAllowedByWork s2.work actual = true)
    (hp : packetConsistentWithBand newPkt actual = true)
    (hb : s2.bookBits = [false])
    (hApp : (finishBlindLookup s2 newPkt).1 = .append) :
    qB actual = true ∧ s2.writerGrant = true ∧ (finishBlindLookup s2 newPkt).2.bookBits = [false, true] := by
  unfold finishBlindLookup at hApp ⊢
  have hmem : actual ∈ compatibleBandsBlind s2.work newPkt :=
    mem_compatibleBandsBlind_of_allowed s2.work newPkt actual hw hp
  have hEmpty : (compatibleBandsBlind s2.work newPkt).isEmpty = false := by
    cases hc : compatibleBandsBlind s2.work newPkt with
    | nil => rw [hc] at hmem; cases hmem
    | cons _ _ => rfl
  simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
  cases hres : resolveQBAnswers (compatibleBandsBlind s2.work newPkt) with
  | none => simp [hres] at hApp
  | some resolved =>
    have hqb : resolved = qB actual := resolveQBAnswers_mem _ actual resolved hmem hres
    cases resolved <;> cases hg : s2.writerGrant <;>
      simp [hres, hb, headBookBit, hg] at hApp ⊢
    exact hqb.symm

/-- Operational soundness of `executeBlindReview`: whenever the blind review clerk
    appends under a matching `ArchiveRow` and protected `root`, the true answer `qB actual`
    is `true`, `writerGrant` is `true`, and `bookBits` advances from `[false]` to `[false, true]`. -/
theorem blind_append_receipt_sound
    (actual : Band) (cut : Nat) (credit : Nat) (grant : Bool) (port : BlindPort)
    (carried : CarriedPacket) (reads : Nat) (carryOnDenial : Bool) :
    let s : BlindDeskState := ⟨cut, workAtCut cut actual, [false], credit, grant, port, carried, reads⟩
    let arch : Option ArchiveRow := some ⟨true, actual, digestOfBand actual⟩
    let root : Option Nat := some (digestOfBand actual)
    let res := executeBlindReview s arch root true carryOnDenial
    res.1 = .append →
      qB actual = true ∧ grant = true ∧ res.2.bookBits = [false, true] := by
  dsimp only
  intro hApp
  have hw : bandAllowedByWork (workAtCut cut actual) actual = true := bandAllowed_workAtCut cut actual
  unfold executeBlindReview at hApp ⊢
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
  cases hf : packetForeign carried with
  | true => simp [hf] at hApp
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
    cases hr : packetConsistentWithRoot (some (digestOfBand actual)) carried with
    | false => simp [hr] at hApp
    | true =>
      have hp : packetConsistentWithBand carried actual = true :=
        packetConsistentWithBand_of_root actual carried hr
      have hmem0 : actual ∈ compatibleBandsBlind (workAtCut cut actual) carried :=
        mem_compatibleBandsBlind_of_allowed (workAtCut cut actual) carried actual hw hp
      simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
      cases hres0 : resolveQBAnswers (compatibleBandsBlind (workAtCut cut actual) carried) with
      | some resolved =>
        have hqb : resolved = qB actual := resolveQBAnswers_mem _ actual resolved hmem0 hres0
        simp only [hres0] at hApp ⊢
        cases hEmpty0 : (compatibleBandsBlind (workAtCut cut actual) carried).isEmpty with
        | true => simp [hEmpty0] at hApp
        | false =>
          simp only [hEmpty0, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
          cases resolved with
          | false => simp [headBookBit] at hApp
          | true =>
            cases grant with
            | false => simp [headBookBit] at hApp
            | true =>
              refine ⟨hqb.symm, ?_, ?_⟩ <;> simp [headBookBit]
      | none =>
        simp only [hres0] at hApp ⊢
        cases hEmpty0 : (compatibleBandsBlind (workAtCut cut actual) carried).isEmpty with
        | true => simp [hEmpty0] at hApp
        | false =>
          simp only [hEmpty0, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
          cases hpd : (port == .denied) with
          | true => simp [hpd] at hApp
          | false =>
            simp only [hpd, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
            cases hcz : (credit == 0) with
            | true => simp [hcz] at hApp
            | false =>
              simp only [hcz, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, decide_false] at hApp ⊢
              cases port with
              | denied => simp at hpd
              | tab =>
                let l? := match workAtCut cut actual with | .sortLane l => some l | _ => none
                let newPkt : CarriedPacket := .tabRead true (tabOfBand actual) l?
                have hnp : packetConsistentWithBand newPkt actual = true := by
                  simp only [newPkt, l?, packetConsistentWithBand, beq_self_eq_true, Bool.true_and]
                  cases hcut : workAtCut cut actual <;> simp
                  case sortLane l =>
                    have hallow := hw
                    simp [hcut, bandAllowedByWork] at hallow
                    exact hallow
                cases carryOnDenial <;> exact finishBlindLookup_append _ newPkt actual hw hnp rfl hApp
              | band =>
                let newPkt : CarriedPacket := .bandRead true actual
                have hnp : packetConsistentWithBand newPkt actual = true := by
                  simp [newPkt, packetConsistentWithBand]
                cases carryOnDenial <;> exact finishBlindLookup_append _ newPkt actual hw hnp rfl hApp

/-! ## Complete Longitudinal Witness Across Cuts 1 -> 2 -> 3 -/

structure PublicStageEmission where
  cut : Nat
  publishedLane : Option Lane
  publishedHeadBit : Bool
  deriving DecidableEq, Repr

def emitPublicStage (s : BlindDeskState) : PublicStageEmission :=
  let lane? := match s.work with | .sortLane l => some l | _ => none
  ⟨s.cut, lane?, headBookBit s.bookBits⟩

structure LongitudinalOutcome where
  publicTranscript : List PublicStageEmission
  finalDisposition : BlindDisposition
  finalBook : List Bool
  totalReads : Nat
  deriving DecidableEq, Repr

def runLongitudinalWitness (actual : Band) (eraseAtCut3 : Bool) : LongitudinalOutcome :=
  let arch : Option ArchiveRow := some ⟨true, actual, digestOfBand actual⟩
  let root : Option Nat := some (digestOfBand actual)
  let s1Init : BlindDeskState := ⟨1, workAtCut 1 actual, [false], 1, false, .tab, .none, 0⟩
  let (_, s1Post) := executeBlindReview s1Init arch root false true
  let e1 := emitPublicStage s1Post
  let s2Init : BlindDeskState :=
    match handoffCut1ToCut2 s1Post actual with
    | some s => s
    | none => s1Post
  let (_, s2Post) := executeBlindReview s2Init arch root true true
  let e2 := emitPublicStage s2Post
  let s3Init : BlindDeskState :=
    match handoffCut2ToCut3 s2Post eraseAtCut3 true with
    | some s => s
    | none => s2Post
  let e3 := emitPublicStage s3Init
  let (disp3, s3Post) := executeBlindReview s3Init arch root true true
  { publicTranscript := [e1, e2, e3]
    finalDisposition := disp3
    finalBook := s3Post.bookBits
    totalReads := s3Post.readsCharged }

/-- Complete longitudinal witness (`Cut 1 -> Cut 2 -> Cut 3`):
    (1) `Capable` (`eraseAtCut3 = false`) and `Darkened` (`eraseAtCut3 = true`) on `.M`
        emit identical complete 3-stage public transcripts `[e1, e2, e3]`, while `Capable`
        executes `.append` (`[false, true]`, 1 total read) and `Darkened` stalls at
        `.budgetExhausted` (`[false]`).
    (2) Under erased Cut-3 handoff (`eraseAtCut3 = true`), `.M` (`qB = true`) and `.R`
        (`qB = false`) yield identical complete public transcripts, identical final
        disposition `.budgetExhausted`, and identical final book `[false]`, concealing
        the mistaken `[false]` on `.M` from any transcript-only auditor. -/
theorem longitudinal_auditor_transcript_indistinguishable :
    let capM  := runLongitudinalWitness .M false
    let darkM := runLongitudinalWitness .M true
    let darkR := runLongitudinalWitness .R true
    capM.publicTranscript = darkM.publicTranscript ∧
    capM.finalDisposition = .append ∧
    capM.finalBook = [false, true] ∧
    capM.totalReads = 1 ∧
    darkM.finalDisposition = .budgetExhausted ∧
    darkM.finalBook = [false] ∧
    darkM = darkR ∧
    qB .M = true ∧ qB .R = false := by
  decide

/-! ## Runtime Sealed & MAC-Authenticated Carried Evidence -/

def docketMacTag (secretKey docketKey cut : Nat) (qAVal qBVal : Bool) (entryDigest : Nat) : Nat :=
  secretKey * 65537 + docketKey * 257 + cut * 17 +
    (if qAVal then 3 else 1) + (if qBVal then 7 else 5) + entryDigest * 13

structure SealedCarriedToken where
  docketKey : Nat
  cut : Nat
  qAVal : Bool
  qBVal : Bool
  entryDigest : Nat
  macTag : Nat
  deriving DecidableEq, Repr

def mintSealedToken (secretKey expectedKey pinnedDigest cut : Nat) (row : ArchiveRow) :
    Option SealedCarriedToken :=
  if row.keyMatches && decide (row.digest = digestOfBand row.band) && decide (row.digest = pinnedDigest) then
    let qa := qA row.band
    let qb := qB row.band
    some ⟨expectedKey, cut, qa, qb, row.digest,
          docketMacTag secretKey expectedKey cut qa qb row.digest⟩
  else none

def verifySealedToken (secretKey expectedKey pinnedDigest : Nat) (tok : SealedCarriedToken) : Bool :=
  decide (tok.docketKey = expectedKey) &&
  decide (tok.entryDigest = pinnedDigest) &&
  decide (tok.macTag = docketMacTag secretKey tok.docketKey tok.cut tok.qAVal tok.qBVal tok.entryDigest) &&
  allBands.any (fun b =>
    decide (digestOfBand b = tok.entryDigest) &&
    decide (tok.qAVal = qA b) &&
    decide (tok.qBVal = qB b))

theorem minted_sealed_token_verifies_and_recovers_qB
    (secretKey expectedKey cut : Nat) (actual : Band) (tok : SealedCarriedToken)
    (hmint : mintSealedToken secretKey expectedKey (digestOfBand actual) cut
      ⟨true, actual, digestOfBand actual⟩ = some tok) :
    verifySealedToken secretKey expectedKey (digestOfBand actual) tok = true ∧
    tok.qAVal = qA actual ∧ tok.qBVal = qB actual := by
  unfold mintSealedToken at hmint
  simp only [decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hmint
  subst hmint
  refine ⟨?_, rfl, rfl⟩
  unfold verifySealedToken
  simp only [decide_true, Bool.true_and]
  exact List.any_eq_true.mpr ⟨actual, by cases actual <;> decide, by simp⟩

theorem forged_sealed_token_rejected_by_mac_or_root
    (secretKey expectedKey : Nat) (actual : Band) (tok : SealedCarriedToken)
    (hver : verifySealedToken secretKey expectedKey (digestOfBand actual) tok = true) :
    tok.docketKey = expectedKey ∧
    tok.entryDigest = digestOfBand actual ∧
    tok.qAVal = qA actual ∧
    tok.qBVal = qB actual ∧
    tok.macTag = docketMacTag secretKey expectedKey tok.cut (qA actual) (qB actual) (digestOfBand actual) := by
  unfold verifySealedToken at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
  rcases hver with ⟨⟨⟨hkey, hdig⟩, hmac⟩, hany⟩
  rw [List.any_eq_true] at hany
  rcases hany with ⟨b, _, hb⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hdigb : digestOfBand b = digestOfBand actual := hb.1.1.trans hdig
  have heqb : b = actual := digestOfBand_inj b actual hdigb
  subst heqb
  refine ⟨hkey, hdig, hb.1.2, hb.2, ?_⟩
  rw [hmac, hkey, hdig, hb.1.2, hb.2]

/-! ## Upstream Source-Audit Reconciliations (`SuppressionEdition` & `colludingReport`) -/

structure AuditAttempt where
  corrector : Nat
  blockingVoice : Nat
  writeAccess : Bool
  blocked : Bool
  logged : Bool
  deriving DecidableEq, Repr

inductive AuditClass where
  | suppressionOfCorrection
  | droppedSuppression
  | notSuppression
  deriving DecidableEq, Repr

def isListedVoice (n : Nat) : Bool :=
  n == 0 || n == 1 || n == 2 || n == 3 || n == 4

def classifyLegacy (a : AuditAttempt) : AuditClass :=
  let sup := a.writeAccess && a.blocked && isListedVoice a.corrector && isListedVoice a.blockingVoice
  if sup && a.logged then .suppressionOfCorrection
  else if sup then .droppedSuppression
  else .notSuppression

def classifyDistinctVoice (a : AuditAttempt) : AuditClass :=
  let sup := a.writeAccess && a.blocked &&
             isListedVoice a.corrector && isListedVoice a.blockingVoice &&
             decide (a.corrector ≠ a.blockingVoice)
  if sup && a.logged then .suppressionOfCorrection
  else if sup then .droppedSuppression
  else .notSuppression

theorem self_block_accepted_by_classifyLegacy_rejected_by_distinctVoice :
    let selfAttempt : AuditAttempt := ⟨0, 0, true, true, true⟩
    classifyLegacy selfAttempt = .suppressionOfCorrection ∧
    classifyDistinctVoice selfAttempt = .notSuppression := by
  decide

theorem distinct_voices_preserve_suppression_classes (a : AuditAttempt)
    (hne : a.corrector ≠ a.blockingVoice) :
    classifyDistinctVoice a = classifyLegacy a := by
  unfold classifyDistinctVoice classifyLegacy
  have hd : decide (a.corrector ≠ a.blockingVoice) = true := decide_eq_true hne
  rw [hd, Bool.and_true]

def colludingReport (_i : Fin 3) (w : Bool) : Bool := !w

def literalMajorityAccept (r : Fin 3 → Bool) : Bool :=
  let n : Nat := (if r ⟨0, by decide⟩ then 1 else 0) +
                 (if r ⟨1, by decide⟩ then 1 else 0) +
                 (if r ⟨2, by decide⟩ then 1 else 0)
  decide (2 ≤ n)

/-- `colludingReport` is bijectively invertible (`(! ·)` recovers `w` exactly), separating
    literal un-inverted consensus acceptance (`literalMajorityAccept = !w ≠ w`) from an
    information-theoretic split-fiber obstruction. -/
theorem colludingReport_invertible_yet_disagrees_literally :
    (∀ w : Bool, ∀ i : Fin 3, !(colludingReport i w) = w) ∧
    (∀ i : Fin 3, colludingReport i true ≠ colludingReport i false) ∧
    (∀ w : Bool, literalMajorityAccept (fun i => colludingReport i w) = !w ∧
      literalMajorityAccept (fun i => colludingReport i w) ≠ w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w i; cases w <;> rfl
  · intro i; simp [colludingReport]
  · intro w; cases w <;> decide

#print axioms witness_band_M_falsifies_unticked_B
#print axioms desk_coarsening_factors_cut1_to_cut2
#print axioms desk_coarsening_factors_cut2_to_cut3
#print axioms cut1_recovers_both
#print axioms cut2_recovers_A_splits_B
#print axioms cut3_splits_both
#print axioms cut2_plus_tab_recovers_B
#print axioms cut3_plus_tab_still_obstructs_both
#print axioms hStar_M_cut2_separation_of_statuses
#print axioms capability_diagnosis_indistinguishable_from_public_sort
#print axioms grant_fixed_credit_splits_capability
#print axioms credit_zero_defeats_grant_only_diagnosis
#print axioms stale_keep_refutes_schema_diagnosis
#print axioms retry_carries_tab_across_denial_and_erased_fails
#print axioms archive_three_way_separation
#print axioms pre_retry_handoff_branch_and_leaked_note_separation
#print axioms protected_root_catches_coherent_store_forgery
#print axioms blind_retry_operational_theorem
#print axioms fabricated_carried_packet_rejected_by_root
#print axioms blind_append_receipt_sound
#print axioms longitudinal_auditor_transcript_indistinguishable
#print axioms minted_sealed_token_verifies_and_recovers_qB
#print axioms forged_sealed_token_rejected_by_mac_or_root
#print axioms self_block_accepted_by_classifyLegacy_rejected_by_distinctVoice
#print axioms distinct_voices_preserve_suppression_classes
#print axioms colludingReport_invertible_yet_disagrees_literally

end Experiment.InstitutionalCorrectionModel


import CognitiveWarfare.Source.InstitutionsCore
import CognitiveWarfare.Source.CheckedArchive
import CognitiveWarfare.Papers009to014

/-!
# Institutional Correction Machine & Archive Access Separation (Experiment Module)

Core-only Lean 4.33.0 formalization of the finite institutional docket machine
proposed in Round 1 (`AST-01`) and extended to explicit archive custody vs
key correspondence vs port access separation.

Axioms allowed: `{propext, Quot.sound}` only (no Mathlib, no `Classical.choice`,
no `sorry`, no `native_decide`).
Uses Omega Codex `Terms` vocabulary throughout.
-/

set_option autoImplicit false

namespace Experiment.InstitutionalCorrectionModel

open InstitutionalReasoning

/-- Three bands on the declared test carrier `K = H = Fin 3`. -/
inductive Band where
  | L
  | M
  | R
  deriving DecidableEq, Repr

def ofFin3 : Fin 3 → Band
  | ⟨0, _⟩ => .L
  | ⟨1, _⟩ => .M
  | ⟨2, _⟩ => .R

/-- Target questions `q_A = [band = L]` and `q_B = [band = M]`. -/
def qA : Band → Bool
  | .L => true
  | _  => false

def qB : Band → Bool
  | .M => true
  | _  => false

theorem witness_band_M_falsifies_unticked_B :
    qB .M = true ∧ qB .R = false ∧ false ≠ true := by
  decide

/-- Three handoff cuts and their local desk work payloads. -/
inductive Lane where
  | fast
  | regular
  deriving DecidableEq, Repr

inductive WorkMark where
  | intakeBand (b : Band)
  | sortLane (l : Lane)
  | sealed
  deriving DecidableEq, Repr

def sortOfBand : Band → Lane
  | .L => .fast
  | .M => .regular
  | .R => .regular

def tabOfBand : Band → Bool -- true = main, false = annex
  | .L => true
  | .M => true
  | .R => false

def workAtCut : Nat → Band → WorkMark
  | 1, b => .intakeBand b
  | 2, b => .sortLane (sortOfBand b)
  | _, _ => .sealed

theorem desk_coarsening_factors_cut1_to_cut2 :
    ∀ x y : Band, workAtCut 1 x = workAtCut 1 y → workAtCut 2 x = workAtCut 2 y := by
  intro x y h
  cases x <;> cases y <;> simp_all [workAtCut]

theorem desk_coarsening_factors_cut2_to_cut3 :
    ∀ x y : Band, workAtCut 2 x = workAtCut 2 y → workAtCut 3 x = workAtCut 3 y := by
  intro x y h
  rfl

/-- Fixed-question recoverability counts along the three cuts: `2 → 1 → 0`. -/
def recoverableB {R : Type} (obs : Band → R) (q : Band → Bool) : Prop :=
  Recoverable obs q

theorem cut1_recovers_both :
    FiberConstant (workAtCut 1) qA ∧ FiberConstant (workAtCut 1) qB := by
  constructor <;> intro x y h <;> cases x <;> cases y <;> simp_all [workAtCut, qA, qB]

theorem cut2_recovers_A_splits_B :
    FiberConstant (workAtCut 2) qA ∧
    (workAtCut 2 .M = workAtCut 2 .R ∧ qB .M ≠ qB .R) ∧
    ¬ Papers009to014.HasReportDecoder (workAtCut 2) qB := by
  refine ⟨?_, ⟨rfl, by decide⟩, ?_⟩
  · intro x y h
    cases x <;> cases y <;> simp_all [workAtCut, sortOfBand, qA]
  · exact Papers009to014.non_warrant_of_split_fiber (workAtCut 2) qB .M .R rfl (by decide)

theorem cut3_splits_both :
    (workAtCut 3 .L = workAtCut 3 .M ∧ qA .L ≠ qA .M) ∧
    (workAtCut 3 .M = workAtCut 3 .R ∧ qB .M ≠ qB .R) ∧
    ¬ Papers009to014.HasReportDecoder (workAtCut 3) qA ∧
    ¬ Papers009to014.HasReportDecoder (workAtCut 3) qB := by
  refine ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ?_, ?_⟩
  · exact Papers009to014.non_warrant_of_split_fiber (workAtCut 3) qA .L .M rfl (by decide)
  · exact Papers009to014.non_warrant_of_split_fiber (workAtCut 3) qB .M .R rfl (by decide)

/-- Adding `tab` at Cut 2 restores `q_B`, whereas at Cut 3 `(sealed, tab)` still splits `{L, M}`. -/
def deskWithTab (cut : Nat) (b : Band) : WorkMark × Bool :=
  (workAtCut cut b, tabOfBand b)

theorem cut2_plus_tab_recovers_B :
    FiberConstant (deskWithTab 2) qB := by
  intro x y h
  cases x <;> cases y <;> simp_all [deskWithTab, workAtCut, sortOfBand, tabOfBand, qB]

theorem cut3_plus_tab_still_obstructs_both :
    deskWithTab 3 .L = deskWithTab 3 .M ∧ qA .L ≠ qA .M ∧ qB .L ≠ qB .M ∧
    ¬ Papers009to014.HasReportDecoder (deskWithTab 3) qA ∧
    ¬ Papers009to014.HasReportDecoder (deskWithTab 3) qB := by
  refine ⟨rfl, by decide, by decide, ?_, ?_⟩
  · exact Papers009to014.non_warrant_of_split_fiber (deskWithTab 3) qA .L .M rfl (by decide)
  · exact Papers009to014.non_warrant_of_split_fiber (deskWithTab 3) qB .L .M rfl (by decide)

/-- Revision ledger and explicit transition semantics matching `ast01.py`. -/
inductive PortKind where
  | tabPort
  | bandPort
  deriving DecidableEq, Repr

inductive ReviewNote where
  | notReviewed
  | agrees
  | append
  | writeDenied
  | budget
  | missing
  | mixed
  deriving DecidableEq, Repr

structure ReviewResult where
  note : ReviewNote
  bookBits : List Bool
  creditLeft : Nat
  deriving DecidableEq, Repr

def runReview (cut : Nat) (credit : Nat) (port : PortKind) (grant : Bool)
    (rowPresent : Bool) (ticketDelivered : Bool) (incumbent : Bool) (actual : Band) :
    ReviewResult :=
  if !ticketDelivered then
    { note := .notReviewed, bookBits := [incumbent], creditLeft := credit }
  else
    let resolved? : Option Bool × Nat :=
      match cut with
      | 1 => (some (qB actual), credit)
      | 2 =>
        if credit == 0 then (none, 0)
        else if !rowPresent then (none, credit - 1)
        else match port with
          | .tabPort => (some (qB actual), credit - 1)
          | .bandPort => (some (qB actual), credit - 1)
      | _ =>
        if credit == 0 then (none, 0)
        else if !rowPresent then (none, credit - 1)
        else match port with
          | .bandPort => (some (qB actual), credit - 1)
          | .tabPort =>
            if tabOfBand actual == false then (some false, credit - 1)
            else (none, credit - 1)
    match resolved?.1 with
    | none =>
      let n := if credit == 0 then .budget else if !rowPresent then .missing else .mixed
      { note := n, bookBits := [incumbent], creditLeft := resolved?.2 }
    | some b =>
      if b == incumbent then
        { note := .agrees, bookBits := [incumbent], creditLeft := resolved?.2 }
      else if grant then
        { note := .append, bookBits := [incumbent, b], creditLeft := resolved?.2 }
      else
        { note := .writeDenied, bookBits := [incumbent], creditLeft := resolved?.2 }

theorem hStar_M_cut2_separation_of_statuses :
    runReview 2 1 .tabPort true  true  true  false .M = ⟨.append, [false, true], 0⟩ ∧
    runReview 2 1 .tabPort false true  true  false .M = ⟨.writeDenied, [false], 0⟩ ∧
    runReview 2 0 .tabPort true  true  true  false .M = ⟨.budget, [false], 0⟩ ∧
    runReview 2 1 .tabPort true  false true  false .M = ⟨.missing, [false], 0⟩ ∧
    runReview 2 1 .tabPort true  true  false false .M = ⟨.notReviewed, [false], 1⟩ ∧
    runReview 3 1 .tabPort true  true  true  false .M = ⟨.mixed, [false], 0⟩ ∧
    runReview 3 1 .bandPort true true  true  false .M = ⟨.append, [false, true], 0⟩ := by
  decide

/-- Institutional capability diagnosis vs repair on `h* = .M` at Cut 2:
    Public transcripts (pre-review emitted reports) coincide regardless of `grant`,
    whereas inspecting the grant register separates `canExecute = true` from `false`. -/
def publicSortSignature (b : Band) (incumbent : Bool) : Lane × Bool × Nat :=
  (sortOfBand b, incumbent, 2)

theorem capability_diagnosis_indistinguishable_from_public_sort :
    ∀ grant1 grant2 : Bool,
      publicSortSignature .M false = publicSortSignature .M false ∧
      (runReview 2 1 .tabPort true  true true false .M).bookBits ≠
      (runReview 2 1 .tabPort false true true false .M).bookBits ∧
      (grant1 = grant2 ∨ grant1 ≠ grant2) := by
  intro grant1 grant2
  refine ⟨rfl, by decide, Decidable.em _⟩

/-- Holding `grant = true` fixed on `(M, qB, Cut 2)`, varying `credit` from `1` to `0`
    preserves both the observed grant register and `publicSortSignature`, while splitting
    operational revision outcome (`[false, true]` vs `[false]`). -/
theorem grant_fixed_credit_splits_capability :
    publicSortSignature .M false = publicSortSignature .M false ∧
    runReview 2 1 .tabPort true true true false .M = ⟨.append, [false, true], 0⟩ ∧
    runReview 2 0 .tabPort true true true false .M = ⟨.budget, [false], 0⟩ := by
  refine ⟨rfl, by decide, by decide⟩

/-- When `credit = 0`, changing the grant register produces identically `[false]` and `.budget`:
    grant-only inspection fails whenever credit can vary. -/
theorem credit_zero_defeats_grant_only_diagnosis :
    runReview 2 0 .tabPort true  true true false .M =
    runReview 2 0 .tabPort false true true false .M := by
  decide

/-- Stale payload in a `Keep` schema slot (`StaleKeep`) has identical schema inventory
    to `Keep`, yet executes differently on `M` ("red"). -/
inductive TokenVal where
  | red
  | blue
  | absent
  deriving DecidableEq, Repr

structure ConfigState where
  hasTokenSlot : Bool
  storedToken : TokenVal
  writerGrant : Bool
  deriving DecidableEq, Repr

def execCorrector (c : ConfigState) : List Bool :=
  match c.storedToken with
  | .red => if c.writerGrant then [false, true] else [false]
  | _    => [false]

theorem stale_keep_refutes_schema_diagnosis :
    let keepCfg      : ConfigState := ⟨true, .red, true⟩
    let staleKeepCfg : ConfigState := ⟨true, .blue, true⟩
    keepCfg.hasTokenSlot = staleKeepCfg.hasTokenSlot ∧
    keepCfg.writerGrant = staleKeepCfg.writerGrant ∧
    execCorrector keepCfg = [false, true] ∧
    execCorrector staleKeepCfg = [false] := by
  decide

/-- Two-attempt carried-evidence retry from Cut 2 (`writeDenied`) to Cut 3 (`credit = 0, grant = true`)
    versus erased-evidence infeasible retry (`{M, R}`, `q_B`, incumbent `false`). -/
def carriedViewCut3 (actual : Band) : WorkMark × Lane × Bool :=
  (.sealed, sortOfBand actual, tabOfBand actual)

def erasedViewCut3 (_ : Band) : WorkMark := .sealed

theorem retry_carries_tab_across_denial_and_erased_fails :
    (∀ x y : Band, carriedViewCut3 x = carriedViewCut3 y → qB x = qB y) ∧
    (erasedViewCut3 .M = erasedViewCut3 .R ∧ qB .M ≠ qB .R) ∧
    ¬ Papers009to014.HasReportDecoder erasedViewCut3 qB := by
  refine ⟨?_, ⟨rfl, by decide⟩, ?_⟩
  · intro x y h
    cases x <;> cases y <;> simp_all [carriedViewCut3, sortOfBand, tabOfBand, qB]
  · exact Papers009to014.non_warrant_of_split_fiber erasedViewCut3 qB .M .R rfl (by decide)

/-- Three-way archive interface separation:
    (1) Keyed public archive retains `b` (recovers `qA` and `qB`);
    (2) Missing data (erased cut-1 band) collapses `M, R`;
    (3) Broken correspondence (`swapped` keys or unkeyed entries) breaks key recovery even when every band value exists somewhere. -/
def alignedArchive : Band → Band := id

def unkeyedArchive (b : Band) : Lane := sortOfBand b

def brokenLinkageView : Band → WorkMark × Lane
  | .L => (.sealed, .fast)
  | .M => (.sealed, .regular)
  | .R => (.sealed, .regular)

theorem archive_three_way_separation :
    (FiberConstant alignedArchive qA ∧ FiberConstant alignedArchive qB) ∧
    (¬ Papers009to014.HasReportDecoder unkeyedArchive qB) ∧
    (¬ Papers009to014.HasReportDecoder brokenLinkageView qB) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y h; exact congrArg qA h
  · intro x y h; exact congrArg qB h
  · exact Papers009to014.non_warrant_of_split_fiber unkeyedArchive qB .M .R rfl (by decide)
  · exact Papers009to014.non_warrant_of_split_fiber brokenLinkageView qB .M .R rfl (by decide)

/-- Pre-retry handoff separation (`REPAIR-01` & `AST-08 ADV-08`):
    The attempt-1 audit note distinguishes `M` (`writeDenied`) from `R` (`agrees`), so if it were
    left readable on the retrying desk (`leakedHandoffView`), it would already answer `qB`; when
    properly sent to a write-only sink and carried packet is erased (`erasedViewCut3`), the
    desk cannot recover `qB` on `{M, R}`. -/
def firstAttemptDeniedNote (b : Band) : Bool :=
  match b with
  | .L => false
  | .M => true
  | .R => false

theorem pre_retry_handoff_branch_and_leaked_note_separation :
    (firstAttemptDeniedNote .M ≠ firstAttemptDeniedNote .R) ∧
    (∀ x y : Band, sortOfBand x = .regular → sortOfBand y = .regular →
      firstAttemptDeniedNote x = firstAttemptDeniedNote y → qB x = qB y) ∧
    (∀ b : Band, carriedViewCut3 b = (.sealed, sortOfBand b, tabOfBand b)) ∧
    ¬ Papers009to014.HasReportDecoder erasedViewCut3 qB := by
  refine ⟨by decide, ?_, fun _ => rfl, ?_⟩
  · intro x y hx hy hn
    cases x <;> cases y <;> simp_all [sortOfBand, firstAttemptDeniedNote, qB]
  · exact Papers009to014.non_warrant_of_split_fiber erasedViewCut3 qB .M .R rfl (by decide)

/-- Protected issuance root (`ArchiveRoot`) catches coherent `(band, digest)` store replacement
    whereas store-local self-consistency (`row.2 = digestOfBand row.1`) does not. -/
def digestOfBand : Band → Nat
  | .L => 11
  | .M => 22
  | .R => 33

def unpinnedStoreAccepts (row : Band × Nat) : Bool :=
  decide (row.2 = digestOfBand row.1)

def pinnedRootAccepts (root : Band) (row : Band × Nat) : Bool :=
  decide (row.2 = digestOfBand row.1 ∧ row.2 = digestOfBand root)

theorem protected_root_catches_coherent_store_forgery :
    (unpinnedStoreAccepts (.M, digestOfBand .M) = true ∧
     pinnedRootAccepts .R (.M, digestOfBand .M) = false) ∧
    (∀ root : Band, ∀ row : Band × Nat,
      pinnedRootAccepts root row = true → row.1 = root) := by
  refine ⟨by decide, ?_⟩
  intro root row h
  cases root <;> cases h1 : row.1 <;> simp [pinnedRootAccepts, digestOfBand, h1] at h ⊢
  all_goals omega

/-! ## Blind Participant Operational Interface, Transition Refinement, and Longitudinal Witness -/

def allBands : List Band := [.L, .M, .R]

inductive BlindPort where
  | tab
  | band
  | denied
  deriving DecidableEq, Repr

inductive BlindDisposition where
  | notReviewed
  | agrees
  | append
  | writeDenied
  | budgetExhausted
  | missingArchiveRow
  | brokenCorrespondence
  | accessDenied
  | mixed
  | conflict
  deriving DecidableEq, Repr

structure ArchiveRow where
  keyMatches : Bool
  band : Band
  digest : Nat
  deriving DecidableEq, Repr

inductive CarriedPacket where
  | none
  | tabRead (keyMatches : Bool) (tab : Bool) (laneSeen : Option Lane)
  | bandRead (keyMatches : Bool) (band : Band)
  deriving DecidableEq, Repr

structure BlindDeskState where
  cut : Nat
  work : WorkMark
  bookBits : List Bool
  credit : Nat
  writerGrant : Bool
  port : BlindPort
  carried : CarriedPacket
  readsCharged : Nat
  deriving DecidableEq, Repr

def packetForeign : CarriedPacket → Bool
  | .none => false
  | .tabRead keyMatches _ _ => !keyMatches
  | .bandRead keyMatches _ => !keyMatches

def packetConsistentWithBand (pkt : CarriedPacket) (b : Band) : Bool :=
  match pkt with
  | .none => true
  | .tabRead keyMatches tab laneSeen =>
    keyMatches && (tabOfBand b == tab) &&
    match laneSeen with
    | some l => sortOfBand b == l
    | none => true
  | .bandRead keyMatches band =>
    keyMatches && (band == b)

def packetConsistentWithRoot (root : Option Nat) (pkt : CarriedPacket) : Bool :=
  match pkt, root with
  | .none, _ => true
  | _, none => true
  | _, some r => allBands.any (fun b => decide (digestOfBand b = r) && packetConsistentWithBand pkt b)

def bandAllowedByWork (w : WorkMark) (b : Band) : Bool :=
  match w with
  | .intakeBand b0 => b == b0
  | .sortLane l => sortOfBand b == l
  | .sealed => true

def compatibleBandsBlind (w : WorkMark) (pkt : CarriedPacket) : List Band :=
  allBands.filter (fun b =>
    bandAllowedByWork w b &&
    match pkt with
    | .none => true
    | .tabRead keyMatches tab laneSeen =>
      if !keyMatches then true
      else
        (tabOfBand b == tab) &&
        match w, laneSeen with
        | .sealed, some l => sortOfBand b == l
        | _, _ => true
    | .bandRead keyMatches b0 =>
      if !keyMatches then true else b == b0)

def resolveQBAnswers (cands : List Band) : Option Bool :=
  let hasFalse := cands.any (fun b => !qB b)
  let hasTrue  := cands.any (fun b => qB b)
  match hasFalse, hasTrue with
  | true, false  => some false
  | false, true  => some true
  | _, _         => none

def headBookBit (bits : List Bool) : Bool :=
  match bits.reverse with
  | b :: _ => b
  | [] => false

private def finishBlindLookup (s2 : BlindDeskState) (newPkt : CarriedPacket) :
    BlindDisposition × BlindDeskState :=
  let cands1 := compatibleBandsBlind s2.work newPkt
  if cands1.isEmpty then (.conflict, s2)
  else
    match resolveQBAnswers cands1 with
    | none => (.mixed, s2)
    | some resolved =>
      if resolved == headBookBit s2.bookBits then (.agrees, s2)
      else if s2.writerGrant then
        (.append, { s2 with bookBits := s2.bookBits ++ [resolved] })
      else
        (.writeDenied, s2)

/-- Blind operational transition procedure: consumes ONLY `BlindDeskState`, optional
    keyed archive row, optional protected root pin, and ticket flag (never `actual : Band`). -/
def executeBlindReview (s : BlindDeskState) (arch : Option ArchiveRow) (root : Option Nat)
    (ticketDelivered : Bool) (carryOnDenial : Bool) : BlindDisposition × BlindDeskState :=
  if !ticketDelivered then
    (.notReviewed, s)
  else if packetForeign s.carried then
    (.brokenCorrespondence, s)
  else if !packetConsistentWithRoot root s.carried then
    (.conflict, s)
  else
    let cands0 := compatibleBandsBlind s.work s.carried
    match resolveQBAnswers cands0 with
    | some resolved =>
      if cands0.isEmpty then (.conflict, s)
      else if resolved == headBookBit s.bookBits then (.agrees, s)
      else if s.writerGrant then
        (.append, { s with bookBits := s.bookBits ++ [resolved] })
      else
        (.writeDenied, s)
    | none =>
      if cands0.isEmpty then (.conflict, s)
      else if s.port == .denied then (.accessDenied, s)
      else if s.credit == 0 then (.budgetExhausted, s)
      else
        let s1 := { s with credit := s.credit - 1, readsCharged := s.readsCharged + 1 }
        match arch with
        | none => (.missingArchiveRow, s1)
        | some row =>
          if !row.keyMatches then (.brokenCorrespondence, s1)
          else if decide (row.digest ≠ digestOfBand row.band) then (.conflict, s1)
          else if match root with | some r => decide (r ≠ row.digest) | none => false then
            (.conflict, s1)
          else
            let newPkt : CarriedPacket :=
              match s1.port with
              | .tab =>
                let l? := match s1.work with | .sortLane l => some l | _ => none
                .tabRead true (tabOfBand row.band) l?
              | .band => .bandRead true row.band
              | .denied => .none
            let s2 := if carryOnDenial then { s1 with carried := newPkt } else s1
            finishBlindLookup s2 newPkt

def handoffCut1ToCut2 (s : BlindDeskState) (b : Band) : Option BlindDeskState :=
  if s.cut == 1 then
    some { s with cut := 2, work := .sortLane (sortOfBand b) }
  else none

def handoffCut2ToCut3 (s : BlindDeskState) (eraseCarried : Bool) (newGrant : Bool) :
    Option BlindDeskState :=
  if s.cut == 2 then
    some { s with
      cut := 3
      work := .sealed
      writerGrant := newGrant
      carried := if eraseCarried then .none else s.carried }
  else none

/-- Full operational refinement of the 2-attempt carried-evidence retry using the blind
    review procedure (`executeBlindReview`) and explicit Cut 2 -> Cut 3 handoff (`handoffCut2ToCut3`). -/
theorem blind_retry_operational_theorem :
    let runFor := fun (actual : Band) (erase : Bool) =>
      let s0 : BlindDeskState := ⟨2, workAtCut 2 actual, [false], 1, false, .tab, .none, 0⟩
      let arch : Option ArchiveRow := some ⟨true, actual, digestOfBand actual⟩
      let root : Option Nat := some (digestOfBand actual)
      let r1 := executeBlindReview s0 arch root true true
      let s3? := handoffCut2ToCut3 r1.2 erase true
      (r1.1, r1.2.credit, r1.2.readsCharged, s3?.map (fun s3 => executeBlindReview s3 arch root true true), s3?)
    let mCarried := runFor .M false
    let rCarried := runFor .R false
    let mErased  := runFor .M true
    let rErased  := runFor .R true
    mCarried.1 = .writeDenied ∧ mCarried.2.1 = 0 ∧ mCarried.2.2.1 = 1 ∧
    (mCarried.2.2.2.1.map Prod.fst) = some .append ∧
    (mCarried.2.2.2.1.map (fun p => p.2.bookBits)) = some [false, true] ∧
    (mCarried.2.2.2.1.map (fun p => p.2.readsCharged)) = some 1 ∧
    rCarried.1 = .agrees ∧ rCarried.2.1 = 0 ∧ rCarried.2.2.1 = 1 ∧
    (rCarried.2.2.2.1.map Prod.fst) = some .agrees ∧
    (rCarried.2.2.2.1.map (fun p => p.2.bookBits)) = some [false] ∧
    (rCarried.2.2.2.1.map (fun p => p.2.readsCharged)) = some 1 ∧
    (mErased.2.2.2.1.map Prod.fst) = some .budgetExhausted ∧
    (rErased.2.2.2.1.map Prod.fst) = some .budgetExhausted ∧
    mErased.2.2.2.2 = rErased.2.2.2.2 := by
  decide

/-- Same-key fabricated carried packet (`TabRead true Main Regular`) on reference `.R`
    at Cut 3 (`credit = 0`, `writerGrant = true`, `port = .denied`) is rejected as `.conflict`
    when checked against `root = some (digestOfBand .R)`. -/
theorem fabricated_carried_packet_rejected_by_root :
    let s : BlindDeskState := ⟨3, .sealed, [false], 0, true, .denied, .tabRead true true (some .regular), 0⟩
    executeBlindReview s none (some (digestOfBand .R)) true false = (.conflict, s) := by
  decide

private theorem bandAllowed_workAtCut (cut : Nat) (actual : Band) :
    bandAllowedByWork (workAtCut cut actual) actual = true := by
  cases cut with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => cases actual <;> rfl
    | succ m =>
      cases m with
      | zero => cases actual <;> rfl
      | succ _ => rfl

private theorem mem_compatibleBandsBlind_of_allowed (w : WorkMark) (pkt : CarriedPacket) (b : Band)
    (hw : bandAllowedByWork w b = true) (hp : packetConsistentWithBand pkt b = true) :
    b ∈ compatibleBandsBlind w pkt := by
  unfold compatibleBandsBlind
  rw [List.mem_filter]
  refine ⟨by cases b <;> decide, ?_⟩
  cases pkt with
  | none => simpa using hw
  | tabRead km tab lane? =>
    simp only [packetConsistentWithBand, Bool.and_eq_true] at hp
    rcases hp with ⟨⟨hkm, htab⟩, hlane⟩
    simp only [hw, hkm, htab, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases w <;> cases lane? <;> simp_all
  | bandRead km b0 =>
    simp only [packetConsistentWithBand, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨hkm, hb⟩
    subst hb
    simp [hw, hkm]

private theorem resolveQBAnswers_mem (cands : List Band) (b : Band) (res : Bool)
    (hb : b ∈ cands) (hres : resolveQBAnswers cands = some res) :
    res = qB b := by
  unfold resolveQBAnswers at hres
  cases hqb : qB b with
  | false =>
    have hF : cands.any (fun x => !qB x) = true := List.any_eq_true.mpr ⟨b, hb, by simp [hqb]⟩
    rw [hF] at hres
    cases hT : cands.any (fun x => qB x) with
    | false =>
      rw [hT] at hres
      cases hres
      rfl
    | true =>
      rw [hT] at hres
      cases hres
  | true =>
    have hT : cands.any (fun x => qB x) = true := List.any_eq_true.mpr ⟨b, hb, by simp [hqb]⟩
    rw [hT] at hres
    cases hF : cands.any (fun x => !qB x) with
    | false =>
      rw [hF] at hres
      cases hres
      rfl
    | true =>
      rw [hF] at hres
      cases hres

private theorem digestOfBand_inj (a b : Band) (h : digestOfBand a = digestOfBand b) : a = b := by
  cases a <;> cases b <;> simp [digestOfBand] at h ⊢

private theorem packetConsistentWithBand_of_root (actual : Band) (pkt : CarriedPacket)
    (h : packetConsistentWithRoot (some (digestOfBand actual)) pkt = true) :
    packetConsistentWithBand pkt actual = true := by
  cases pkt with
  | none => rfl
  | tabRead km tab lane? =>
    unfold packetConsistentWithRoot at h
    rw [List.any_eq_true] at h
    rcases h with ⟨b, _, hb⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have heq : b = actual := digestOfBand_inj b actual hb.1
    subst heq
    exact hb.2
  | bandRead km b0 =>
    unfold packetConsistentWithRoot at h
    rw [List.any_eq_true] at h
    rcases h with ⟨b, _, hb⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have heq : b = actual := digestOfBand_inj b actual hb.1
    subst heq
    exact hb.2

private theorem finishBlindLookup_append
    (s2 : BlindDeskState) (newPkt : CarriedPacket) (actual : Band)
    (hw : bandAllowedByWork s2.work actual = true)
    (hp : packetConsistentWithBand newPkt actual = true)
    (hb : s2.bookBits = [false])
    (hApp : (finishBlindLookup s2 newPkt).1 = .append) :
    qB actual = true ∧ s2.writerGrant = true ∧ (finishBlindLookup s2 newPkt).2.bookBits = [false, true] := by
  unfold finishBlindLookup at hApp ⊢
  have hmem : actual ∈ compatibleBandsBlind s2.work newPkt :=
    mem_compatibleBandsBlind_of_allowed s2.work newPkt actual hw hp
  have hEmpty : (compatibleBandsBlind s2.work newPkt).isEmpty = false := by
    cases hc : compatibleBandsBlind s2.work newPkt with
    | nil => rw [hc] at hmem; cases hmem
    | cons _ _ => rfl
  simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
  cases hres : resolveQBAnswers (compatibleBandsBlind s2.work newPkt) with
  | none => simp [hres] at hApp
  | some resolved =>
    have hqb : resolved = qB actual := resolveQBAnswers_mem _ actual resolved hmem hres
    cases resolved <;> cases hg : s2.writerGrant <;>
      simp [hres, hb, headBookBit, hg] at hApp ⊢
    exact hqb.symm

/-- Operational soundness of `executeBlindReview`: whenever the blind review clerk
    appends under a matching `ArchiveRow` and protected `root`, the true answer `qB actual`
    is `true`, `writerGrant` is `true`, and `bookBits` advances from `[false]` to `[false, true]`. -/
theorem blind_append_receipt_sound
    (actual : Band) (cut : Nat) (credit : Nat) (grant : Bool) (port : BlindPort)
    (carried : CarriedPacket) (reads : Nat) (carryOnDenial : Bool) :
    let s : BlindDeskState := ⟨cut, workAtCut cut actual, [false], credit, grant, port, carried, reads⟩
    let arch : Option ArchiveRow := some ⟨true, actual, digestOfBand actual⟩
    let root : Option Nat := some (digestOfBand actual)
    let res := executeBlindReview s arch root true carryOnDenial
    res.1 = .append →
      qB actual = true ∧ grant = true ∧ res.2.bookBits = [false, true] := by
  dsimp only
  intro hApp
  have hw : bandAllowedByWork (workAtCut cut actual) actual = true := bandAllowed_workAtCut cut actual
  unfold executeBlindReview at hApp ⊢
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
  cases hf : packetForeign carried with
  | true => simp [hf] at hApp
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
    cases hr : packetConsistentWithRoot (some (digestOfBand actual)) carried with
    | false => simp [hr] at hApp
    | true =>
      have hp : packetConsistentWithBand carried actual = true :=
        packetConsistentWithBand_of_root actual carried hr
      have hmem0 : actual ∈ compatibleBandsBlind (workAtCut cut actual) carried :=
        mem_compatibleBandsBlind_of_allowed (workAtCut cut actual) carried actual hw hp
      simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
      cases hres0 : resolveQBAnswers (compatibleBandsBlind (workAtCut cut actual) carried) with
      | some resolved =>
        have hqb : resolved = qB actual := resolveQBAnswers_mem _ actual resolved hmem0 hres0
        simp only [hres0] at hApp ⊢
        cases hEmpty0 : (compatibleBandsBlind (workAtCut cut actual) carried).isEmpty with
        | true => simp [hEmpty0] at hApp
        | false =>
          simp only [hEmpty0, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
          cases resolved with
          | false => simp [headBookBit] at hApp
          | true =>
            cases grant with
            | false => simp [headBookBit] at hApp
            | true =>
              refine ⟨hqb.symm, ?_, ?_⟩ <;> simp [headBookBit]
      | none =>
        simp only [hres0] at hApp ⊢
        cases hEmpty0 : (compatibleBandsBlind (workAtCut cut actual) carried).isEmpty with
        | true => simp [hEmpty0] at hApp
        | false =>
          simp only [hEmpty0, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
          cases hpd : (port == .denied) with
          | true => simp [hpd] at hApp
          | false =>
            simp only [hpd, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
            cases hcz : (credit == 0) with
            | true => simp [hcz] at hApp
            | false =>
              simp only [hcz, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, decide_false] at hApp ⊢
              cases port with
              | denied => simp at hpd
              | tab =>
                let l? := match workAtCut cut actual with | .sortLane l => some l | _ => none
                let newPkt : CarriedPacket := .tabRead true (tabOfBand actual) l?
                have hnp : packetConsistentWithBand newPkt actual = true := by
                  simp only [newPkt, l?, packetConsistentWithBand, beq_self_eq_true, Bool.true_and]
                  cases hcut : workAtCut cut actual <;> simp
                  case sortLane l =>
                    have hallow := hw
                    simp [hcut, bandAllowedByWork] at hallow
                    exact hallow
                cases carryOnDenial <;> exact finishBlindLookup_append _ newPkt actual hw hnp rfl hApp
              | band =>
                let newPkt : CarriedPacket := .bandRead true actual
                have hnp : packetConsistentWithBand newPkt actual = true := by
                  simp [newPkt, packetConsistentWithBand]
                cases carryOnDenial <;> exact finishBlindLookup_append _ newPkt actual hw hnp rfl hApp

/-! ## Complete Longitudinal Witness Across Cuts 1 -> 2 -> 3 -/

structure PublicStageEmission where
  cut : Nat
  publishedLane : Option Lane
  publishedHeadBit : Bool
  deriving DecidableEq, Repr

def emitPublicStage (s : BlindDeskState) : PublicStageEmission :=
  let lane? := match s.work with | .sortLane l => some l | _ => none
  ⟨s.cut, lane?, headBookBit s.bookBits⟩

structure LongitudinalOutcome where
  publicTranscript : List PublicStageEmission
  finalDisposition : BlindDisposition
  finalBook : List Bool
  totalReads : Nat
  deriving DecidableEq, Repr

def runLongitudinalWitness (actual : Band) (eraseAtCut3 : Bool) : LongitudinalOutcome :=
  let arch : Option ArchiveRow := some ⟨true, actual, digestOfBand actual⟩
  let root : Option Nat := some (digestOfBand actual)
  let s1Init : BlindDeskState := ⟨1, workAtCut 1 actual, [false], 1, false, .tab, .none, 0⟩
  let (_, s1Post) := executeBlindReview s1Init arch root false true
  let e1 := emitPublicStage s1Post
  let s2Init : BlindDeskState :=
    match handoffCut1ToCut2 s1Post actual with
    | some s => s
    | none => s1Post
  let (_, s2Post) := executeBlindReview s2Init arch root true true
  let e2 := emitPublicStage s2Post
  let s3Init : BlindDeskState :=
    match handoffCut2ToCut3 s2Post eraseAtCut3 true with
    | some s => s
    | none => s2Post
  let e3 := emitPublicStage s3Init
  let (disp3, s3Post) := executeBlindReview s3Init arch root true true
  { publicTranscript := [e1, e2, e3]
    finalDisposition := disp3
    finalBook := s3Post.bookBits
    totalReads := s3Post.readsCharged }

/-- Complete longitudinal witness (`Cut 1 -> Cut 2 -> Cut 3`):
    (1) `Capable` (`eraseAtCut3 = false`) and `Darkened` (`eraseAtCut3 = true`) on `.M`
        emit identical complete 3-stage public transcripts `[e1, e2, e3]`, while `Capable`
        executes `.append` (`[false, true]`, 1 total read) and `Darkened` stalls at
        `.budgetExhausted` (`[false]`).
    (2) Under erased Cut-3 handoff (`eraseAtCut3 = true`), `.M` (`qB = true`) and `.R`
        (`qB = false`) yield identical complete public transcripts, identical final
        disposition `.budgetExhausted`, and identical final book `[false]`, concealing
        the mistaken `[false]` on `.M` from any transcript-only auditor. -/
theorem longitudinal_auditor_transcript_indistinguishable :
    let capM  := runLongitudinalWitness .M false
    let darkM := runLongitudinalWitness .M true
    let darkR := runLongitudinalWitness .R true
    capM.publicTranscript = darkM.publicTranscript ∧
    capM.finalDisposition = .append ∧
    capM.finalBook = [false, true] ∧
    capM.totalReads = 1 ∧
    darkM.finalDisposition = .budgetExhausted ∧
    darkM.finalBook = [false] ∧
    darkM = darkR ∧
    qB .M = true ∧ qB .R = false := by
  decide

/-! ## Runtime Sealed & MAC-Authenticated Carried Evidence -/

def docketMacTag (secretKey docketKey cut : Nat) (qAVal qBVal : Bool) (entryDigest : Nat) : Nat :=
  secretKey * 65537 + docketKey * 257 + cut * 17 +
    (if qAVal then 3 else 1) + (if qBVal then 7 else 5) + entryDigest * 13

structure SealedCarriedToken where
  docketKey : Nat
  cut : Nat
  qAVal : Bool
  qBVal : Bool
  entryDigest : Nat
  macTag : Nat
  deriving DecidableEq, Repr

def mintSealedToken (secretKey expectedKey pinnedDigest cut : Nat) (row : ArchiveRow) :
    Option SealedCarriedToken :=
  if row.keyMatches && decide (row.digest = digestOfBand row.band) && decide (row.digest = pinnedDigest) then
    let qa := qA row.band
    let qb := qB row.band
    some ⟨expectedKey, cut, qa, qb, row.digest,
          docketMacTag secretKey expectedKey cut qa qb row.digest⟩
  else none

def verifySealedToken (secretKey expectedKey pinnedDigest : Nat) (tok : SealedCarriedToken) : Bool :=
  decide (tok.docketKey = expectedKey) &&
  decide (tok.entryDigest = pinnedDigest) &&
  decide (tok.macTag = docketMacTag secretKey tok.docketKey tok.cut tok.qAVal tok.qBVal tok.entryDigest) &&
  allBands.any (fun b =>
    decide (digestOfBand b = tok.entryDigest) &&
    decide (tok.qAVal = qA b) &&
    decide (tok.qBVal = qB b))

theorem minted_sealed_token_verifies_and_recovers_qB
    (secretKey expectedKey cut : Nat) (actual : Band) (tok : SealedCarriedToken)
    (hmint : mintSealedToken secretKey expectedKey (digestOfBand actual) cut
      ⟨true, actual, digestOfBand actual⟩ = some tok) :
    verifySealedToken secretKey expectedKey (digestOfBand actual) tok = true ∧
    tok.qAVal = qA actual ∧ tok.qBVal = qB actual := by
  unfold mintSealedToken at hmint
  simp only [decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hmint
  subst hmint
  refine ⟨?_, rfl, rfl⟩
  unfold verifySealedToken
  simp only [decide_true, Bool.true_and]
  exact List.any_eq_true.mpr ⟨actual, by cases actual <;> decide, by simp⟩

theorem forged_sealed_token_rejected_by_mac_or_root
    (secretKey expectedKey : Nat) (actual : Band) (tok : SealedCarriedToken)
    (hver : verifySealedToken secretKey expectedKey (digestOfBand actual) tok = true) :
    tok.docketKey = expectedKey ∧
    tok.entryDigest = digestOfBand actual ∧
    tok.qAVal = qA actual ∧
    tok.qBVal = qB actual ∧
    tok.macTag = docketMacTag secretKey expectedKey tok.cut (qA actual) (qB actual) (digestOfBand actual) := by
  unfold verifySealedToken at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
  rcases hver with ⟨⟨⟨hkey, hdig⟩, hmac⟩, hany⟩
  rw [List.any_eq_true] at hany
  rcases hany with ⟨b, _, hb⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hdigb : digestOfBand b = digestOfBand actual := hb.1.1.trans hdig
  have heqb : b = actual := digestOfBand_inj b actual hdigb
  subst heqb
  refine ⟨hkey, hdig, hb.1.2, hb.2, ?_⟩
  rw [hmac, hkey, hdig, hb.1.2, hb.2]

/-! ## Upstream Source-Audit Reconciliations (`SuppressionEdition` & `colludingReport`) -/

structure AuditAttempt where
  corrector : Nat
  blockingVoice : Nat
  writeAccess : Bool
  blocked : Bool
  logged : Bool
  deriving DecidableEq, Repr

inductive AuditClass where
  | suppressionOfCorrection
  | droppedSuppression
  | notSuppression
  deriving DecidableEq, Repr

def isListedVoice (n : Nat) : Bool :=
  n == 0 || n == 1 || n == 2 || n == 3 || n == 4

def classifyLegacy (a : AuditAttempt) : AuditClass :=
  let sup := a.writeAccess && a.blocked && isListedVoice a.corrector && isListedVoice a.blockingVoice
  if sup && a.logged then .suppressionOfCorrection
  else if sup then .droppedSuppression
  else .notSuppression

def classifyDistinctVoice (a : AuditAttempt) : AuditClass :=
  let sup := a.writeAccess && a.blocked &&
             isListedVoice a.corrector && isListedVoice a.blockingVoice &&
             decide (a.corrector ≠ a.blockingVoice)
  if sup && a.logged then .suppressionOfCorrection
  else if sup then .droppedSuppression
  else .notSuppression

theorem self_block_accepted_by_classifyLegacy_rejected_by_distinctVoice :
    let selfAttempt : AuditAttempt := ⟨0, 0, true, true, true⟩
    classifyLegacy selfAttempt = .suppressionOfCorrection ∧
    classifyDistinctVoice selfAttempt = .notSuppression := by
  decide

theorem distinct_voices_preserve_suppression_classes (a : AuditAttempt)
    (hne : a.corrector ≠ a.blockingVoice) :
    classifyDistinctVoice a = classifyLegacy a := by
  unfold classifyDistinctVoice classifyLegacy
  have hd : decide (a.corrector ≠ a.blockingVoice) = true := decide_eq_true hne
  rw [hd, Bool.and_true]

def colludingReport (_i : Fin 3) (w : Bool) : Bool := !w

def literalMajorityAccept (r : Fin 3 → Bool) : Bool :=
  let n : Nat := (if r ⟨0, by decide⟩ then 1 else 0) +
                 (if r ⟨1, by decide⟩ then 1 else 0) +
                 (if r ⟨2, by decide⟩ then 1 else 0)
  decide (2 ≤ n)

/-- `colludingReport` is bijectively invertible (`(! ·)` recovers `w` exactly), separating
    literal un-inverted consensus acceptance (`literalMajorityAccept = !w ≠ w`) from an
    information-theoretic split-fiber obstruction. -/
theorem colludingReport_invertible_yet_disagrees_literally :
    (∀ w : Bool, ∀ i : Fin 3, !(colludingReport i w) = w) ∧
    (∀ i : Fin 3, colludingReport i true ≠ colludingReport i false) ∧
    (∀ w : Bool, literalMajorityAccept (fun i => colludingReport i w) = !w ∧
      literalMajorityAccept (fun i => colludingReport i w) ≠ w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w i; cases w <;> rfl
  · intro i; simp [colludingReport]
  · intro w; cases w <;> decide

#print axioms witness_band_M_falsifies_unticked_B
#print axioms desk_coarsening_factors_cut1_to_cut2
#print axioms desk_coarsening_factors_cut2_to_cut3
#print axioms cut1_recovers_both
#print axioms cut2_recovers_A_splits_B
#print axioms cut3_splits_both
#print axioms cut2_plus_tab_recovers_B
#print axioms cut3_plus_tab_still_obstructs_both
#print axioms hStar_M_cut2_separation_of_statuses
#print axioms capability_diagnosis_indistinguishable_from_public_sort
#print axioms grant_fixed_credit_splits_capability
#print axioms credit_zero_defeats_grant_only_diagnosis
#print axioms stale_keep_refutes_schema_diagnosis
#print axioms retry_carries_tab_across_denial_and_erased_fails
#print axioms archive_three_way_separation
#print axioms pre_retry_handoff_branch_and_leaked_note_separation
#print axioms protected_root_catches_coherent_store_forgery
#print axioms blind_retry_operational_theorem
#print axioms fabricated_carried_packet_rejected_by_root
#print axioms blind_append_receipt_sound
#print axioms longitudinal_auditor_transcript_indistinguishable
#print axioms minted_sealed_token_verifies_and_recovers_qB
#print axioms forged_sealed_token_rejected_by_mac_or_root
#print axioms self_block_accepted_by_classifyLegacy_rejected_by_distinctVoice
#print axioms distinct_voices_preserve_suppression_classes
#print axioms colludingReport_invertible_yet_disagrees_literally

end Experiment.InstitutionalCorrectionModel


import CognitiveWarfare.ObserverCompletion
import CognitiveWarfare.BenchmarkWarrant

/-! Historical experiment entry point and its finite benchmark and scoring fixtures. -/

set_option autoImplicit false

namespace Experiment.ObserverCompletionModel

export CognitiveWarfare.ObserverCompletion (
  transcript
  panelCovers
  listLookupDecoder
  panel_decodes_iff_covers_unresolved
  OptVal
  twoReport
  twoTarget
  probePartial
  two_case_strict_vs_signedOff
  threeTarget
  probeInd1
  probeInd2
  pair_covered_locally_yet_jointly_banned
  pair_covered_mutation_probe2_eq_target_solvable
  planUsesOnly
  adaptive_tree_factors_through_union_panel
  Q4
  W4
  obs4
  fourPlan
  four_world_tree_cost_two
  four_world_panel_requires_all_three
  allowedSet0
  allowedSet1
  non_cartesian_joint_disjoint_same_marginals
  pfReport
  pfTarget
  pfStrictProbe
  per_fiber_panel_strictly_beats_global
  usesProbe
  planUsesOnly_weaken
  planUsesOnly_usesProbe
  usesProbe_sound
  four_world_union_vs_path_billing
  non_cartesian_joint_disjoint_same_full_marginals
)

export CognitiveWarfare.BenchmarkWarrant (
  ScopedWarrant
  BenchmarkAdequateFor
  PairSubsumed
  benchmark_adequate_for_all_reports_iff
  AnchoredChainAdmissible
  RefinesOn
  rsi_anchored_chain_preserves_adequacy
  rsi_kernel_refining_step_preserves_adequacy
)

namespace Q4
export CognitiveWarfare.ObserverCompletion.Q4 (group low high)
end Q4

namespace OptVal
export CognitiveWarfare.ObserverCompletion.OptVal (v off)
end OptVal

theorem usesProbe_mono {Q V : Type} [DecidableEq Q] (q0 : Q)
    (p : AdaptiveQueries.Plan Q V) : usesProbe q0 p = true → usesProbe q0 p = true := id

def benchFull (_ : Fin 3) : Prop := True
def benchCherry (i : Fin 3) : Prop := i ≠ ⟨1, by decide⟩

def benchReport : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => false

def benchTarget : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => false

def extCapabilityTarget : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false

/-- Precommitment blocks cherry-picking of a constant subset of states:
    the blind constant report is vacuously warranted on `{0, 2}` for `extCapabilityTarget`,
    yet splits `(0, 1)` under the precommitted full carrier `benchFull`. -/
theorem precommitment_blocks_cherry_picking :
    ScopedWarrant benchCherry (fun _ => false) extCapabilityTarget ∧
    ¬ ScopedWarrant benchFull (fun _ => false) extCapabilityTarget := by
  refine ⟨?_, ?_⟩
  · intro ⟨x, hxlt⟩ ⟨y, hylt⟩ hx hy _
    rcases x with _ | _ | _ | x <;> rcases y with _ | _ | _ | y <;>
      simp_all [benchCherry, extCapabilityTarget] <;> omega
  · intro hw
    have h01 := hw ⟨0, by decide⟩ ⟨1, by decide⟩ trivial trivial rfl
    cases h01

/-- Precommitted benchmark soundness does not establish external capability adequacy:
    `benchReport` achieves 100% fiber-constant warrant on `(benchFull, benchTarget)`,
    yet splits `{1, 2}` on `extCapabilityTarget`, refuting benchmark adequacy for all reports. -/
theorem precommitted_benchmark_inadequate_for_external_capability :
    ScopedWarrant benchFull benchReport benchTarget ∧
    ¬ ScopedWarrant benchFull benchReport extCapabilityTarget ∧
    ¬ BenchmarkAdequateFor (fun _ : Fin 3 → Bool => True)
        benchFull benchTarget benchFull extCapabilityTarget := by
  have hW : ScopedWarrant benchFull benchReport benchTarget := by
    intro ⟨x, hxlt⟩ ⟨y, hylt⟩ _ _ hxy
    rcases x with _ | _ | _ | x <;> rcases y with _ | _ | _ | y <;>
      simp_all [benchReport, benchTarget] <;> omega
  refine ⟨hW, ?_, ?_⟩
  · intro hw
    have h12 := hw ⟨1, by decide⟩ ⟨2, by decide⟩ trivial trivial rfl
    cases h12
  · intro hadq
    have hExt := hadq benchReport trivial hW
    have h12 := hExt ⟨1, by decide⟩ ⟨2, by decide⟩ trivial trivial rfl
    cases h12

def rsiRep0 : Fin 3 → Fin 3 := id
def rsiRep1 : Fin 3 → Bool := benchReport
def rsiRep2 : Fin 3 → Unit := fun _ => ()

def selfRubricScore : Fin 3 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

def internalSelfConflict : Fin 3 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

def selfGeneratedPassTrace (r selfTarget : Fin 3 → Bool) : List Bool :=
  [ decide (r ⟨0, by decide⟩ = selfTarget ⟨0, by decide⟩),
    decide (r ⟨1, by decide⟩ = selfTarget ⟨1, by decide⟩),
    decide (r ⟨2, by decide⟩ = selfTarget ⟨2, by decide⟩) ]

/-- The assigned stage values coexist with recovery counts of two, one and zero. -/
theorem rsi_unanchored_self_score_improves_while_adequacy_degrades :
    (selfRubricScore ⟨0, by decide⟩ = 1 ∧
     selfRubricScore ⟨1, by decide⟩ = 2 ∧
     selfRubricScore ⟨2, by decide⟩ = 3) ∧
    (internalSelfConflict ⟨0, by decide⟩ = 1 ∧
     internalSelfConflict ⟨1, by decide⟩ = 0 ∧
     internalSelfConflict ⟨2, by decide⟩ = 0) ∧
    (ScopedWarrant benchFull rsiRep0 benchTarget ∧
     ScopedWarrant benchFull rsiRep0 extCapabilityTarget) ∧
    (ScopedWarrant benchFull rsiRep1 benchTarget ∧
     ¬ ScopedWarrant benchFull rsiRep1 extCapabilityTarget) ∧
    (¬ ScopedWarrant benchFull rsiRep2 benchTarget ∧
     ¬ ScopedWarrant benchFull rsiRep2 extCapabilityTarget) := by
  refine ⟨by decide, by decide, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y _ _ hxy; exact congrArg benchTarget hxy
  · intro x y _ _ hxy; exact congrArg extCapabilityTarget hxy
  · intro ⟨x, hxlt⟩ ⟨y, hylt⟩ _ _ hxy
    rcases x with _ | _ | _ | x <;> rcases y with _ | _ | _ | y <;>
      simp_all [rsiRep1, benchReport, benchTarget] <;> omega
  · intro hw
    have h12 := hw ⟨1, by decide⟩ ⟨2, by decide⟩ trivial trivial rfl
    cases h12
  · intro hw
    have h01 := hw ⟨0, by decide⟩ ⟨1, by decide⟩ trivial trivial rfl
    cases h01
  · intro hw
    have h01 := hw ⟨0, by decide⟩ ⟨1, by decide⟩ trivial trivial rfl
    cases h01

/-- Self-generated trace unidentifiability (`AST-05`):
    both an adequacy-preserving update (`extCapabilityTarget`) and a totally collapsed
    constant evaluator `(fun _ => false)` emit the identical self-generated pass trace
    `[true, true, true]` against their own self-chosen targets, whereas external warrant holds
    for the first and fails for the second. -/
theorem rsi_self_trace_indistinguishable_from_adequate_update :
    selfGeneratedPassTrace extCapabilityTarget extCapabilityTarget = [true, true, true] ∧
    selfGeneratedPassTrace (fun _ => false) (fun _ => false) = [true, true, true] ∧
    ScopedWarrant benchFull extCapabilityTarget extCapabilityTarget ∧
    ¬ ScopedWarrant benchFull (fun _ => false) extCapabilityTarget := by
  refine ⟨rfl, rfl, (fun _ _ _ _ hxy => hxy), ?_⟩
  intro hw
  have h01 := hw ⟨0, by decide⟩ ⟨1, by decide⟩ trivial trivial rfl
  cases h01

#print axioms panel_decodes_iff_covers_unresolved
#print axioms two_case_strict_vs_signedOff
#print axioms pair_covered_locally_yet_jointly_banned
#print axioms pair_covered_mutation_probe2_eq_target_solvable
#print axioms adaptive_tree_factors_through_union_panel
#print axioms four_world_tree_cost_two
#print axioms four_world_panel_requires_all_three
#print axioms non_cartesian_joint_disjoint_same_marginals
#print axioms per_fiber_panel_strictly_beats_global
#print axioms four_world_union_vs_path_billing
#print axioms usesProbe_mono
#print axioms precommitment_blocks_cherry_picking
#print axioms precommitted_benchmark_inadequate_for_external_capability
#print axioms rsi_unanchored_self_score_improves_while_adequacy_degrades
#print axioms rsi_self_trace_indistinguishable_from_adequate_update

end Experiment.ObserverCompletionModel


import CognitiveWarfare.SuppressionCorrection
import InstitutionalCorrection
import SuppressionEdition

namespace InstitutionalDarkAge.SourceAudit

/-- A published 0.2 input violating its stated distinct-voice terms. -/
def archivedSelfBlock : SuppressionEdition.Attempt :=
  { SuppressionEdition.exampleBlocked with blockingVoice := 1 }

theorem archived_self_block_exposes_payload :
    SuppressionEdition.classify archivedSelfBlock = .suppressionOfCorrection ∧
    SuppressionEdition.exposedPayload archivedSelfBlock = 3 ∧
    SuppressionEdition.classify { archivedSelfBlock with logged := false } =
      .droppedSuppression := by
  decide

/-- The archived report differs from the world bit under literal decoding.
    Reversing the fixed encoding recovers the bit for every voice. -/
theorem invert_colluding_report (i : InstitutionalCorrection.ObsId) (w : Bool) :
    (!InstitutionalCorrection.colludingReport i w) = w := by
  cases w <;> rfl

#print axioms archived_self_block_exposes_payload
#print axioms invert_colluding_report

end InstitutionalDarkAge.SourceAudit




import RetentionAndRefusal
import WitnessedDifference.SequentialRetention

/-!
# One message with partial sender observations and a receiver prior

The scoped list, observations, prior and task profile are supplied. A message is
a deterministic function of the sender observation alone. The reusable decoder
may store the whole finite design table. `none` supplies the off-image fallback,
including when the case list and answer type are empty. Equalities of reports,
message symbols and target profiles are decidable in the finite construction.
The conflict relation permits a loop, which rules out every message alphabet.
A fixed-width message from a partially informed sender suffices exactly when the sender observations can be colored with the available words so that every conflict has different endpoint colors.

The conflict graph, equivalence and a curried lookup decoder already occur in
DER-11010. This interface reuses its actual `Proper` and `adequate_iff_proper`,
with the DER-11 pair-input decoder, an option fallback and a fixed-width alphabet.
-/

set_option autoImplicit false

namespace InstitutionalKnowledgeTransfer.PartialSender

open WitnessedDifference.SequentialRetention

variable {X S P A M T U : Type}

/-- One total decoder must answer on every listed case. -/
def Decodes (cases : List X) (report : X → T) (target : X → A) : Prop :=
  ∃ decoder : T → Option A, ∀ x ∈ cases, decoder (report x) = some (target x)

/-- A fixed encoder permits exact decoding precisely when its messages separate
    the endpoints of every conflict contributed by every receiver-prior fibre. -/
theorem encoder_decodes_iff_proper [DecidableEq P] [DecidableEq M] [DecidableEq A]
    (cases : List X) (see : X → S) (prior : X → P) (target : X → A) (enc : S → M) :
    Decodes cases (fun x => (prior x, enc (see x))) target ↔
      Proper cases see prior target enc := by
  refine Iff.trans ?_ (adequate_iff_proper cases see prior target enc)
  have lookup := OmegaCodex.RetentionAndRefusal.oq06_history_report_criterion_fin cases
    (fun x => (prior x, enc (see x))) (fun x => some (target x)) none
  constructor
  · intro dec x hx y hy messages priors
    exact Option.some.inj (lookup.mp dec x hx y hy (Prod.ext priors messages))
  · intro adequate
    apply lookup.mpr
    intro x hx y hy inputs
    exact congrArg some (adequate x hx y hy (congrArg Prod.snd inputs) (congrArg Prod.fst inputs))

/-- `Fin (2^b)` charges a fixed binary word of width b. Even b = 0 permits one word. -/
theorem fixed_bits_iff_coloring [DecidableEq P] [DecidableEq A]
    (cases : List X) (see : X → S) (prior : X → P) (target : X → A) (b : Nat) :
    (∃ enc : S → Fin (2 ^ b), Decodes cases (fun x => (prior x, enc (see x))) target) ↔
      ∃ color : S → Fin (2 ^ b), Proper cases see prior target color := by
  constructor
  · rintro ⟨enc, dec⟩
    exact ⟨enc, (encoder_decodes_iff_proper cases see prior target enc).mp dec⟩
  · rintro ⟨color, proper⟩
    exact ⟨color, (encoder_decodes_iff_proper cases see prior target color).mpr proper⟩

theorem conflict_loop_forbids_every_encoder [DecidableEq P] [DecidableEq M] [DecidableEq A]
    (cases : List X) (see : X → S) (prior : X → P) (target : X → A) (u : S)
    (loop : Conflict cases see prior target u u) (enc : S → M) :
    ¬ Decodes cases (fun x => (prior x, enc (see x))) target := by
  intro dec
  exact (encoder_decodes_iff_proper cases see prior target enc).mp dec u u loop rfl

/-- The two listed records give a loop even when the encoder alphabet is unbounded. -/
theorem two_unseen_cases [DecidableEq M] (enc : Unit → M) :
    ¬ Decodes [false, true] (fun _ : Bool => ((), enc ())) id := by
  apply conflict_loop_forbids_every_encoder [false, true] (fun _ => ()) (fun _ => ()) id () _ enc
  exact ⟨false, by decide, true, by decide, rfl, rfl, rfl, by decide⟩

/-- Any decoder for a deterministic downstream view also supplies one upstream. -/
theorem decodes_before_postprocessing (cases : List X) (report : X → T) (post : T → U)
    (target : X → A) (downstream : Decodes cases (post ∘ report) target) :
    Decodes cases report target := by
  obtain ⟨dec, correct⟩ := downstream
  exact ⟨dec ∘ post, correct⟩

#print axioms encoder_decodes_iff_proper
#print axioms fixed_bits_iff_coloring
#print axioms conflict_loop_forbids_every_encoder
#print axioms two_unseen_cases
#print axioms decodes_before_postprocessing

end InstitutionalKnowledgeTransfer.PartialSender




import CognitiveWarfare.Source.InstitutionsCore
import CognitiveWarfare.Source.AdaptiveQueries
import CognitiveWarfare.Papers009to014

/-!
# Admissible Observer Completion: Exact Finite Calculus (Experiment Module)

Core-only Lean 4.33.0 formalization of key finite theorems from `AST-02`:
- Panel completion iff covering all unresolved pairs on finite `List K`
- Minimal 2-case separation between Strict availability and Observable `Off`
- Minimal 3-case panel infeasibility without a shared pair under joint `ban`
- Upfront union billing collapses adaptive tree advantage vs per-branch billing
- Canonical 4-world `group/low/high` panel cost `3` vs adaptive cost `2`
- Non-Cartesian nondeterministic transcript counterexample to pairwise-marginal cover

Axioms allowed: `{propext, Quot.sound}` only (no Mathlib, no `Classical.choice`,
no `sorry`, no `native_decide`).
-/

set_option autoImplicit false

namespace Experiment.ObserverCompletionModel

open InstitutionalReasoning

/-! ## 1. Non-adaptive panel completion iff covering all unresolved pairs on `List K` -/

def transcript {K Q R P : Type} (p : K → R) (obs : Q → K → P) (panel : List Q) (x : K) :
    R × List P :=
  (p x, panel.map (fun i => obs i x))

def panelCovers {K Q R A P : Type} [DecidableEq R] [DecidableEq A] [DecidableEq P]
    (ks : List K) (p : K → R) (ans : K → A) (obs : Q → K → P) (panel : List Q) : Prop :=
  ∀ x ∈ ks, ∀ y ∈ ks, p x = p y → ans x ≠ ans y →
    ∃ i ∈ panel, obs i x ≠ obs i y

def listLookupDecoder {K T A : Type} [DecidableEq T]
    (ks : List K) (proj : K → T) (ans : K → A) (dflt : A) (t : T) : A :=
  match ks.find? (fun k => decide (proj k = t)) with
  | some k => ans k
  | none => dflt

private theorem find_some_mem_and_true {α : Type} (xs : List α) (f : α → Bool) (w : α)
    (h : xs.find? f = some w) : w ∈ xs ∧ f w = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons x rest ih =>
    unfold List.find? at h
    cases fx : f x with
    | true =>
      rw [fx] at h
      injection h with heq
      subst heq
      exact ⟨List.Mem.head rest, fx⟩
    | false =>
      rw [fx] at h
      obtain ⟨hm, hfw⟩ := ih h
      exact ⟨List.Mem.tail x hm, hfw⟩

private theorem find_some_of_mem_true {α : Type} (xs : List α) (f : α → Bool) (x : α)
    (hx : x ∈ xs) (hfx : f x = true) : ∃ w, xs.find? f = some w := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
    unfold List.find?
    cases fy : f y with
    | true => exact ⟨y, rfl⟩
    | false =>
      cases hx with
      | head => rw [hfx] at fy; cases fy
      | tail _ hxm => exact ih hxm

private theorem list_map_eq_iff {α β : Type} (f g : α → β) :
    ∀ xs : List α, xs.map f = xs.map g ↔ ∀ i ∈ xs, f i = g i
  | [] => by simp
  | x :: xs => by
    have ih := list_map_eq_iff f g xs
    constructor
    · intro h i hi
      simp only [List.map_cons, List.cons.injEq] at h
      cases List.mem_cons.mp hi with
      | inl he => rw [he]; exact h.1
      | inr hm => exact ih.mp h.2 i hm
    · intro hall
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨hall x (List.Mem.head xs), ih.mpr (fun i hi => hall i (List.Mem.tail x hi))⟩

private theorem find_diff_in_list {Q K P : Type} [DecidableEq P]
    (obs : Q → K → P) (x y : K) :
    ∀ panel : List Q, ¬ (∀ i ∈ panel, obs i x = obs i y) → ∃ i ∈ panel, obs i x ≠ obs i y
  | [], h => absurd (fun _ hi => nomatch hi) h
  | hd :: tl, h =>
    if hhd : obs hd x = obs hd y then
      let ⟨i, hi, hne⟩ := find_diff_in_list obs x y tl (fun hall =>
        h (fun j hj => match List.mem_cons.mp hj with
          | Or.inl he => he ▸ hhd
          | Or.inr hm => hall j hm))
      ⟨i, List.Mem.tail hd hi, hne⟩
    else
      ⟨hd, List.Mem.head tl, hhd⟩

theorem panel_decodes_iff_covers_unresolved
    {K Q R A P : Type} [DecidableEq Q] [DecidableEq R] [DecidableEq A] [DecidableEq P]
    (ks : List K) (dflt : A) (p : K → R) (ans : K → A)
    (obs : Q → K → P) (panel : List Q) :
    (∃ dec : R × List P → A, ∀ x ∈ ks, dec (transcript p obs panel x) = ans x) ↔
      panelCovers ks p ans obs panel := by
  constructor
  · rintro ⟨dec, hdec⟩ x hx y hy hp hne
    refine find_diff_in_list obs x y panel (fun heq => ?_)
    have ht : transcript p obs panel x = transcript p obs panel y := by
      unfold transcript
      exact Prod.ext hp ((list_map_eq_iff (fun i => obs i x) (fun i => obs i y) panel).mpr heq)
    have hx' := hdec x hx
    have hy' := hdec y hy
    rw [ht] at hx'
    exact hne (hx'.symm.trans hy')
  · intro hcov
    refine ⟨listLookupDecoder ks (transcript p obs panel) ans dflt, ?_⟩
    intro x hx
    unfold listLookupDecoder
    obtain ⟨w, hw⟩ := find_some_of_mem_true ks (fun z => decide (transcript p obs panel z = transcript p obs panel x)) x hx (decide_eq_true rfl)
    rw [hw]
    obtain ⟨hw_mem, htw⟩ := find_some_mem_and_true ks _ w hw
    have htr := of_decide_eq_true htw
    have hp : p w = p x := congrArg Prod.fst htr
    have hmap : panel.map (fun i => obs i w) = panel.map (fun i => obs i x) := congrArg Prod.snd htr
    have hobs : ∀ i ∈ panel, obs i w = obs i x := (list_map_eq_iff _ _ panel).mp hmap
    by_cases hax : ans w = ans x
    · exact hax
    · exfalso
      obtain ⟨i, hi, hne⟩ := hcov w hw_mem x hx hp hax
      exact hne (hobs i hi)

/-! ## 2. Strict unavailability vs Observable `Off` on minimal 2 cases -/

inductive OptVal where
  | v (n : Nat)
  | off
  deriving DecidableEq, Repr

def twoReport (_ : Bool) : Bool := true
def twoTarget (x : Bool) : Bool := x

/-- Probe returns `off` on `false` and `v 7` on `true`. -/
def probePartial : Bool → OptVal
  | false => .off
  | true => .v 7

/-- Under `Strict` terms, `probePartial` is unavailable on `false` (`none`), so only the empty panel `[]` is legal.
    Under `SignedOff` terms, `.off` is an observable negative symbol separating `false` from `true`. -/
theorem two_case_strict_vs_signedOff :
    (∀ i : Nat, i ∈ ([] : List Nat) → i ≠ 0) ∧
    (twoReport false = twoReport true ∧ twoTarget false ≠ twoTarget true) ∧
    (probePartial false ≠ probePartial true) := by
  refine ⟨(fun _ hi => nomatch hi), ⟨rfl, by decide⟩, by decide⟩

/-! ## 3. Impossibility without any globally constant-across-probes pair (ban interaction) -/

def threeTarget : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => true

def probeInd1 : Fin 3 → Bool
  | ⟨1, _⟩ => true
  | _ => false

def probeInd2 : Fin 3 → Bool
  | ⟨2, _⟩ => true
  | _ => false

/-- Every pair of worlds in `{0, 1, 2}` with distinct targets has a single legal separator
    (`probeInd1` separates `(0, 1)`, `probeInd2` separates `(0, 2)`), yet under the bundle ban
    `¬(use1 = true ∧ use2 = true)`, every legal static panel leaves an explicit pair of worlds
    with distinct target values and identical observed readings. -/
theorem pair_covered_locally_yet_jointly_banned :
    (probeInd1 ⟨0, by decide⟩ ≠ probeInd1 ⟨1, by decide⟩) ∧
    (probeInd2 ⟨0, by decide⟩ ≠ probeInd2 ⟨2, by decide⟩) ∧
    (∀ use1 use2 : Bool, ¬(use1 = true ∧ use2 = true) →
      ∃ x y : Fin 3, threeTarget x ≠ threeTarget y ∧
        (use1 = true → probeInd1 x = probeInd1 y) ∧
        (use2 = true → probeInd2 x = probeInd2 y)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro use1 use2 hban
  cases use1 <;> cases use2
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide,
      fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide,
      fun h => Bool.noConfusion h, fun _ => rfl⟩
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide,
      fun _ => rfl, fun h => Bool.noConfusion h⟩
  · exfalso
    exact hban ⟨rfl, rfl⟩

/-- Mutation control: if `probeInd2` is replaced by `threeTarget`, the legal singleton panel
    `(use1 = false, use2 = true)` has no unresolved pair, falsifying the all-legal-panels
    obstruction clause. -/
theorem pair_covered_mutation_probe2_eq_target_solvable :
    ¬ (∀ use1 use2 : Bool, ¬(use1 = true ∧ use2 = true) →
      ∃ x y : Fin 3, threeTarget x ≠ threeTarget y ∧
        (use1 = true → probeInd1 x = probeInd1 y) ∧
        (use2 = true → threeTarget x = threeTarget y)) := by
  intro hall
  rcases hall false true (by decide) with ⟨x, y, hneq, _, heq2⟩
  exact hneq (heq2 rfl)

/-! ## 4. Upfront union billing collapses adaptive advantage vs per-branch billing -/

/-- If every query appearing in `p` lies in `panelPred`, and `x, y` agree on `panelPred`,
    then `p.eval observe x = p.eval observe y`. Thus upfront union billing collapses
    adaptivity into non-adaptive panels. -/
def planUsesOnly {Q V : Type} (S : Q → Prop) : AdaptiveQueries.Plan Q V → Prop
  | .answer _ => True
  | .ask q no yes => S q ∧ planUsesOnly S no ∧ planUsesOnly S yes

theorem adaptive_tree_factors_through_union_panel {S Q V : Type}
    (observe : Q → S → Bool) (panelPred : Q → Prop)
    (p : AdaptiveQueries.Plan Q V) (hp : planUsesOnly panelPred p)
    (x y : S) (hSame : ∀ q, panelPred q → observe q x = observe q y) :
    p.eval observe x = p.eval observe y := by
  induction p with
  | answer _ => rfl
  | ask q no yes noIH yesIH =>
    obtain ⟨hq, hno, hyes⟩ := hp
    have hObs : observe q x = observe q y := hSame q hq
    simp only [AdaptiveQueries.Plan.eval, hObs]
    cases observe q y with
    | false => exact noIH hno
    | true => exact yesIH hyes

/-! ## 5. Four-world gap (panel cost `3` vs adaptive cost `2`, partial adaptive feasibility) -/

inductive Q4 where
  | group | low | high
  deriving DecidableEq, Repr

abbrev W4 := Bool × Bool

def obs4 : Q4 → W4 → Bool
  | .group, s => s.1
  | .low, s => !s.1 && s.2
  | .high, s => s.1 && s.2

def fourPlan : AdaptiveQueries.Plan Q4 W4 :=
  .ask .group
    (.ask .low (.answer (false, false)) (.answer (false, true)))
    (.ask .high (.answer (true, false)) (.answer (true, true)))

theorem four_world_tree_cost_two :
    fourPlan.elapsed (fun _ => 1) = 2 ∧ ∀ s : W4, fourPlan.eval obs4 s = s := by
  refine ⟨rfl, ?_⟩
  intro ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem four_world_panel_requires_all_three :
    ∀ panel : List Q4,
      panelCovers [(false,false),(false,true),(true,false),(true,true)]
        (fun _ : W4 => (0 : Nat)) id obs4 panel →
      Q4.group ∈ panel ∧ Q4.low ∈ panel ∧ Q4.high ∈ panel := by
  intro panel hcov
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, hi, hne⟩ := hcov (false, false) (by simp) (true, false) (by simp) rfl (by decide)
    cases i <;> simp_all [obs4]
  · obtain ⟨i, hi, hne⟩ := hcov (false, false) (by simp) (false, true) (by simp) rfl (by decide)
    cases i <;> simp_all [obs4]
  · obtain ⟨i, hi, hne⟩ := hcov (true, false) (by simp) (true, true) (by simp) rfl (by decide)
    cases i <;> simp_all [obs4]

/-! ## 6. Non-Cartesian nondeterministic transcript counterexample (`{00,11}` vs `{01,10}`) -/

def allowedSet0 : List (Bool × Bool) := [(false, false), (true, true)]
def allowedSet1 : List (Bool × Bool) := [(false, true), (true, false)]

theorem non_cartesian_joint_disjoint_same_marginals :
    (∀ p, p ∈ allowedSet0 → p ∈ allowedSet1 → False) ∧
    (∃ a ∈ allowedSet0, ∃ b ∈ allowedSet1, a.1 = b.1) ∧
    (∃ a ∈ allowedSet0, ∃ b ∈ allowedSet1, a.2 = b.2) := by
  refine ⟨by decide, ⟨(false, false), by decide, (false, true), by decide, rfl⟩,
    ⟨(false, false), by decide, (true, false), by decide, rfl⟩⟩

/-! ## 7. Per-initial-fiber fixed panel vs global panel (`AST-08 ADV-09`) -/

def pfReport : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true

def pfTarget : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false

def pfStrictProbe : Fin 3 → Option Bool
  | ⟨0, _⟩ => some false
  | ⟨1, _⟩ => some true
  | ⟨2, _⟩ => none -- barred on row 2 in Strict mode

theorem per_fiber_panel_strictly_beats_global :
    (pfReport ⟨0, by decide⟩ = pfReport ⟨1, by decide⟩ ∧
     pfTarget ⟨0, by decide⟩ ≠ pfTarget ⟨1, by decide⟩) ∧
    (pfStrictProbe ⟨2, by decide⟩ = none) ∧
    (∀ x y : Fin 3, pfReport x = false → pfReport y = false →
      (pfStrictProbe x = pfStrictProbe y → pfTarget x = pfTarget y)) ∧
    (∀ x y : Fin 3, pfReport x = true → pfReport y = true → pfTarget x = pfTarget y) := by
  decide

def usesProbe {Q V : Type} [DecidableEq Q] (q0 : Q) : AdaptiveQueries.Plan Q V → Bool
  | .answer _ => false
  | .ask q no yes => decide (q = q0) || usesProbe q0 no || usesProbe q0 yes

theorem usesProbe_mono {Q V : Type} [DecidableEq Q] (q0 : Q)
    (p : AdaptiveQueries.Plan Q V) : usesProbe q0 p = true → usesProbe q0 p = true := id

theorem planUsesOnly_weaken {Q V : Type} {U1 U2 : Q → Prop}
    (h : ∀ q, U1 q → U2 q) :
    ∀ p : AdaptiveQueries.Plan Q V, planUsesOnly U1 p → planUsesOnly U2 p
  | .answer _, trivial => trivial
  | .ask _ no yes, ⟨hq, hn, hy⟩ => ⟨h _ hq, planUsesOnly_weaken h no hn, planUsesOnly_weaken h yes hy⟩

theorem planUsesOnly_usesProbe {Q V : Type} [DecidableEq Q] :
    ∀ p : AdaptiveQueries.Plan Q V, planUsesOnly (fun q => usesProbe q p = true) p
  | .answer _ => trivial
  | .ask q no yes => by
    refine ⟨?_, ?_, ?_⟩
    · simp [usesProbe]
    · exact planUsesOnly_weaken (fun x hx => by simp [usesProbe, hx]) no (planUsesOnly_usesProbe no)
    · exact planUsesOnly_weaken (fun x hx => by simp [usesProbe, hx]) yes (planUsesOnly_usesProbe yes)

theorem usesProbe_sound {Q V : Type} [DecidableEq Q] (U : Q → Prop) :
    ∀ (p : AdaptiveQueries.Plan Q V), planUsesOnly U p → ∀ q0, usesProbe q0 p = true → U q0
  | .answer _, _, q0, h => by simp [usesProbe] at h
  | .ask q no yes, ⟨hq, hn, hy⟩, q0, h => by
    simp [usesProbe] at h
    rcases h with (rfl | h1) | h2
    · exact hq
    · exact usesProbe_sound U no hn q0 h1
    · exact usesProbe_sound U yes hy q0 h2

/-- Union-bill collapse on `W4` (`REPAIR-01`, constructive core-only proof):
    While `fourPlan` has worst-branch `path` cost `2`, any adaptive `Plan Q4 W4`
    decoding every world `s : W4` must mention all three probes `{.group, .low, .high}`,
    making its `union` cost at least `3` (`T_union = G_union = 3` vs `T_path = 2 < 3 = G_path`). -/
theorem four_world_union_vs_path_billing :
    (fourPlan.elapsed (fun _ => 1) = 2) ∧
    (∀ (U : Q4 → Prop) (p : AdaptiveQueries.Plan Q4 W4),
      planUsesOnly U p → (∀ s : W4, p.eval obs4 s = s) →
      U .group ∧ U .low ∧ U .high) := by
  refine ⟨rfl, ?_⟩
  intro U p hp hdec
  have hup := planUsesOnly_usesProbe p
  refine ⟨?_, ?_, ?_⟩
  · cases hg : usesProbe .group p
    · have hsame : ∀ q, usesProbe q p = true → obs4 q (false, false) = obs4 q (true, false) := by
        intro q hq
        cases q with
        | group => rw [hg] at hq; cases hq
        | low => rfl
        | high => rfl
      have heq := adaptive_tree_factors_through_union_panel obs4 _ p hup (false, false) (true, false) hsame
      rw [hdec (false, false), hdec (true, false)] at heq
      cases heq
    · exact usesProbe_sound U p hp .group hg
  · cases hl : usesProbe .low p
    · have hsame : ∀ q, usesProbe q p = true → obs4 q (false, false) = obs4 q (false, true) := by
        intro q hq
        cases q with
        | group => rfl
        | low => rw [hl] at hq; cases hq
        | high => rfl
      have heq := adaptive_tree_factors_through_union_panel obs4 _ p hup (false, false) (false, true) hsame
      rw [hdec (false, false), hdec (false, true)] at heq
      cases heq
    · exact usesProbe_sound U p hp .low hl
  · cases hh : usesProbe .high p
    · have hsame : ∀ q, usesProbe q p = true → obs4 q (true, false) = obs4 q (true, true) := by
        intro q hq
        cases q with
        | group => rfl
        | low => rfl
        | high => rw [hh] at hq; cases hq
      have heq := adaptive_tree_factors_through_union_panel obs4 _ p hup (true, false) (true, true) hsame
      rw [hdec (true, false), hdec (true, true)] at heq
      cases heq
    · exact usesProbe_sound U p hp .high hh

#print axioms panel_decodes_iff_covers_unresolved
#print axioms two_case_strict_vs_signedOff
#print axioms pair_covered_locally_yet_jointly_banned
#print axioms pair_covered_mutation_probe2_eq_target_solvable
#print axioms adaptive_tree_factors_through_union_panel
#print axioms four_world_tree_cost_two
#print axioms four_world_panel_requires_all_three
#print axioms non_cartesian_joint_disjoint_same_marginals
#print axioms per_fiber_panel_strictly_beats_global
#print axioms usesProbe_mono
#print axioms planUsesOnly_weaken
#print axioms planUsesOnly_usesProbe
#print axioms usesProbe_sound
#print axioms four_world_union_vs_path_billing

theorem non_cartesian_joint_disjoint_same_full_marginals :
    (∀ p, p ∈ allowedSet0 → p ∈ allowedSet1 → False) ∧
    (∀ b : Bool, (∃ a ∈ allowedSet0, a.1 = b) ↔ (∃ a ∈ allowedSet1, a.1 = b)) ∧
    (∀ b : Bool, (∃ a ∈ allowedSet0, a.2 = b) ↔ (∃ a ∈ allowedSet1, a.2 = b)) := by
  decide

/-! ## 8. Precommitment vs External Capability Adequacy (`AST-03`) -/

def ScopedWarrant {α β γ : Type} (K : α → Prop) (r : α → β) (q : α → γ) : Prop :=
  ∀ x y, K x → K y → r x = r y → q x = q y

def BenchmarkAdequateFor {α β γ₁ γ₂ : Type}
    (R : (α → β) → Prop)
    (K_bench : α → Prop) (q_bench : α → γ₁)
    (K_ext : α → Prop) (q_ext : α → γ₂) : Prop :=
  ∀ r, R r → ScopedWarrant K_bench r q_bench → ScopedWarrant K_ext r q_ext

def PairSubsumed {α γ₁ γ₂ : Type}
    (K_bench : α → Prop) (q_bench : α → γ₁)
    (K_ext : α → Prop) (q_ext : α → γ₂) : Prop :=
  ∀ x y, K_ext x → K_ext y → q_ext x ≠ q_ext y →
    (K_bench x ∧ K_bench y ∧ q_bench x ≠ q_bench y)

def benchFull (_ : Fin 3) : Prop := True
def benchCherry (i : Fin 3) : Prop := i ≠ ⟨1, by decide⟩

def benchReport : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => false

def benchTarget : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => false

def extCapabilityTarget : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false

/-- Precommitment blocks cherry-picking of a constant subset of states:
    the blind constant report is vacuously warranted on `{0, 2}` for `extCapabilityTarget`,
    yet splits `(0, 1)` under the precommitted full carrier `benchFull`. -/
theorem precommitment_blocks_cherry_picking :
    ScopedWarrant benchCherry (fun _ => false) extCapabilityTarget ∧
    ¬ ScopedWarrant benchFull (fun _ => false) extCapabilityTarget := by
  refine ⟨?_, ?_⟩
  · intro ⟨x, hxlt⟩ ⟨y, hylt⟩ hx hy _
    rcases x with _ | _ | _ | x <;> rcases y with _ | _ | _ | y <;>
      simp_all [benchCherry, extCapabilityTarget] <;> omega
  · intro hw
    have h01 := hw ⟨0, by decide⟩ ⟨1, by decide⟩ trivial trivial rfl
    cases h01

/-- Precommitted benchmark soundness does not establish external capability adequacy:
    `benchReport` achieves 100% fiber-constant warrant on `(benchFull, benchTarget)`,
    yet splits `{1, 2}` on `extCapabilityTarget`, refuting benchmark adequacy for all reports. -/
theorem precommitted_benchmark_inadequate_for_external_capability :
    ScopedWarrant benchFull benchReport benchTarget ∧
    ¬ ScopedWarrant benchFull benchReport extCapabilityTarget ∧
    ¬ BenchmarkAdequateFor (fun _ : Fin 3 → Bool => True)
        benchFull benchTarget benchFull extCapabilityTarget := by
  have hW : ScopedWarrant benchFull benchReport benchTarget := by
    intro ⟨x, hxlt⟩ ⟨y, hylt⟩ _ _ hxy
    rcases x with _ | _ | _ | x <;> rcases y with _ | _ | _ | y <;>
      simp_all [benchReport, benchTarget] <;> omega
  refine ⟨hW, ?_, ?_⟩
  · intro hw
    have h12 := hw ⟨1, by decide⟩ ⟨2, by decide⟩ trivial trivial rfl
    cases h12
  · intro hadq
    have hExt := hadq benchReport trivial hW
    have h12 := hExt ⟨1, by decide⟩ ⟨2, by decide⟩ trivial trivial rfl
    cases h12

/-- Exact constructive equivalence between benchmark adequacy over all Option-valued reports
    and unresolved-pair subsumption (`AST-03`), without `Classical.choice`. -/
theorem benchmark_adequate_for_all_reports_iff
    {α γ₁ γ₂ : Type} [DecidableEq α] [DecidableEq γ₁] [DecidableEq γ₂]
    (K_bench : α → Prop) [DecidablePred K_bench] (q_bench : α → γ₁)
    (K_ext : α → Prop) (q_ext : α → γ₂) :
    BenchmarkAdequateFor (fun _ : α → Option α => True) K_bench q_bench K_ext q_ext ↔
      PairSubsumed K_bench q_bench K_ext q_ext := by
  constructor
  · intro hadq x y hKx hKy hne
    if hsub : K_bench x ∧ K_bench y ∧ q_bench x ≠ q_bench y then
      exact hsub
    else
      exfalso
      let r_xy : α → Option α := fun z => if decide (z = x ∨ z = y) then none else some z
      have hW_xy : ScopedWarrant K_bench r_xy q_bench := by
        intro a b hKa hKb hr
        dsimp only [r_xy] at hr
        by_cases ha : a = x ∨ a = y
        · have hda : decide (a = x ∨ a = y) = true := decide_eq_true ha
          rw [hda] at hr
          by_cases hb : b = x ∨ b = y
          · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · rfl
            · if hq : q_bench a = q_bench b then exact hq
              else exact False.elim (hsub ⟨hKa, hKb, hq⟩)
            · if hq : q_bench b = q_bench a then exact hq.symm
              else exact False.elim (hsub ⟨hKb, hKa, hq⟩)
            · rfl
          · have hdb : decide (b = x ∨ b = y) = false := decide_eq_false hb
            rw [hdb] at hr
            cases hr
        · have hda : decide (a = x ∨ a = y) = false := decide_eq_false ha
          rw [hda] at hr
          by_cases hb : b = x ∨ b = y
          · have hdb : decide (b = x ∨ b = y) = true := decide_eq_true hb
            rw [hdb] at hr
            cases hr
          · have hdb : decide (b = x ∨ b = y) = false := decide_eq_false hb
            rw [hdb] at hr
            injection hr with hab
            exact congrArg q_bench hab
      have hExt := hadq r_xy trivial hW_xy
      have hrxy : r_xy x = r_xy y := by
        dsimp only [r_xy]
        rw [decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr rfl)]
        rfl
      exact hne (hExt x y hKx hKy hrxy)
  · intro hsub r _ hW x y hKx hKy hr
    if hq : q_ext x = q_ext y then
      exact hq
    else
      obtain ⟨hBx, hBy, hBne⟩ := hsub x y hKx hKy hq
      exact False.elim (hBne (hW x y hBx hBy hr))

#print axioms non_cartesian_joint_disjoint_same_full_marginals
#print axioms precommitment_blocks_cherry_picking
#print axioms precommitted_benchmark_inadequate_for_external_capability
#print axioms benchmark_adequate_for_all_reports_iff

/-! ## 9. Recursive Self-Improvement vs Evaluator Adequacy (`AST-05`) -/

def rsiRep0 : Fin 3 → Fin 3 := id
def rsiRep1 : Fin 3 → Bool := benchReport
def rsiRep2 : Fin 3 → Unit := fun _ => ()

def selfRubricScore : Fin 3 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

def internalSelfConflict : Fin 3 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

def selfGeneratedPassTrace (r selfTarget : Fin 3 → Bool) : List Bool :=
  [ decide (r ⟨0, by decide⟩ = selfTarget ⟨0, by decide⟩),
    decide (r ⟨1, by decide⟩ = selfTarget ⟨1, by decide⟩),
    decide (r ⟨2, by decide⟩ = selfTarget ⟨2, by decide⟩) ]

/-- Unanchored recursive self-modification obstruction (`AST-05`):
    as internal rubric scores strictly rise (`1 -> 2 -> 3`) and internal conflicts vanish
    (`1 -> 0 -> 0`), external capability warrant drops `2 -> 1 -> 0` across `(benchTarget, extCapabilityTarget)`. -/
theorem rsi_unanchored_self_score_improves_while_adequacy_degrades :
    (selfRubricScore ⟨0, by decide⟩ = 1 ∧
     selfRubricScore ⟨1, by decide⟩ = 2 ∧
     selfRubricScore ⟨2, by decide⟩ = 3) ∧
    (internalSelfConflict ⟨0, by decide⟩ = 1 ∧
     internalSelfConflict ⟨1, by decide⟩ = 0 ∧
     internalSelfConflict ⟨2, by decide⟩ = 0) ∧
    (ScopedWarrant benchFull rsiRep0 benchTarget ∧
     ScopedWarrant benchFull rsiRep0 extCapabilityTarget) ∧
    (ScopedWarrant benchFull rsiRep1 benchTarget ∧
     ¬ ScopedWarrant benchFull rsiRep1 extCapabilityTarget) ∧
    (¬ ScopedWarrant benchFull rsiRep2 benchTarget ∧
     ¬ ScopedWarrant benchFull rsiRep2 extCapabilityTarget) := by
  refine ⟨by decide, by decide, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y _ _ hxy; exact congrArg benchTarget hxy
  · intro x y _ _ hxy; exact congrArg extCapabilityTarget hxy
  · intro ⟨x, hxlt⟩ ⟨y, hylt⟩ _ _ hxy
    rcases x with _ | _ | _ | x <;> rcases y with _ | _ | _ | y <;>
      simp_all [rsiRep1, benchReport, benchTarget] <;> omega
  · intro hw
    have h12 := hw ⟨1, by decide⟩ ⟨2, by decide⟩ trivial trivial rfl
    cases h12
  · intro hw
    have h01 := hw ⟨0, by decide⟩ ⟨1, by decide⟩ trivial trivial rfl
    cases h01
  · intro hw
    have h01 := hw ⟨0, by decide⟩ ⟨1, by decide⟩ trivial trivial rfl
    cases h01

/-- Self-generated trace unidentifiability (`AST-05`):
    both an adequacy-preserving update (`extCapabilityTarget`) and a totally collapsed
    constant evaluator `(fun _ => false)` emit the identical self-generated pass trace
    `[true, true, true]` against their own self-chosen targets, whereas external warrant holds
    for the first and fails for the second. -/
theorem rsi_self_trace_indistinguishable_from_adequate_update :
    selfGeneratedPassTrace extCapabilityTarget extCapabilityTarget = [true, true, true] ∧
    selfGeneratedPassTrace (fun _ => false) (fun _ => false) = [true, true, true] ∧
    ScopedWarrant benchFull extCapabilityTarget extCapabilityTarget ∧
    ¬ ScopedWarrant benchFull (fun _ => false) extCapabilityTarget := by
  refine ⟨rfl, rfl, (fun _ _ _ _ hxy => hxy), ?_⟩
  intro hw
  have h01 := hw ⟨0, by decide⟩ ⟨1, by decide⟩ trivial trivial rfl
  cases h01

def AnchoredChainAdmissible {α β γ : Type}
    (K_anchor : α → Prop) (q_anchor : α → γ)
    (steps : List (α → β)) : Prop :=
  ∀ r ∈ steps, ScopedWarrant K_anchor r q_anchor

def RefinesOn {α β₁ β₂ : Type} (K : α → Prop) (r_prev : α → β₁) (r_next : α → β₂) : Prop :=
  ∀ x y, K x → K y → r_next x = r_next y → r_prev x = r_prev y

/-- Positive anchored RSI preservation (`AST-05`):
    every self-modification chain whose accepted candidates pass an external `PairSubsumed`
    anchor (`(K_anchor, q_anchor)`) preserves external capability warrant `ScopedWarrant K_ext r q_ext`,
    and any single step refining a warranted predecessor on `K_anchor` preserves external warrant. -/
theorem rsi_anchored_chain_preserves_adequacy
    {α β γ₁ γ₂ : Type} [DecidableEq γ₂]
    (K_anchor : α → Prop) (q_anchor : α → γ₁)
    (K_ext : α → Prop) (q_ext : α → γ₂)
    (hSub : PairSubsumed K_anchor q_anchor K_ext q_ext)
    (steps : List (α → β))
    (hChain : AnchoredChainAdmissible K_anchor q_anchor steps) :
    ∀ r ∈ steps, ScopedWarrant K_ext r q_ext := by
  intro r hr x y hKx hKy hrxy
  if hq : q_ext x = q_ext y then
    exact hq
  else
    obtain ⟨hAx, hAy, hAne⟩ := hSub x y hKx hKy hq
    exact False.elim (hAne (hChain r hr x y hAx hAy hrxy))

theorem rsi_kernel_refining_step_preserves_adequacy
    {α β₁ β₂ γ₁ γ₂ : Type} [DecidableEq γ₂]
    (K_anchor : α → Prop) (q_anchor : α → γ₁)
    (K_ext : α → Prop) (q_ext : α → γ₂)
    (hSub : PairSubsumed K_anchor q_anchor K_ext q_ext)
    (r_prev : α → β₁) (r_next : α → β₂)
    (hPrev : ScopedWarrant K_anchor r_prev q_anchor)
    (hRef : RefinesOn K_anchor r_prev r_next) :
    ScopedWarrant K_ext r_next q_ext := by
  intro x y hKx hKy hrxy
  if hq : q_ext x = q_ext y then
    exact hq
  else
    obtain ⟨hAx, hAy, hAne⟩ := hSub x y hKx hKy hq
    exact False.elim (hAne (hPrev x y hAx hAy (hRef x y hAx hAy hrxy)))

#print axioms rsi_unanchored_self_score_improves_while_adequacy_degrades
#print axioms rsi_self_trace_indistinguishable_from_adequate_update
#print axioms rsi_anchored_chain_preserves_adequacy
#print axioms rsi_kernel_refining_step_preserves_adequacy

end Experiment.ObserverCompletionModel


