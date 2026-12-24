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


