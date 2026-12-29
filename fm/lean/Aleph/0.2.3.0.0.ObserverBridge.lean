import Aleph.«0.0.0.0.5.Refinement»
import Aleph.«0.0.2.1.1.ZeroEquivalence»
import Aleph.«0.2.1.3.2.ImageFactorBridge»

/-!
# ObserverBridge — referee experiments (core Lean 4.35)

AuthorityEffect: None.

Everything below is stated over ADMITTED data: a state type `S`, observation
maps `QA : S → OA`, `QB : S → OB`, and Lean's own types, functions, equality
and propositional logic (the metatheory). Nothing is derived from `<>`.
The axiom report is printed at the end of the file.
Uses `Aleph.Obstruction.FiberConstant`, `Aleph.ImageFactor`,
`Aleph.ZeroEquivalence`, and `Aleph.Refinement` directly (no out-of-Aleph or
forward `0.2.4` imports).
-/
set_option autoImplicit false
namespace ObserverBridge
universe u v w

variable {S : Type u} {OA : Type v} {OB : Type w}

/-- Kernel inclusion: whatever A cannot tell apart, B cannot either. -/
def KerLE (QA : S → OA) (QB : S → OB) : Prop :=
  Aleph.Obstruction.FiberConstant QA QB

/-- A translation realizes B on the image of A. -/
def Translates (QA : S → OA) (QB : S → OB) : Prop :=
  Aleph.Obstruction.Factors QA QB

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
#print axioms ObserverBridge.pick_mem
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
instance : Decidable (KerLE q3A q3A) := by unfold KerLE Aleph.Obstruction.FiberConstant; infer_instance
instance : Decidable (KerLE q3A q3B) := by unfold KerLE Aleph.Obstruction.FiberConstant; infer_instance
theorem aligned_decides_pos : KerLE q3A q3A := by decide
theorem aligned_decides_neg : ¬ KerLE q3A q3B := by decide

end ObserverBridge

namespace Aleph.ReportDescent

open ObserverBridge Obstruction

universe u v w z
variable {X : Type u} {R : Type v} {Q : Type w} {T : Type z}

/-- Inclusion of the report kernel gives exactly one decoder on its actual
image (delegates to `Aleph.ImageFactor`). -/
theorem image_decoder_iff (p : X → R) (q : X → Q) :
    (∃ d : Aleph.ImageFactor.SubtypeImage p → Q,
      (∀ x, d ⟨p x, ⟨x, rfl⟩⟩ = q x) ∧
      ∀ d', (∀ x, d' ⟨p x, ⟨x, rfl⟩⟩ = q x) → d' = d) ↔ KerLE p q := by
  constructor
  · rintro ⟨d, hd, _⟩
    exact Aleph.ImageFactor.fiber_constant_of_subtype_decoder d hd
  · intro h
    obtain ⟨d, hd⟩ := (Aleph.ImageFactor.subtype_decoder_iff_fiber_constant p q).mpr h
    exact ⟨d, hd, fun d' hd' => funext fun r => Aleph.ImageFactor.subtype_decoder_unique hd' hd r⟩

/-- On the quotient by equality of reported values, `Quotient.lift` gives
a decoder from kernel inclusion without choosing a representative. -/
theorem quotient_decoder_iff (p : X → R) (q : X → Q) :
    Factors (Quotient.mk (Aleph.ZeroEquivalence.zeroSetoid (Aleph.ZeroEquivalence.kernelObs p))) q ↔
      KerLE p q :=
  ObsDescent.descend_exists_iff (Aleph.ZeroEquivalence.kernelObs p) q

/-- On the empty source, kernel inclusion is vacuous, while a total
translation would have to return an element of the empty need type. -/
theorem empty_inclusion_without_translation :
    KerLE emptyReport emptyAnswer ∧ ¬ Translates emptyReport emptyAnswer :=
  ⟨fun x => (nomatch x), empty_source_no_factors⟩

/-- A witnessed equal-report/unequal-need pair refutes kernel inclusion. -/
theorem witness_blocks_inclusion {p : X → R} {q : X → Q} {a b : X}
    (h : O p q a b) : ¬ KerLE p q :=
  fun includes => h.2 (includes a b h.1)

/-- With stable equality of need values, absence of an obstruction on every
pair suffices for kernel inclusion. -/
theorem inclusion_iff_no_witness (p : X → R) (q : X → Q)
    (stable : ∀ x y : Q, ¬ (x ≠ y) → x = y) :
    KerLE p q ↔ ∀ a b, ¬ O p q a b := by
  constructor
  · exact fun includes _ _ h => witness_blocks_inclusion h includes
  · exact fun none a b same => stable _ _ (fun differs => none a b ⟨same, differs⟩)

/-- An old-coordinate function transports the same witnessed obstruction. -/
theorem coarsened_witness {p : X → R} {q : X → Q} {a b : X}
    (h : O p q a b) (g : R → T) : O (g ∘ p) q a b :=
  ⟨congrArg g h.1, h.2⟩

/-- Successful decoding after adding a coordinate requires this coordinate
to distinguish the witnessed pair (delegates to `Aleph.Refinement`). -/
theorem added_coordinate_must_separate {p : X → R} {q : X → Q} {a b : X}
    (h : O p q a b) (extra : X → T) (decoded : Factors (Refinement.Joint p extra) q) :
    extra a ≠ extra b :=
  Refinement.added_coordinate_must_separate h extra decoded

/-- Computing the new coordinate from the old report preserves its witnessed
collision, and the resulting pair report cannot decode the need. -/
theorem derived_coordinate_blocks {p : X → R} {q : X → Q} {a b : X}
    (h : O p q a b) (g : R → T) : ¬ Factors (Refinement.Joint p (g ∘ p)) q :=
  fun decoded => added_coordinate_must_separate h (g ∘ p) decoded (congrArg g h.1)

#print axioms image_decoder_iff
#print axioms quotient_decoder_iff
#print axioms empty_inclusion_without_translation
#print axioms witness_blocks_inclusion
#print axioms inclusion_iff_no_witness
#print axioms coarsened_witness
#print axioms added_coordinate_must_separate
#print axioms derived_coordinate_blocks

end Aleph.ReportDescent

#print axioms ObserverBridge.kerLE_not_decidable_from_A_alone
#print axioms ObserverBridge.kerLE_not_decidable_misaligned
#print axioms ObserverBridge.aligned_decides_pos
#print axioms ObserverBridge.aligned_decides_neg
