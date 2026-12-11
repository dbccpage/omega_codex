import Aleph.«1.2.0.0.25.FamilyKnowledge»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ScopedAuthorization.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Assert or demur, scoped authorization, determination and truth, pair-claim outcomes

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b.
* `research/actor_institution/lean/ResearchActorInstitution/Policy.lean`
  (`respond`, `respond_assert_iff`, `demur_carries_witness`, `demurred_known`,
  `demurred_total_iff`, `ScopedSound`, `knowsB_scoped_sound`, `scoped_sound_le_knowsB`,
  `scoped_sound_refuses_residual`, `authorization_not_correctness`, `same_never_supported`,
  `apart_never_refuted`, `apart_persists`, `same_refuted_persists`, `same_never_established`,
  `established_iff_eq`, `scoped_identity_not_absolute`);
* `research/actor_institution/lean/ResearchActorInstitution/Chain.lean`
  (`determination_not_truth`, `truth_is_a_further_question`, `truth_from_admitted_target`,
  `agreement_known_of_admitted`);
* `textbook/institutions/units/08_determination_is_not_truth.md`, `10_scoped_authorization.md`,
  `11_same_and_apart_outcomes.md` (read for the prose labels only).

Layer: formal distinction. The statements concern a decidable response policy on top of
`WitnessedDifference.FamilyKnowledge.Knows`, a hypothesis on authorization rules, and a
three-valued outcome of pair claims. Nothing here is a model of an institution, an authority or
of truth.

Interpretive labels. "Knows", "authorization", "determination", "truth", "assert", "demur" and
"settled" are labels for the definitions below (`Knows` is determination of a claim by the joint
signature; an "authorization rule" is a Boolean-valued function of carrier, family and claim).
No theorem statement depends on the reading. The related statement
`ProposalAdmissionBridge.evaluation_does_not_determine_authorization` (TFQ-0626) is a different
statement and is cited, not imported or restated.

Imports. `Knows`, `SigEq`, `Residual`, `residual_answerable`, `not_knows_iff_witness`,
`knows_member` and `exists_separator_of_not_sigEq` come from `FamilyKnowledge`;
`residual_answerable` is not restated here.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* chosen carrier: data are `Nat`s in a list `D`; claims and members are `Nat -> Nat`.
* `ScopedSound A`: a hypothesis on a rule `A` (it authorizes only known claims). It is NAMED
  and ASSUMED wherever used, never derived; `unsound_rule_exists` shows it is not automatic.
* chosen readouts: the policy asserts exactly when `Knows` holds (decided by `decide`); the
  demurral mark is `0` and settled values are shifted by one; residual pairs are listed in the
  order of `D` times `D`.
* target `t`: a supplied claim, admitted; agreement with it is `Agrees`.
* extension by an indicator member: the member `fun z => if z = x then 1 else 0` is supplied.
* three-valued `Outcome` and the two pair-claim shapes are chosen definitions.

Differences from the legacy statements. (1) `respond_demur_iff` and `respond_assert_iff` are
stated for the Prop `Knows` through `knowsB` defined as `decide (Knows ..)`; the legacy
`knowsB` is a separate Boolean and is linked by an equivalence lemma. (2) Residuals are a list
built from `D`; `mem_residualsL` links membership to the Prop `Residual`. (3) `Corr` is
renamed `Agrees`; `established_iff_eq` is carried as `same_survives_iff_eq` and
`scoped_identity_not_absolute` as `identity_not_absolute`; `demurred_total_iff` is stated with
"the demurred value is not the mark `0` on `D`" instead of the legacy `settledB` form, and
`demurred_zero_iff`, `demurred_settled` are dropped. (4) `truth_from_admitted_target` is carried together with
`agreement_known_of_admitted`, with a fixture showing the membership `t in Q` is needed.
(5) `evidence_is_not_a_digest` and `residual_answerable` are not carried (the latter is
imported). (6) The textbook items are prose; only the statements named in the Lean files are
carried. (7) `knowsB` greatest: stated as `knowsB` is scoped sound and bounds every scoped
sound rule from above; "greatest" is read in the pointwise order on rules.

Negative fixtures: `unsound_rule_exists` (ScopedSound is not automatic, so the hypothesis of
`scoped_sound_refuses_residual` is needed), `no_correctness_on_empty_carrier` and
`empty_carrier_no_determination_gap` (the `D <> []` hypothesis of
`authorization_not_correctness` and of `determination_not_truth` respectively is needed),
`agreement_not_known_without_target` (`t in Q` is needed), `identity_not_absolute` (sameness
is relative to the family), `demurral_fixture` and `demurral_marks_unsettled` (the policy and
the mark are not trivial).

NOT carried: any rule beyond scoped soundness (what a rightful authority may do), any link
from `knowsB` to truth, any claim about what the DAG notes TFQ-0592 or TFQ-0626 say beyond
the cross-reference. OPEN: no relation between `separatesB` and a rung/regime notion of
separation.
-/

namespace WitnessedDifference.ScopedAuthorization

open WitnessedDifference.FamilyKnowledge

/-! ## Helpers on `SigEq` -/

theorem sigEq_symm_local {Q : List (Nat → Nat)} {x y : Nat} (h : SigEq Q x y) : SigEq Q y x :=
  fun p hp => (h p hp).symm

theorem sigEq_trans_local {Q : List (Nat → Nat)} {x y z : Nat}
    (h1 : SigEq Q x y) (h2 : SigEq Q y z) : SigEq Q x z :=
  fun p hp => (h1 p hp).trans (h2 p hp)

/-! ## The policy -/

/-- The Boolean knowledge test, defined from the Prop. -/
def knowsB (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) : Bool :=
  decide (Knows D Q s)

theorem knowsB_iff (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) :
    knowsB D Q s = true ↔ Knows D Q s :=
  decide_eq_true_iff

/-- The residual pairs of `Q` for `s` on `D`, as a list in the order of `D` times `D`. -/
def residualsL (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) : List (Nat × Nat) :=
  (D.flatMap fun x => D.map fun y => (x, y)).filter
    fun p => decide (SigEq Q p.1 p.2 ∧ s p.1 ≠ s p.2)

theorem mem_residualsL (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) (x y : Nat) :
    (x, y) ∈ residualsL D Q s ↔ Residual D Q s x y := by
  unfold residualsL Residual
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl, rfl⟩, h⟩
    exact ⟨ha, hb, h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨⟨x, hx, y, hy, rfl, rfl⟩, h⟩

/-- A response: assert the claim, or demur and retain the residual pairs. -/
inductive Response where
  | assert
  | demur (residual : List (Nat × Nat))
  deriving DecidableEq

/-- The policy: assert a known claim, otherwise demur with the residuals. -/
def respond (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) : Response :=
  if knowsB D Q s = true then .assert else .demur (residualsL D Q s)

theorem respond_assert_iff (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) :
    respond D Q s = .assert ↔ Knows D Q s := by
  unfold respond
  rw [← knowsB_iff]
  cases knowsB D Q s <;> simp

theorem respond_demur_iff (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) :
    respond D Q s = .demur (residualsL D Q s) ↔ ¬ Knows D Q s := by
  unfold respond
  rw [← knowsB_iff]
  cases knowsB D Q s <;> simp

/-- A demurral carries a pair that the family cannot tell apart and on which the claim
differs. -/
theorem demur_carries_witness {D : List Nat} {Q : List (Nat → Nat)} {s : Nat → Nat}
    {R : List (Nat × Nat)} (h : respond D Q s = .demur R) :
    ∃ x y, (x, y) ∈ R ∧ x ∈ D ∧ y ∈ D ∧ SigEq Q x y ∧ s x ≠ s y := by
  have hk : ¬ Knows D Q s := by
    intro hk
    have := (respond_assert_iff D Q s).mpr hk
    rw [this] at h
    cases h
  have hR : R = residualsL D Q s := by
    have := (respond_demur_iff D Q s).mpr hk
    rw [this] at h
    exact (Response.demur.inj h).symm
  obtain ⟨x, hx, y, hy, hs, hne⟩ := (not_knows_iff_witness D Q s).mp hk
  exact ⟨x, y, hR ▸ (mem_residualsL D Q s x y).mpr ⟨hx, hy, hs, hne⟩, hx, hy, hs, hne⟩

/-- Fixture: the empty family on `[0, 1]` demurs on the identity claim, retaining a pair. -/
theorem demurral_fixture :
    respond [0, 1] [] (fun z => z) ≠ .assert ∧ (0, 1) ∈ residualsL [0, 1] [] (fun z => z) := by
  refine ⟨fun h => ?_, ?_⟩
  · have := (respond_assert_iff _ _ _).mp h
    exact absurd (this 0 (by decide) 1 (by decide) (by decide)) (by decide)
  · exact (mem_residualsL _ _ _ 0 1).mpr ⟨by decide, by decide, by decide, by decide⟩

/-! ## The demurred claim -/

/-- `x` is settled for `s`: every datum of `D` that `Q` cannot tell from `x` gets the same
value. -/
def Settled (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) (x : Nat) : Prop :=
  ∀ y, y ∈ D → SigEq Q x y → s x = s y

instance (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) (x : Nat) :
    Decidable (Settled D Q s x) := by
  unfold Settled; infer_instance

/-- The claim where settled (values shifted by one), the mark `0` elsewhere. -/
def demurred (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) (x : Nat) : Nat :=
  if Settled D Q s x then s x + 1 else 0

theorem settled_transfer {D : List Nat} {Q : List (Nat → Nat)} {s : Nat → Nat} {x y : Nat}
    (hy : y ∈ D) (hs : SigEq Q x y) (h : Settled D Q s x) : Settled D Q s y := by
  intro z hz hyz
  have hxy := h y hy hs
  have hxz := h z hz (sigEq_trans_local hs hyz)
  exact hxy.symm.trans hxz

/-- The demurred claim is known by the demurring family. -/
theorem demurred_known (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) :
    Knows D Q (demurred D Q s) := by
  intro x hx y hy hs
  unfold demurred
  by_cases hsx : Settled D Q s x
  · have hsy := settled_transfer hy hs hsx
    rw [if_pos hsx, if_pos hsy, hsx y hy hs]
  · have hsy : ¬ Settled D Q s y := fun hsy =>
      hsx (settled_transfer hx (sigEq_symm_local hs) hsy)
    rw [if_neg hsx, if_neg hsy]

/-- The demurred claim is settled everywhere on `D` exactly when the claim is known. -/
theorem demurred_total_iff (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) :
    (∀ x, x ∈ D → demurred D Q s x ≠ 0) ↔ Knows D Q s := by
  constructor
  · intro h x hx y hy hs
    have hx' : Settled D Q s x := by
      refine Decidable.byContradiction fun hn => h x hx ?_
      unfold demurred; rw [if_neg hn]
    exact hx' y hy hs
  · intro h x hx e
    unfold demurred at e
    by_cases hsx : Settled D Q s x
    · rw [if_pos hsx] at e; exact Nat.succ_ne_zero _ e
    · exact hsx fun y hy hs => h x hx y hy hs

/-- Fixture: on `[0, 1]` the empty family marks both data, while `[id]` settles `1` to `2`. -/
theorem demurral_marks_unsettled :
    demurred [0, 1] [] (fun z => z) 0 = 0 ∧ demurred [0, 1] [] (fun z => z) 1 = 0 ∧
    demurred [0, 1] [fun z => z] (fun z => z) 1 = 2 := by
  decide

/-! ## Authorization rules -/

/-- A rule reads carrier, family and claim and returns a verdict. -/
abbrev Rule := List Nat → List (Nat → Nat) → (Nat → Nat) → Bool

/-- ADMISSION: the rule authorizes only known claims. Assumed as a hypothesis, never derived. -/
def ScopedSound (A : Rule) : Prop := ∀ D Q s, A D Q s = true → Knows D Q s

theorem knowsB_scoped_sound : ScopedSound knowsB :=
  fun D Q s h => (knowsB_iff D Q s).mp h

/-- Every scoped sound rule authorizes only what `knowsB` authorizes. -/
theorem scoped_sound_le_knowsB {A : Rule} (h : ScopedSound A) :
    ∀ D Q s, A D Q s = true → knowsB D Q s = true :=
  fun D Q s hA => (knowsB_iff D Q s).mpr (h D Q s hA)

/-- A scoped sound rule refuses every claim with a residual. -/
theorem scoped_sound_refuses_residual {A : Rule} (h : ScopedSound A)
    {D : List Nat} {Q : List (Nat → Nat)} {s : Nat → Nat} {x y : Nat}
    (hr : Residual D Q s x y) : A D Q s = false := by
  cases hA : A D Q s with
  | false => rfl
  | true => exact absurd (h D Q s hA x hr.1 y hr.2.1 hr.2.2.1) hr.2.2.2

/-- Fixture: the hypothesis is needed. The rule that always authorizes is not scoped sound,
and it authorizes the identity claim of the empty family on `[0, 1]`, which has a residual. -/
theorem unsound_rule_exists :
    ¬ ScopedSound (fun _ _ _ => true) ∧
    Residual [0, 1] [] (fun z => z) 0 1 ∧
    (fun (_ : List Nat) (_ : List (Nat → Nat)) (_ : Nat → Nat) => true) [0, 1] [] (fun z => z)
      ≠ false := by
  refine ⟨fun h => ?_, ⟨by decide, by decide, by decide, by decide⟩, by decide⟩
  exact absurd (h [0, 1] [] (fun z => z) rfl 0 (by decide) 1 (by decide) (by decide))
    (by decide)

/-- `q` agrees with the target `t` on `D`. -/
def Agrees (D : List Nat) (q t : Nat → Nat) : Prop := ∀ x, x ∈ D → q x = t x

/-- On a nonempty carrier the knowledge test authorizes two constant claims that agree
nowhere. -/
theorem authorization_not_correctness (D : List Nat) (Q : List (Nat → Nat)) (hD : D ≠ []) :
    knowsB D Q (fun _ => 0) = true ∧ knowsB D Q (fun _ => 1) = true ∧
    ¬ Agrees D (fun _ => 0) (fun _ => 1) := by
  refine ⟨(knowsB_iff _ _ _).mpr (fun _ _ _ _ _ => rfl),
    (knowsB_iff _ _ _).mpr (fun _ _ _ _ _ => rfl), ?_⟩
  intro h
  match D, hD, h with
  | x :: _, _, h => exact Nat.zero_ne_one (h x List.mem_cons_self)

/-- Fixture: on the empty carrier the two constants agree, so `D <> []` is needed for
`authorization_not_correctness`. -/
theorem no_correctness_on_empty_carrier :
    Agrees [] (fun _ => 0) (fun _ => 1) :=
  fun _ hx => nomatch hx

/-! ## Determination is not truth -/

/-- On a nonempty carrier every family knows two claims that agree nowhere. -/
theorem determination_not_truth (D : List Nat) (Q : List (Nat → Nat)) (hD : D ≠ []) :
    ∃ q t : Nat → Nat, Knows D Q q ∧ Knows D Q t ∧ ¬ Agrees D q t :=
  ⟨fun _ => 0, fun _ => 1, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, by
    intro h
    match D, hD, h with
    | x :: _, _, h => exact Nat.zero_ne_one (h x List.mem_cons_self)⟩

/-- Fixture: on the empty carrier the conclusion of `determination_not_truth` fails for every
family, so `D <> []` is needed there. -/
theorem empty_carrier_no_determination_gap (Q : List (Nat → Nat)) :
    ¬ ∃ q t : Nat → Nat, Knows [] Q q ∧ Knows [] Q t ∧ ¬ Agrees [] q t :=
  fun ⟨_, _, _, _, h⟩ => h fun _ hx => nomatch hx

/-- Agreement of `q` with `t`, as a claim on the carrier. -/
def agreeQ (q t : Nat → Nat) (x : Nat) : Nat := if q x = t x then 1 else 0

/-- Truth is a further question: the empty family knows the constant `0` on `[0, 1]` but not
its agreement with the identity target. -/
theorem truth_is_a_further_question :
    Knows [0, 1] [] (fun _ => 0) ∧ ¬ Knows [0, 1] [] (agreeQ (fun _ => 0) (fun x => x)) := by
  unfold agreeQ
  decide

/-- With the target admitted as a member, agreement with it makes the claim known. -/
theorem truth_from_admitted_target {D : List Nat} {Q : List (Nat → Nat)} {q t : Nat → Nat}
    (ht : t ∈ Q) (hc : Agrees D q t) : Knows D Q q := by
  intro x hx y hy hs
  exact (hc x hx).trans ((hs t ht).trans (hc y hy).symm)

/-- With the target admitted, agreement with it is known too. -/
theorem agreement_known_of_admitted {D : List Nat} {Q : List (Nat → Nat)} {q t : Nat → Nat}
    (ht : t ∈ Q) (hq : Knows D Q q) : Knows D Q (agreeQ q t) := by
  intro x hx y hy hs
  have e1 : q x = q y := hq x hx y hy hs
  have e2 : t x = t y := hs t ht
  simp only [agreeQ, e1, e2]

/-- Fixture: without `t in Q` the claim `id` agrees with the target `id` but is not known by
the empty family. -/
theorem agreement_not_known_without_target :
    Agrees [0, 1] (fun z => z) (fun z => z) ∧ ¬ Knows [0, 1] [] (fun z => z) :=
  ⟨fun _ _ => rfl, by decide⟩

/-! ## Pair claims -/

inductive PairClaim where
  | same (x y : Nat)
  | apart (x y : Nat)

inductive Outcome where
  | supported
  | refuted
  | unresolved
  deriving DecidableEq

/-- Some member of `Q` separates `x` and `y`. -/
def separatesB (Q : List (Nat → Nat)) (x y : Nat) : Bool :=
  Q.any fun p => decide (p x ≠ p y)

theorem separatesB_iff (Q : List (Nat → Nat)) (x y : Nat) :
    separatesB Q x y = true ↔ ¬ SigEq Q x y := by
  unfold separatesB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hd⟩ hs
    exact of_decide_eq_true hd (hs p hp)
  · intro hs
    obtain ⟨p, hp, hne⟩ := exists_separator_of_not_sigEq hs
    exact ⟨p, hp, decide_eq_true hne⟩

/-- The outcome of a pair claim against a family. -/
def outcome (Q : List (Nat → Nat)) : PairClaim → Outcome
  | .same x y => if separatesB Q x y = true then .refuted else .unresolved
  | .apart x y => if separatesB Q x y = true then .supported else .unresolved

/-- A claim of sameness is never supported. -/
theorem same_never_supported (Q : List (Nat → Nat)) (x y : Nat) :
    outcome Q (.same x y) ≠ .supported := by
  unfold outcome
  cases h : separatesB Q x y <;> simp [h]

/-- A claim of apartness is never refuted. -/
theorem apart_never_refuted (Q : List (Nat → Nat)) (x y : Nat) :
    outcome Q (.apart x y) ≠ .refuted := by
  unfold outcome
  cases h : separatesB Q x y <;> simp [h]

theorem same_refuted_iff (Q : List (Nat → Nat)) (x y : Nat) :
    outcome Q (.same x y) = .refuted ↔ ¬ SigEq Q x y := by
  rw [← separatesB_iff]
  unfold outcome
  cases h : separatesB Q x y <;> simp [h]

theorem apart_supported_iff (Q : List (Nat → Nat)) (x y : Nat) :
    outcome Q (.apart x y) = .supported ↔ ¬ SigEq Q x y := by
  rw [← separatesB_iff]
  unfold outcome
  cases h : separatesB Q x y <;> simp [h]

/-- `Q'` keeps every member of `Q`. -/
def Extends (Q Q' : List (Nat → Nat)) : Prop := ∀ p, p ∈ Q → p ∈ Q'

/-- Supported apartness persists under extension. -/
theorem apart_persists {Q Q' : List (Nat → Nat)} (hext : Extends Q Q') {x y : Nat}
    (h : outcome Q (.apart x y) = .supported) : outcome Q' (.apart x y) = .supported := by
  have key : ∀ hs : SigEq Q' x y, SigEq Q x y := fun hs p hp => hs p (hext p hp)
  exact (apart_supported_iff Q' x y).mpr (fun hs => (apart_supported_iff Q x y).mp h (key hs))

/-- A refuted sameness persists under extension. -/
theorem same_refuted_persists {Q Q' : List (Nat → Nat)} (hext : Extends Q Q') {x y : Nat}
    (h : outcome Q (.same x y) = .refuted) : outcome Q' (.same x y) = .refuted := by
  have key : ∀ hs : SigEq Q' x y, SigEq Q x y := fun hs p hp => hs p (hext p hp)
  exact (same_refuted_iff Q' x y).mpr (fun hs => (same_refuted_iff Q x y).mp h (key hs))

/-- For different data every family has an extension refuting their sameness. -/
theorem same_never_established {x y : Nat} (hxy : x ≠ y) (Q : List (Nat → Nat)) :
    ∃ Q', Extends Q Q' ∧ outcome Q' (.same x y) = .refuted := by
  refine ⟨Q ++ [fun z => if z = x then 1 else 0], fun p hp => ?_, ?_⟩
  · exact List.mem_append_left _ hp
  rw [same_refuted_iff]
  intro hs
  have h1 := hs (fun z => if z = x then 1 else 0) (List.mem_append_right _ List.mem_cons_self)
  have hyx : ¬ y = x := fun e => hxy e.symm
  simp only [if_pos, if_neg hyx] at h1
  exact Nat.one_ne_zero h1

/-- Sameness survives every extension exactly for a datum and itself. -/
theorem same_survives_iff_eq (Q : List (Nat → Nat)) (x y : Nat) :
    (∀ Q', Extends Q Q' → SigEq Q' x y) ↔ x = y := by
  constructor
  · intro h
    refine Decidable.byContradiction fun ne => ?_
    · obtain ⟨Q', hext, hr⟩ := same_never_established (Q := Q) ne
      exact absurd (h Q' hext) ((same_refuted_iff Q' x y).mp hr)
  · intro e Q' _ p _
    rw [e]

/-- The sameness verdict relative to a family. -/
def sameRel (Q : List (Nat → Nat)) (x y : Nat) : Bool :=
  Q.all fun p => decide (p x = p y)

theorem sameRel_iff (Q : List (Nat → Nat)) (x y : Nat) : sameRel Q x y = true ↔ SigEq Q x y := by
  unfold sameRel
  rw [List.all_eq_true]
  constructor
  · exact fun h p hp => by simpa using h p hp
  · exact fun h p hp => by simpa using h p hp

/-- Fixture: `0` and `1` are the same for the empty family and apart for `[id]`. -/
theorem identity_not_absolute :
    sameRel [] 0 1 = true ∧ sameRel [fun z => z] 0 1 = false := by
  decide

end WitnessedDifference.ScopedAuthorization
