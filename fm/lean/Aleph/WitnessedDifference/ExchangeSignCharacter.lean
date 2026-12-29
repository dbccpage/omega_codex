import Aleph.«1.2.0.0.47.TorsorAndOperations»
import FiniteToContinuum.FiniteCyclicDuality

/-!
# Characters of the two-point exchange: the sign is not forced by the laws

Source: a core-only reconstruction of part of 19L57G1 at revision
217130a61a1c591d42f746f7508ffa27b6f7b03b, file
`research/admission_sign_shadow/lean/AdmissionSignShadow/Core.lean` (claim ledger entries
ASS-01 to ASS-03 of that tree; claim registry entries `L57-research-00/two-history-character`
and `L57-research-00/conditional-sign`). The source imports `Std` and declares its own
two-element carrier, exchange and Bool action. This file imports nothing of the source: it
states the character and label results on the existing C2 torsor of TorsorAndOperations
(DER-02: `C2`, `c2Mul`, `c2Displacement`, `c2_faithful_injective`), with the counterpart
map `counterpart` of PrimitiveDifference (DER-01).
Declaration names follow the source where the statement is the same. Proofs were rewritten.

What this file does not restate, because the repository already has it:
* the free involution of the source (`exchange_involutive`, `exchange_has_no_fixed_point`):
  DER-01 `counterpart_involution`, `counterpart_ne`;
* the action and the unique transporter (`act_identity`, `act_composition`,
  `unique_transporter`): DER-02 `c2Act_id`, `c2Act_mul`, `c2Act_transitive`,
  `c2Displacement_unique`;
* the additive form of the classification: DER-174 `character_is_index` states that the
  characters of Z/N with values in Z/N are the N index pairings, so at N = 2 there are two;
  the module imports it and states the correspondence with the exchange characters at N = 2
  (`der174_character_has_exchange_character` and the `characterIndex` statements).
New relative to those: the multiplicative form on the DER-02 group with polarity values, the
statement that the laws allow the trivial character, the conditional sign (the sign follows
only from a supplied nontriviality), the equivalence of nontriviality with faithfulness and
with label separation, and the classification of relative labels up to one global negation.
Also carried, because no module of the repository states it: the three-point statements of
the source (`three_cycle_is_not_involution`, `three_involution_has_fixed_point`,
`no_free_three_involution`; the
LocalGlobalObstruction countermodel `rt07_carrier_fixed_point_insufficient_fin3` is about
one map and does not state it).
Left out on purpose, each listed in docs/wdp_exchange_sign_character.md: the two-history
carrier and its erased endpoint (`histories_distinct`, `same_erased_endpoint`; the
counterpart on `Bool` plays that role here); the occurrence lists, the count calibration, the
pair correspondence and the mixing readouts (registry verdicts REFERENCE); the triple
presentation (`tripleSquares`, `two_coordinates_do_not_determine_third`); the report-section
and natural-choice block (`ReportSection`, `ObserverFamily`, `NaturalChoice`, `AdapterKernel`
and their five theorems; registry entry `section-type-mismatch`, REFERENCE, near DER-15); and
the files `ActualSectionAdapter.lean`, `FrozenPairBridge.lean` and `ReplayOccurrence.lean`,
which are tied to frozen 19L57G1 types.

Layer: formal distinction over the declared two-element carriers. Nothing here is an
operational specification or a performed witnessing, and nothing is a statement about a
physical system, a fermion or an experiment.

Content.
* An exchange character is a monoid map from `(C2, c2Mul)` to the polarities. There are
  exactly two, the trivial one and the sign (`character_classification` for at most two,
  `trivial_and_sign_are_characters` for both being characters and different). As elements
  of the structure: every character equals one of the two (`character_eq_trivial_or_sign`,
  through `ExchangeCharacter.ext`), the two differ (`trivial_ne_sign`), so the type has exactly
  two elements (`exactly_two_characters`). The character laws do not exclude the trivial one
  (`character_laws_do_not_force_nontrivial`).
* Only when operational nontriviality is supplied does the exchange `.r` carry the polarity
  `negative`, and then the character is the sign (`nontrivial_exchange_is_negative`,
  `nontrivial_character_unique`, `nontrivial_exchange_toInt`). Nontriviality is the same thing
  as faithfulness of the character (`operational_nontrivial_iff_faithful`) and as the relative
  values of a point and its counterpart being different
  (`operational_nontrivial_iff_labels_separate`).
* A relative label (the counterpart negates the label) is one of exactly two
  (`relative_label_classification`, `falsePositive_isRelativeLabel`,
  `falseNegative_isRelativeLabel`, `falsePositive_ne_falseNegative`), and the value at one
  point fixes it: the value `positive` at `false` gives `falsePositive`
  (`relative_label_unique_after_basepoint`; the other three cases follow by
  `global_neg_preserves_relative` and the classification). `global_neg_preserves_relative`
  relates the two. The sign read
  from either basepoint gives one of the two (`sign_relative_is_label`,
  `sign_global_basepoint_flip`).

Reading of the two equivalences. `operational_nontrivial_iff_faithful` and
`operational_nontrivial_iff_labels_separate` relate readings of one supplied character. They
are not evidence that nontriviality has been witnessed: a connector from an observation that
does not already contain the character stays open. No theorem here uses the field
`multiplicative`: on these carriers the identity law alone fixes the two maps, so
"character" is read no stronger than "map sending `e` to `positive`", and the classification
is a finite one, not a derivation of the sign.
* Three points: a rotation of three points is not an involution
  (`three_cycle_is_not_involution`) and every involution of three points has a fixed point
  (`three_involution_has_fixed_point`), so no fixed-point-free involution of three points
  exists (`no_free_three_involution`).

Admissions: the host logic (S0_lean_core_host) and the DER-02 carrier; for the conditional
statements, operational nontriviality and a basepoint value enter as hypotheses. The integer
calibration `toInt` is a chosen map.
-/

namespace WitnessedDifference.ExchangeSignCharacter

open OmegaCodex.PrimitiveDifference
open OmegaCodex.TorsorAndOperations

inductive Polarity where
  | positive
  | negative
deriving DecidableEq, Repr

namespace Polarity

def mul : Polarity → Polarity → Polarity
  | .positive, value => value
  | .negative, .positive => .negative
  | .negative, .negative => .positive

def neg : Polarity → Polarity
  | .positive => .negative
  | .negative => .positive

def toInt : Polarity → Int
  | .positive => 1
  | .negative => -1

theorem toInt_mul (a b : Polarity) : toInt (mul a b) = toInt a * toInt b := by
  cases a <;> cases b <;> decide

end Polarity

/-- A monoid map from the DER-02 exchange group to the polarities. -/
structure ExchangeCharacter where
  map : C2 → Polarity
  identity : map .e = .positive
  multiplicative : ∀ a b, map (c2Mul a b) = Polarity.mul (map a) (map b)

def trivialCharacter : ExchangeCharacter where
  map := fun _ => .positive
  identity := rfl
  multiplicative := by intro a b; cases a <;> cases b <;> rfl

def signCharacter : ExchangeCharacter where
  map := fun g => match g with
    | .e => .positive
    | .r => .negative
  identity := rfl
  multiplicative := by intro a b; cases a <;> cases b <;> rfl

def OperationalNontrivial (c : ExchangeCharacter) : Prop := c.map .r ≠ .positive

theorem character_classification (c : ExchangeCharacter) :
    (∀ g, c.map g = trivialCharacter.map g) ∨
      (∀ g, c.map g = signCharacter.map g) := by
  cases h : c.map .r with
  | positive =>
      left
      intro g
      cases g
      · exact c.identity
      · exact h
  | negative =>
      right
      intro g
      cases g
      · exact c.identity
      · exact h

theorem trivial_and_sign_are_characters :
    trivialCharacter.map .e = .positive ∧
      trivialCharacter.map .r = .positive ∧
      signCharacter.map .e = .positive ∧ signCharacter.map .r = .negative :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Two characters with the same map are equal: the two law fields are propositions, so
proof irrelevance identifies them once the maps agree (`funext`). -/
theorem ExchangeCharacter.ext {c d : ExchangeCharacter}
    (h : ∀ g, c.map g = d.map g) : c = d := by
  cases c with
  | mk m₁ i₁ h₁ =>
    cases d with
    | mk m₂ i₂ h₂ =>
      have hm : m₁ = m₂ := funext h
      subst hm
      rfl

/-- The type-level classification: every character is the trivial one or the sign. -/
theorem character_eq_trivial_or_sign (c : ExchangeCharacter) :
    c = trivialCharacter ∨ c = signCharacter :=
  (character_classification c).elim
    (fun h => Or.inl (ExchangeCharacter.ext h))
    (fun h => Or.inr (ExchangeCharacter.ext h))

theorem trivial_ne_sign : trivialCharacter ≠ signCharacter := fun h => by
  have e : Polarity.positive = Polarity.negative :=
    congrArg (fun c => ExchangeCharacter.map c .r) h
  cases e

/-- `ExchangeCharacter` has exactly two elements. -/
theorem exactly_two_characters :
    ∃ a b : ExchangeCharacter, a ≠ b ∧ ∀ c, c = a ∨ c = b :=
  ⟨trivialCharacter, signCharacter, trivial_ne_sign, character_eq_trivial_or_sign⟩

/-! ### The same two characters as the DER-174 indices at N = 2

DER-174 (`FiniteToContinuum.FiniteCyclicDuality.character_is_index`) states that an additive
character of Z/N with values in Z/N is `ofIndex N k` for its index `k < N`. At N = 2 the
index of an exchange character is 0 for the trivial one and 1 for the sign; the index map is
a bijection onto the indices below 2, and index 1 is exactly operational nontriviality. -/

/-- The DER-174 index of an exchange character: 0 for the trivial one, 1 for the sign. -/
def characterIndex (c : ExchangeCharacter) : Nat :=
  match c.map .r with
  | .positive => 0
  | .negative => 1

/-- The exchange character of an index mod 2. -/
def indexCharacter (k : Nat) : ExchangeCharacter :=
  if k % 2 = 0 then trivialCharacter else signCharacter

theorem characterIndex_lt_two (c : ExchangeCharacter) : characterIndex c < 2 := by
  unfold characterIndex
  split <;> decide

theorem indexCharacter_characterIndex (c : ExchangeCharacter) :
    indexCharacter (characterIndex c) = c := by
  rcases character_eq_trivial_or_sign c with h | h <;> subst h <;> rfl

theorem characterIndex_indexCharacter (k : Nat) (hk : k < 2) :
    characterIndex (indexCharacter k) = k := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl

theorem characterIndex_injective {c d : ExchangeCharacter}
    (h : characterIndex c = characterIndex d) : c = d := by
  rw [← indexCharacter_characterIndex c, ← indexCharacter_characterIndex d, h]

theorem characterIndex_eq_one_iff_nontrivial (c : ExchangeCharacter) :
    characterIndex c = 1 ↔ OperationalNontrivial c := by
  unfold characterIndex OperationalNontrivial
  cases h : c.map .r with
  | positive =>
      constructor
      · intro e
        cases e
      · intro hn
        exact absurd rfl hn
  | negative =>
      constructor
      · intro _ e
        cases e
      · intro _
        rfl

/-- Every DER-174 character of Z/2 is the index pairing of one exchange character. -/
theorem der174_character_has_exchange_character
    (φ : FiniteToContinuum.FiniteCyclicDuality.Character 2) :
    ∃ c : ExchangeCharacter, ∀ x,
      φ.toFun x =
        (FiniteToContinuum.FiniteCyclicDuality.ofIndex 2 (characterIndex c) (by decide)).toFun x :=
  ⟨indexCharacter (φ.toFun 1), by
    rw [characterIndex_indexCharacter _ (φ.lt 1)]
    exact (FiniteToContinuum.FiniteCyclicDuality.character_is_index (by decide) φ).2⟩

theorem character_laws_do_not_force_nontrivial :
    ¬ OperationalNontrivial trivialCharacter := fun h => h rfl

theorem nontrivial_exchange_is_negative (c : ExchangeCharacter)
    (h : OperationalNontrivial c) : c.map .r = .negative := by
  cases hc : c.map .r with
  | positive => exact False.elim (h hc)
  | negative => rfl

theorem nontrivial_character_unique (c : ExchangeCharacter)
    (h : OperationalNontrivial c) : ∀ g, c.map g = signCharacter.map g := by
  intro g
  cases g
  · exact c.identity
  · exact nontrivial_exchange_is_negative c h

theorem nontrivial_exchange_toInt (c : ExchangeCharacter)
    (h : OperationalNontrivial c) : Polarity.toInt (c.map .r) = -1 := by
  rw [nontrivial_exchange_is_negative c h]
  rfl

/-- Nontriviality is faithfulness, through DER-02 `c2_faithful_injective`. -/
theorem operational_nontrivial_iff_faithful (c : ExchangeCharacter) :
    OperationalNontrivial c ↔ ∀ a b, c.map a = c.map b → a = b := by
  constructor
  · intro h
    have hne : c.map .r ≠ c.map .e := by rw [c.identity]; exact h
    exact c2_faithful_injective c.map hne
  · intro hinj hpos
    have hre : c.map .r = c.map .e := by rw [c.identity]; exact hpos
    cases hinj .r .e hre

/-- The value of a point read relative to a basepoint: the character of the displacement. -/
def relativeValue (c : ExchangeCharacter) (base x : Bool) : Polarity :=
  c.map (c2Displacement base x)

theorem operational_nontrivial_iff_labels_separate (c : ExchangeCharacter) (base : Bool) :
    OperationalNontrivial c ↔
      relativeValue c base (counterpart base) ≠ relativeValue c base base := by
  cases base <;>
    · show c.map .r ≠ .positive ↔ c.map .r ≠ c.map .e
      rw [c.identity]

theorem sign_exchange_relative (base x : Bool) :
    relativeValue signCharacter base (counterpart x) =
      Polarity.neg (relativeValue signCharacter base x) := by
  cases base <;> cases x <;> rfl

theorem sign_global_basepoint_flip (x : Bool) :
    relativeValue signCharacter false x =
      Polarity.neg (relativeValue signCharacter true x) := by
  cases x <;> rfl

def IsRelativeLabel (label : Bool → Polarity) : Prop :=
  ∀ x, label (counterpart x) = Polarity.neg (label x)

def falsePositive : Bool → Polarity
  | false => .positive
  | true => .negative

def falseNegative : Bool → Polarity
  | false => .negative
  | true => .positive

theorem sign_relative_is_label (base : Bool) :
    IsRelativeLabel (relativeValue signCharacter base) :=
  fun x => sign_exchange_relative base x

theorem relative_label_classification (label : Bool → Polarity)
    (hrel : IsRelativeLabel label) :
    (∀ x, label x = falsePositive x) ∨
      (∀ x, label x = falseNegative x) := by
  have hs : label true = Polarity.neg (label false) := hrel false
  cases hf : label false with
  | positive =>
      left
      intro x
      cases x
      · exact hf
      · rw [hs, hf]; rfl
  | negative =>
      right
      intro x
      cases x
      · exact hf
      · rw [hs, hf]; rfl

theorem relative_label_unique_after_basepoint (label : Bool → Polarity)
    (hrel : IsRelativeLabel label) (hbase : label false = .positive) :
    ∀ x, label x = falsePositive x := by
  cases relative_label_classification label hrel with
  | inl h => exact h
  | inr h =>
      have contradiction : Polarity.negative = Polarity.positive :=
        (h false).symm.trans hbase
      cases contradiction

theorem falsePositive_isRelativeLabel : IsRelativeLabel falsePositive := by
  intro x; cases x <;> rfl

theorem falseNegative_isRelativeLabel : IsRelativeLabel falseNegative := by
  intro x; cases x <;> rfl

theorem falsePositive_ne_falseNegative : falsePositive ≠ falseNegative := fun h => by
  have e := congrFun h false
  cases e

theorem global_neg_preserves_relative (label : Bool → Polarity)
    (hrel : IsRelativeLabel label) :
    IsRelativeLabel (fun x => Polarity.neg (label x)) := by
  intro x
  show Polarity.neg (label (counterpart x)) = Polarity.neg (Polarity.neg (label x))
  rw [hrel x]

inductive ThreeHistory where
  | first
  | second
  | third
deriving DecidableEq, Repr

def rotateThree : ThreeHistory → ThreeHistory
  | .first => .second
  | .second => .third
  | .third => .first

theorem three_cycle_is_not_involution :
    ∃ h : ThreeHistory, rotateThree (rotateThree h) ≠ h :=
  ⟨.first, by decide⟩

theorem three_involution_has_fixed_point (f : ThreeHistory → ThreeHistory)
    (hinv : ∀ h, f (f h) = h) : ∃ h, f h = h := by
  cases h1 : f .first with
  | first => exact ⟨.first, h1⟩
  | second =>
      have h2 : f .second = .first := by rw [← h1]; exact hinv .first
      cases h3 : f .third with
      | first =>
          have e := hinv .third
          rw [h3, h1] at e
          cases e
      | second =>
          have e := hinv .third
          rw [h3, h2] at e
          cases e
      | third => exact ⟨.third, h3⟩
  | third =>
      have h3 : f .third = .first := by rw [← h1]; exact hinv .first
      cases h2 : f .second with
      | first =>
          have e := hinv .second
          rw [h2, h1] at e
          cases e
      | second => exact ⟨.second, h2⟩
      | third =>
          have e := hinv .second
          rw [h2, h3] at e
          cases e

theorem no_free_three_involution :
    ¬ ∃ f : ThreeHistory → ThreeHistory, (∀ h, f (f h) = h) ∧ (∀ h, f h ≠ h) :=
  fun ⟨f, hinv, hfree⟩ =>
    match three_involution_has_fixed_point f hinv with
    | ⟨h, hh⟩ => hfree h hh

end WitnessedDifference.ExchangeSignCharacter
