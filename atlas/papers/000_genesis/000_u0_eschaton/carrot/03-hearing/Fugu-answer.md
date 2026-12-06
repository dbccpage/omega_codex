Compilation check: the following standalone `CarrotRoom.lean` type-checks using only `import Std`. It contains no `sorry` and introduces no axioms.

```lean
import Std

namespace CarrotRoom

/-! ## The fixed physical scene -/

inductive Person where
  | alice
  | bob
  deriving DecidableEq, BEq, Repr

theorem Person.exhaustive (p : Person) :
    p = Person.alice ∨ p = Person.bob := by
  cases p with
  | alice => exact Or.inl rfl
  | bob   => exact Or.inr rfl

theorem Person.alice_ne_bob :
    Person.alice ≠ Person.bob := by
  decide

inductive CarrotInRoom where
  | onlyCarrot
  deriving DecidableEq, BEq, Repr

inductive TableInRoom where
  | onlyTable
  deriving DecidableEq, BEq, Repr

abbrev WindowInRoom := Empty

theorem only_one_carrot (c : CarrotInRoom) :
    c = CarrotInRoom.onlyCarrot := by
  cases c
  rfl

theorem only_one_table (t : TableInRoom) :
    t = TableInRoom.onlyTable := by
  cases t
  rfl

theorem no_windows : WindowInRoom → False :=
  fun w => nomatch w

inductive PhysicalColour where
  | white
  | orange
  deriving DecidableEq, BEq, Repr

inductive RoomSurface where
  | northWall
  | southWall
  | eastWall
  | westWall
  | floor
  | ceiling
  | door
  deriving DecidableEq, BEq, Repr

structure Room where
  surfaceColour : RoomSurface → PhysicalColour

def theRoom : Room where
  surfaceColour := fun _ => PhysicalColour.white

structure Table where
  uniformColour : PhysicalColour
  deriving DecidableEq, BEq, Repr

def theTable : Table where
  uniformColour := PhysicalColour.white

structure Cylinder where
  lengthCm   : Nat
  diameterCm : Nat
  deriving DecidableEq, BEq, Repr

structure Carrot where
  body : Cylinder
  greenShootCount : Nat
  uniformColour : PhysicalColour
  deriving DecidableEq, BEq, Repr

def theCarrot : Carrot where
  body := {
    lengthCm   := 25
    diameterCm := 5
  }
  greenShootCount := 0
  uniformColour := PhysicalColour.orange

structure Scene where
  room       : Room
  present    : Person → Bool
  tableAt    : TableInRoom → Table
  carrotAt   : CarrotInRoom → Carrot
  carrotOn   : CarrotInRoom → TableInRoom
  artificialWhiteLight : Bool

def theScene : Scene where
  room := theRoom
  present := fun _ => true
  tableAt := fun _ => theTable
  carrotAt := fun _ => theCarrot
  carrotOn := fun _ => TableInRoom.onlyTable
  artificialWhiteLight := true

theorem both_people_present (p : Person) :
    theScene.present p = true := rfl

theorem room_is_entirely_white (s : RoomSurface) :
    theScene.room.surfaceColour s = PhysicalColour.white := rfl

theorem table_is_totally_white :
    (theScene.tableAt .onlyTable).uniformColour =
      PhysicalColour.white := rfl

theorem carrot_length_is_25_cm :
    (theScene.carrotAt .onlyCarrot).body.lengthCm = 25 := rfl

theorem carrot_diameter_is_5_cm :
    (theScene.carrotAt .onlyCarrot).body.diameterCm = 5 := rfl

theorem carrot_has_no_green_shoots :
    (theScene.carrotAt .onlyCarrot).greenShootCount = 0 := rfl

theorem carrot_is_uniformly_orange :
    (theScene.carrotAt .onlyCarrot).uniformColour =
      PhysicalColour.orange := rfl

theorem carrot_is_on_the_only_table :
    theScene.carrotOn .onlyCarrot = TableInRoom.onlyTable := rfl

theorem room_is_artificially_lit :
    theScene.artificialWhiteLight = true := rfl

inductive EnvironmentalPatch where
  | roomSurface (surface : RoomSurface)
  | tableSurface
  | carrotSurface
  deriving DecidableEq, BEq, Repr

def patchColour : EnvironmentalPatch → PhysicalColour
  | .roomSurface s =>
      theScene.room.surfaceColour s
  | .tableSurface =>
      (theScene.tableAt .onlyTable).uniformColour
  | .carrotSurface =>
      (theScene.carrotAt .onlyCarrot).uniformColour

theorem only_the_carrot_is_orange (p : EnvironmentalPatch) :
    patchColour p = PhysicalColour.orange ↔
      p = EnvironmentalPatch.carrotSurface := by
  cases p <;>
    simp [patchColour, theScene, theRoom, theTable, theCarrot]

/-! ## Public words and person-indexed private experiences -/

inductive ColourWord where
  | white
  | orange
  deriving DecidableEq, BEq, Repr

inductive AliceQuale where
  | whiteExperience
  | carrotExperience
  deriving DecidableEq, Repr

inductive BobQuale where
  | whiteExperience
  | carrotExperience
  deriving DecidableEq, Repr

def ColourExperience : Person → Type
  | .alice => AliceQuale
  | .bob   => BobQuale

namespace AliceQuale

def see : PhysicalColour → AliceQuale
  | .white  => .whiteExperience
  | .orange => .carrotExperience

def publicName : AliceQuale → ColourWord
  | .whiteExperience  => .white
  | .carrotExperience => .orange

end AliceQuale

namespace BobQuale

def see : PhysicalColour → BobQuale
  | .white  => .whiteExperience
  | .orange => .carrotExperience

def publicName : BobQuale → ColourWord
  | .whiteExperience  => .white
  | .carrotExperience => .orange

end BobQuale

def seeColour :
    (p : Person) → PhysicalColour → ColourExperience p
  | .alice, c => AliceQuale.see c
  | .bob,   c => BobQuale.see c

def nameExperience :
    (p : Person) → ColourExperience p → ColourWord
  | .alice, q => AliceQuale.publicName q
  | .bob,   q => BobQuale.publicName q

def orangeFor (p : Person) : ColourExperience p :=
  seeColour p PhysicalColour.orange

def orangeForAlice : AliceQuale :=
  orangeFor Person.alice

def orangeForBob : BobQuale :=
  orangeFor Person.bob

theorem carrot_experience_is_orange_for_each (p : Person) :
    seeColour p
        ((theScene.carrotAt .onlyCarrot).uniformColour) =
      orangeFor p := by
  rfl

theorem each_person_calls_it_orange (p : Person) :
    nameExperience p (orangeFor p) = ColourWord.orange := by
  cases p <;> rfl

theorem same_public_colour_word :
    nameExperience .alice orangeForAlice =
      nameExperience .bob orangeForBob := rfl

/-
`orangeForAlice = orangeForBob` is intentionally ill-typed:
the two private experiences have different Lean types. Public agreement
does not supply a comparison between private qualia.
-/

/-! ## One fixed episode of Bob seeing this carrot -/

structure BobSeeing where
  patch : EnvironmentalPatch
  quale : BobQuale
  deriving DecidableEq, Repr

def theSeeing : BobSeeing where
  patch := EnvironmentalPatch.carrotSurface
  quale :=
    BobQuale.see
      (patchColour EnvironmentalPatch.carrotSurface)

theorem theSeeing_is_of_the_carrot :
    theSeeing.patch = EnvironmentalPatch.carrotSurface := rfl

theorem theSeeing_quale_is_orange_for_bob :
    theSeeing.quale = orangeForBob := rfl

/-! ### Adjectival reading -/

inductive AppearedColour where
  | white
  | orange
  deriving DecidableEq, BEq, Repr

def adjectivalContent : BobQuale → AppearedColour
  | .whiteExperience  => .white
  | .carrotExperience => .orange

def carrotLooksTo (e : BobSeeing) : AppearedColour :=
  adjectivalContent e.quale

/-- Orange qualifies the carrot as it is presented to Bob. -/
def LooksOrangeAdjectival (e : BobSeeing) : Prop :=
  carrotLooksTo e = AppearedColour.orange

/-! ### Adverbial reading -/

inductive SeeingManner where
  | whitely
  | orangely
  deriving DecidableEq, BEq, Repr

def adverbialContent : BobQuale → SeeingManner
  | .whiteExperience  => .whitely
  | .carrotExperience => .orangely

def bobSeesCarrot (e : BobSeeing) : SeeingManner :=
  adverbialContent e.quale

/-- Orange characterizes Bob's manner of seeing. -/
def LooksOrangeAdverbial (e : BobSeeing) : Prop :=
  bobSeesCarrot e = SeeingManner.orangely

theorem actual_episode_adjectival :
    LooksOrangeAdjectival theSeeing := rfl

theorem actual_episode_adverbial :
    LooksOrangeAdverbial theSeeing := rfl

theorem content_readings_agree (q : BobQuale) :
    adjectivalContent q = AppearedColour.orange ↔
      adverbialContent q = SeeingManner.orangely := by
  cases q <;> simp [adjectivalContent, adverbialContent]

/--
In this model both readings are functions of the same quale. Thus they
differ in the type and locus of predication, but not in truth value.
-/
theorem adjectival_iff_adverbial (e : BobSeeing) :
    LooksOrangeAdjectival e ↔ LooksOrangeAdverbial e := by
  change
    adjectivalContent e.quale = AppearedColour.orange ↔
      adverbialContent e.quale = SeeingManner.orangely
  exact content_readings_agree e.quale

/--
A richer model can make the attributed colour and manner independent,
showing that the preceding equivalence is a modeling choice rather than
a logical truth.
-/
structure SplitAppearance where
  attributedToCarrot : AppearedColour
  mannerOfSeeing : SeeingManner
  deriving DecidableEq, Repr

def splitWitness : SplitAppearance where
  attributedToCarrot := AppearedColour.orange
  mannerOfSeeing := SeeingManner.whitely

theorem richer_model_can_separate_the_readings :
    splitWitness.attributedToCarrot = AppearedColour.orange ∧
      splitWitness.mannerOfSeeing ≠ SeeingManner.orangely :=
  ⟨rfl, by decide⟩

/-! ### Provenance of the visual and verbal conclusions -/

/--
The physical colour is supplied by the scene; obtaining Bob's quale
also uses the stipulated perception function `BobQuale.see`.
-/
theorem visual_fact_uses_scene_and_perception :
    BobQuale.see
        (theScene.carrotAt CarrotInRoom.onlyCarrot).uniformColour =
      orangeForBob := by
  rw [carrot_is_uniformly_orange]
  rfl

/-- Obtaining the word additionally uses Bob's naming function. -/
theorem naming_fact_uses_speech_clause :
    BobQuale.publicName orangeForBob = ColourWord.orange := rfl

/--
A public word alone does not determine a private quale if the
perception and naming clauses are not independently fixed.
-/
def invertedSee : PhysicalColour → BobQuale
  | .white  => BobQuale.carrotExperience
  | .orange => BobQuale.whiteExperience

def invertedName : BobQuale → ColourWord
  | .whiteExperience  => ColourWord.orange
  | .carrotExperience => ColourWord.white

theorem inverted_bob_uses_the_same_public_words (c : PhysicalColour) :
    invertedName (invertedSee c) =
      BobQuale.publicName (BobQuale.see c) := by
  cases c <;> rfl

theorem same_word_can_accompany_different_private_qualia :
    invertedName (invertedSee PhysicalColour.orange) =
        BobQuale.publicName (BobQuale.see PhysicalColour.orange) ∧
      invertedSee PhysicalColour.orange ≠
        BobQuale.see PhysicalColour.orange :=
  ⟨rfl, by decide⟩

/-! ## Discussion, without agreement as a structural field -/

inductive Topic where
  | carrotColour (carrot : CarrotInRoom)
  deriving DecidableEq, BEq, Repr

structure Utterance where
  speaker  : Person
  listener : Person
  topic    : Topic
  word     : ColourWord
  deriving DecidableEq, BEq, Repr

structure Discussion where
  first : Utterance
  reply : Utterance

  firstRoute :
    first.speaker = Person.alice ∧
    first.listener = Person.bob

  replyRoute :
    reply.speaker = Person.bob ∧
    reply.listener = Person.alice

  firstTopic :
    first.topic = Topic.carrotColour .onlyCarrot

  replyTopic :
    reply.topic = Topic.carrotColour .onlyCarrot

def theDiscussion : Discussion where
  first := {
    speaker := Person.alice
    listener := Person.bob
    topic := Topic.carrotColour .onlyCarrot
    word := ColourWord.orange
  }
  reply := {
    speaker := Person.bob
    listener := Person.alice
    topic := Topic.carrotColour .onlyCarrot
    word := ColourWord.orange
  }
  firstRoute := ⟨rfl, rfl⟩
  replyRoute := ⟨rfl, rfl⟩
  firstTopic := rfl
  replyTopic := rfl

def Discussion.publiclyAgrees (d : Discussion) : Prop :=
  d.first.word = d.reply.word

theorem actual_alice_says_orange :
    theDiscussion.first.word = ColourWord.orange := rfl

theorem actual_bob_says_orange :
    theDiscussion.reply.word = ColourWord.orange := rfl

theorem the_discussion_publicly_agrees :
    theDiscussion.publiclyAgrees := rfl

/-- Agreement is contingent, not part of `Discussion`'s structure. -/
def dissentingDiscussion : Discussion where
  first := {
    speaker := Person.alice
    listener := Person.bob
    topic := Topic.carrotColour .onlyCarrot
    word := ColourWord.white
  }
  reply := {
    speaker := Person.bob
    listener := Person.alice
    topic := Topic.carrotColour .onlyCarrot
    word := ColourWord.orange
  }
  firstRoute := ⟨rfl, rfl⟩
  replyRoute := ⟨rfl, rfl⟩
  firstTopic := rfl
  replyTopic := rfl

theorem discussion_does_not_require_agreement :
    ¬ dissentingDiscussion.publiclyAgrees := by
  decide

/-! ## Each person's experience of the exchange -/

inductive ConversationalAct where
  | say  (word : ColourWord)
  | hear (speaker : Person) (word : ColourWord)
  deriving DecidableEq, BEq, Repr

structure Episode (p : Person) where
  visual : ColourExperience p
  topic : Topic
  act : ConversationalAct

def experienceOf (d : Discussion) :
    (p : Person) → List (Episode p)
  | .alice =>
      [ { visual := orangeFor .alice
          topic := d.first.topic
          act := ConversationalAct.say d.first.word },
        { visual := orangeFor .alice
          topic := d.reply.topic
          act :=
            ConversationalAct.hear
              d.reply.speaker d.reply.word } ]
  | .bob =>
      [ { visual := orangeFor .bob
          topic := d.first.topic
          act :=
            ConversationalAct.hear
              d.first.speaker d.first.word },
        { visual := orangeFor .bob
          topic := d.reply.topic
          act := ConversationalAct.say d.reply.word } ]

def jointExperience (d : Discussion) :
    List (Episode .alice) × List (Episode .bob) :=
  (experienceOf d .alice, experienceOf d .bob)

theorem each_sees_orange_throughout (p : Person) :
    (experienceOf theDiscussion p).map
        (fun episode => episode.visual) =
      [orangeFor p, orangeFor p] := by
  cases p <;> rfl

theorem actual_bob_hears_alice :
    (experienceOf theDiscussion Person.bob).map
        (fun episode => episode.act) =
      [ ConversationalAct.hear
          Person.alice ColourWord.orange,
        ConversationalAct.say ColourWord.orange ] := rfl

/-! ## Two finite response models -/

/--
A rule takes a visual episode and the word heard from Alice to Bob's
reply. The experiment always supplies the fixed episode `theSeeing`.
-/
abbrev ReplyRule := BobSeeing → ColourWord → ColourWord

structure BobModel where
  seeing : BobSeeing
  reply : ReplyRule

/-- Bob names his visual state and ignores Alice's word. -/
def settledRule : ReplyRule :=
  fun seeing _ => BobQuale.publicName seeing.quale

/-- Bob repeats the word heard from Alice and ignores his visual state. -/
def deferentialRule : ReplyRule :=
  fun _ heard => heard

def modelSettled : BobModel where
  seeing := theSeeing
  reply := settledRule

def modelDeferential : BobModel where
  seeing := theSeeing
  reply := deferentialRule

/-! ### Finiteness at the fixed visual episode -/

theorem ColourWord.exhaustive (w : ColourWord) :
    w = ColourWord.white ∨ w = ColourWord.orange := by
  cases w with
  | white  => exact Or.inl rfl
  | orange => exact Or.inr rfl

/--
Because the visual episode is fixed and there are two possible input
words, this pair is the complete response profile of a rule.
-/
def ruleTable (r : ReplyRule) : ColourWord × ColourWord :=
  (r theSeeing ColourWord.white,
   r theSeeing ColourWord.orange)

theorem settled_table :
    ruleTable settledRule =
      (ColourWord.orange, ColourWord.orange) := rfl

theorem deferential_table :
    ruleTable deferentialRule =
      (ColourWord.white, ColourWord.orange) := rfl

theorem rule_determined_by_its_table
    (r₁ r₂ : ReplyRule)
    (h : ruleTable r₁ = ruleTable r₂)
    (w : ColourWord) :
    r₁ theSeeing w = r₂ theSeeing w := by
  have hWhite :
      r₁ theSeeing ColourWord.white =
        r₂ theSeeing ColourWord.white :=
    congrArg (fun p : ColourWord × ColourWord => p.1) h
  have hOrange :
      r₁ theSeeing ColourWord.orange =
        r₂ theSeeing ColourWord.orange :=
    congrArg (fun p : ColourWord × ColourWord => p.2) h
  cases w with
  | white  => exact hWhite
  | orange => exact hOrange

/-- There are exactly four possible profiles at the fixed episode. -/
theorem rule_tables_exhaustive (t : ColourWord × ColourWord) :
    t = (ColourWord.white, ColourWord.white) ∨
      t = (ColourWord.white, ColourWord.orange) ∨
      t = (ColourWord.orange, ColourWord.white) ∨
      t = (ColourWord.orange, ColourWord.orange) := by
  cases t with
  | mk a b =>
      cases a with
      | white =>
          cases b with
          | white =>
              exact Or.inl rfl
          | orange =>
              exact Or.inr (Or.inl rfl)
      | orange =>
          cases b with
          | white =>
              exact Or.inr (Or.inr (Or.inl rfl))
          | orange =>
              exact Or.inr (Or.inr (Or.inr rfl))

theorem fixed_episode_profile_is_finite (r : ReplyRule) :
    ruleTable r = (ColourWord.white, ColourWord.white) ∨
      ruleTable r = (ColourWord.white, ColourWord.orange) ∨
      ruleTable r = (ColourWord.orange, ColourWord.white) ∨
      ruleTable r = (ColourWord.orange, ColourWord.orange) :=
  rule_tables_exhaustive (ruleTable r)

/-! ### Exchanges generated by the two models -/

def exchangeFrom
    (m : BobModel) (aliceWord : ColourWord) : Discussion where
  first := {
    speaker := Person.alice
    listener := Person.bob
    topic := Topic.carrotColour CarrotInRoom.onlyCarrot
    word := aliceWord
  }
  reply := {
    speaker := Person.bob
    listener := Person.alice
    topic := Topic.carrotColour CarrotInRoom.onlyCarrot
    word := m.reply m.seeing aliceWord
  }
  firstRoute := ⟨rfl, rfl⟩
  replyRoute := ⟨rfl, rfl⟩
  firstTopic := rfl
  replyTopic := rfl

def aliceActual : ColourWord :=
  ColourWord.orange

/--
This is a false description of the carrot, but it is an alternative
colour word Alice can utter about the same carrot.
-/
def aliceAlternative : ColourWord :=
  ColourWord.white

theorem settled_reproduces_the_actual_exchange :
    exchangeFrom modelSettled aliceActual =
      theDiscussion := rfl

theorem deferential_reproduces_the_actual_exchange :
    exchangeFrom modelDeferential aliceActual =
      theDiscussion := rfl

theorem models_have_the_same_visual_episode :
    modelSettled.seeing = modelDeferential.seeing := rfl

theorem both_models_keep_theSeeing :
    modelSettled.seeing = theSeeing ∧
      modelDeferential.seeing = theSeeing :=
  ⟨rfl, rfl⟩

theorem models_hear_the_same_actual_word :
    (exchangeFrom modelSettled aliceActual).first.word =
      (exchangeFrom modelDeferential aliceActual).first.word := rfl

theorem models_say_the_same_actual_word :
    (exchangeFrom modelSettled aliceActual).reply.word =
      (exchangeFrom modelDeferential aliceActual).reply.word := rfl

theorem models_generate_the_same_actual_exchange :
    exchangeFrom modelSettled aliceActual =
      exchangeFrom modelDeferential aliceActual := rfl

theorem models_generate_the_same_bob_experience :
    experienceOf
        (exchangeFrom modelSettled aliceActual) Person.bob =
      experienceOf
        (exchangeFrom modelDeferential aliceActual) Person.bob := rfl

def publicWordFor : PhysicalColour → ColourWord
  | .white  => ColourWord.white
  | .orange => ColourWord.orange

def Accurate (d : Discussion) : Prop :=
  d.reply.word =
    publicWordFor
      (theScene.carrotAt CarrotInRoom.onlyCarrot).uniformColour

theorem settled_is_accurate :
    Accurate (exchangeFrom modelSettled aliceActual) := rfl

theorem deferential_is_accurate :
    Accurate (exchangeFrom modelDeferential aliceActual) := rfl

/-! ### The rules agree actually but differ counterfactually -/

theorem settled_reply_ignores_alice (w : ColourWord) :
    (exchangeFrom modelSettled w).reply.word =
      ColourWord.orange := rfl

theorem deferential_reply_follows_alice (w : ColourWord) :
    (exchangeFrom modelDeferential w).reply.word = w := rfl

theorem deferential_says_orange_iff_heard_orange
    (w : ColourWord) :
    modelDeferential.reply modelDeferential.seeing w =
        ColourWord.orange ↔
      w = ColourWord.orange := by
  rfl

theorem alternative_is_about_the_same_carrot :
    (exchangeFrom modelSettled aliceAlternative).first.topic =
      Topic.carrotColour CarrotInRoom.onlyCarrot := rfl

theorem settled_reply_to_alternative :
    (exchangeFrom modelSettled aliceAlternative).reply.word =
      ColourWord.orange := rfl

theorem deferential_reply_to_alternative :
    (exchangeFrom modelDeferential aliceAlternative).reply.word =
      ColourWord.white := rfl

theorem alternative_separates_the_rules :
    (exchangeFrom modelSettled aliceAlternative).reply.word ≠
      (exchangeFrom modelDeferential aliceAlternative).reply.word := by
  decide

theorem settled_disagrees_with_the_alternative :
    ¬ (exchangeFrom modelSettled aliceAlternative).publiclyAgrees := by
  decide

theorem deferential_agrees_with_the_alternative :
    (exchangeFrom modelDeferential aliceAlternative).publiclyAgrees := rfl

theorem settled_remains_accurate_in_the_alternative :
    Accurate (exchangeFrom modelSettled aliceAlternative) := rfl

theorem deferential_is_inaccurate_in_the_alternative :
    ¬ Accurate (exchangeFrom modelDeferential aliceAlternative) := by
  decide

/-! ## What the actual dialogue can distinguish -/

def InputSensitive (m : BobModel) : Prop :=
  ∃ w₁ w₂ : ColourWord,
    m.reply m.seeing w₁ ≠ m.reply m.seeing w₂

def inputSensitiveFlag (m : BobModel) : Bool :=
  !(m.reply m.seeing ColourWord.white ==
    m.reply m.seeing ColourWord.orange)

theorem settled_is_not_input_sensitive :
    ¬ InputSensitive modelSettled := by
  intro h
  cases h with
  | intro w₁ h =>
      cases h with
      | intro w₂ hne =>
          exact hne rfl

theorem deferential_is_input_sensitive :
    InputSensitive modelDeferential :=
  ⟨ColourWord.white, ColourWord.orange, by decide⟩

theorem settled_flag :
    inputSensitiveFlag modelSettled = false := rfl

theorem deferential_flag :
    inputSensitiveFlag modelDeferential = true := rfl

def transcript (d : Discussion) : ColourWord × ColourWord :=
  (d.first.word, d.reply.word)

/-- Alice receives only the public transcript. -/
def aliceEvidence (m : BobModel) : ColourWord × ColourWord :=
  transcript (exchangeFrom m aliceActual)

/--
Bob receives the transcript and his own fixed visual episode. Direct
access to his response rule is deliberately not included here.
-/
def bobEvidence
    (m : BobModel) : (ColourWord × ColourWord) × BobSeeing :=
  (transcript (exchangeFrom m aliceActual), m.seeing)

theorem alice_evidence_identical :
    aliceEvidence modelSettled =
      aliceEvidence modelDeferential := rfl

theorem bob_evidence_identical :
    bobEvidence modelSettled =
      bobEvidence modelDeferential := rfl

theorem alice_cannot_discriminate
    {α : Type} (test : ColourWord × ColourWord → α) :
    test (aliceEvidence modelSettled) =
      test (aliceEvidence modelDeferential) := rfl

theorem bob_cannot_discriminate
    {α : Type}
    (test : (ColourWord × ColourWord) × BobSeeing → α) :
    test (bobEvidence modelSettled) =
      test (bobEvidence modelDeferential) := rfl

/--
No test using only the actual public dialogue can correctly classify
input sensitivity for every possible Bob model.
-/
theorem no_test_on_the_dialogue :
    ¬ ∃ test : ColourWord × ColourWord → Bool,
        ∀ m : BobModel,
          test (aliceEvidence m) = inputSensitiveFlag m := by
  intro h
  cases h with
  | intro test htest =>
      have hflag :
          inputSensitiveFlag modelSettled =
            inputSensitiveFlag modelDeferential := by
        calc
          inputSensitiveFlag modelSettled =
              test (aliceEvidence modelSettled) :=
            (htest modelSettled).symm
          _ = test (aliceEvidence modelDeferential) :=
            congrArg test alice_evidence_identical
          _ = inputSensitiveFlag modelDeferential :=
            htest modelDeferential
      have bad : false = true := by
        calc
          false = inputSensitiveFlag modelSettled :=
            settled_flag.symm
          _ = inputSensitiveFlag modelDeferential := hflag
          _ = true := deferential_flag
      cases bad

/--
Even adding Bob's unchanged visual episode to the dialogue does not
recover the rule.
-/
theorem no_test_on_bobs_dialogue_and_look :
    ¬ ∃ test :
        (ColourWord × ColourWord) × BobSeeing → Bool,
        ∀ m : BobModel, m.seeing = theSeeing →
          test (bobEvidence m) = inputSensitiveFlag m := by
  intro h
  cases h with
  | intro test htest =>
      have hflag :
          inputSensitiveFlag modelSettled =
            inputSensitiveFlag modelDeferential := by
        calc
          inputSensitiveFlag modelSettled =
              test (bobEvidence modelSettled) :=
            (htest modelSettled rfl).symm
          _ = test (bobEvidence modelDeferential) :=
            congrArg test bob_evidence_identical
          _ = inputSensitiveFlag modelDeferential :=
            htest modelDeferential rfl
      have bad : false = true := by
        calc
          false = inputSensitiveFlag modelSettled :=
            settled_flag.symm
          _ = inputSensitiveFlag modelDeferential := hflag
          _ = true := deferential_flag
      cases bad

/-! ## Bob's separately granted access to his own rule -/

def ownRuleTable (m : BobModel) : ColourWord × ColourWord :=
  (m.reply m.seeing ColourWord.white,
   m.reply m.seeing ColourWord.orange)

/--
This record explicitly grants Bob knowledge of both counterfactual
outputs. It is additional information, not a result of the dialogue.
-/
structure BobWithRuleAccess where
  model : BobModel
  knownTable : ColourWord × ColourWord
  tableCorrect : knownTable = ownRuleTable model

def settledBobWithRuleAccess : BobWithRuleAccess where
  model := modelSettled
  knownTable := ownRuleTable modelSettled
  tableCorrect := rfl

def deferentialBobWithRuleAccess : BobWithRuleAccess where
  model := modelDeferential
  knownTable := ownRuleTable modelDeferential
  tableCorrect := rfl

theorem settled_known_table :
    settledBobWithRuleAccess.knownTable =
      (ColourWord.orange, ColourWord.orange) := rfl

theorem deferential_known_table :
    deferentialBobWithRuleAccess.knownTable =
      (ColourWord.white, ColourWord.orange) := rfl

theorem granted_rule_access_distinguishes_for_bob :
    settledBobWithRuleAccess.knownTable ≠
        deferentialBobWithRuleAccess.knownTable ∧
      aliceEvidence settledBobWithRuleAccess.model =
        aliceEvidence deferentialBobWithRuleAccess.model :=
  ⟨by decide, rfl⟩

/-! ## Does a different reply establish a different appearance? -/

/--
The look during the experiment is the model's fixed quale. The word
heard is not used to determine it.
-/
def lookDuring
    (m : BobModel) (_heard : ColourWord) : BobQuale :=
  m.seeing.quale

theorem look_does_not_depend_on_the_heard_word
    (m : BobModel) (w₁ w₂ : ColourWord) :
    lookDuring m w₁ = lookDuring m w₂ := rfl

theorem bob_look_is_constant_through_any_exchange
    (d : Discussion) :
    (experienceOf d Person.bob).map (fun e => e.visual) =
      [orangeFor Person.bob, orangeFor Person.bob] := rfl

/--
The deferential reply can vary while the qualitative appearance remains
unchanged. Thus reply variation alone does not imply visual variation.
-/
theorem reply_can_vary_while_appearance_is_fixed :
    modelDeferential.reply theSeeing aliceAlternative ≠
        modelDeferential.reply theSeeing aliceActual ∧
      lookDuring modelDeferential aliceAlternative =
        lookDuring modelDeferential aliceActual :=
  ⟨by decide, rfl⟩

/--
The explicit bridge premise: if two episodes have the same private
appearance, then Bob must give the same reply, even when the heard words
differ.
-/
def AppearanceFixesReply (m : BobModel) : Prop :=
  ∀ (s₁ s₂ : BobSeeing) (w₁ w₂ : ColourWord),
    s₁.quale = s₂.quale →
      m.reply s₁ w₁ = m.reply s₂ w₂

/--
Only under the bridge premise can reply inequality establish qualitative
inequality.
-/
theorem appearance_bridge_delivers_the_inference
    (m : BobModel)
    (hb : AppearanceFixesReply m)
    (s₁ s₂ : BobSeeing)
    (w₁ w₂ : ColourWord)
    (hr : m.reply s₁ w₁ ≠ m.reply s₂ w₂) :
    s₁.quale ≠ s₂.quale := by
  intro hq
  exact hr (hb s₁ s₂ w₁ w₂ hq)

theorem settled_appearance_fixes_reply :
    AppearanceFixesReply modelSettled := by
  intro s₁ s₂ w₁ w₂ hq
  exact congrArg BobQuale.publicName hq

theorem deferential_appearance_does_not_fix_reply :
    ¬ AppearanceFixesReply modelDeferential := by
  intro hb
  have bad : ColourWord.white = ColourWord.orange :=
    hb theSeeing theSeeing
      ColourWord.white ColourWord.orange rfl
  cases bad

/--
Together with the actual orange answer, the bridge forces the constant
orange response profile at the current appearance.
-/
theorem bridge_plus_actual_answer_forces_settled_profile
    (m : BobModel)
    (hb : AppearanceFixesReply m)
    (ha :
      m.reply m.seeing ColourWord.orange =
        ColourWord.orange) :
    ∀ w : ColourWord,
      m.reply m.seeing w = ColourWord.orange := by
  intro w
  calc
    m.reply m.seeing w =
        m.reply m.seeing ColourWord.orange :=
      hb m.seeing m.seeing w ColourWord.orange rfl
    _ = ColourWord.orange := ha

/--
The bridge holds in one model and fails in the other, although their
actual dialogue and visual episode are identical.
-/
theorem the_bridge_is_not_recoverable_from_the_exchange :
    AppearanceFixesReply modelSettled ∧
      ¬ AppearanceFixesReply modelDeferential ∧
      aliceEvidence modelSettled =
        aliceEvidence modelDeferential ∧
      bobEvidence modelSettled =
        bobEvidence modelDeferential :=
  ⟨ settled_appearance_fixes_reply,
    deferential_appearance_does_not_fix_reply,
    rfl,
    rfl ⟩

/-! ## Which conclusions require hearing Alice? -/

/--
The scene and Bob's visual episode remain fixed while Alice's heard word
changes. Hence the heard word is not supplied by the physical scene.
-/
theorem heard_word_is_not_fixed_by_the_scene :
    (exchangeFrom modelSettled aliceActual).first.word ≠
      (exchangeFrom modelSettled aliceAlternative).first.word := by
  decide

/-- In the deferential model, the reply is precisely the heard word. -/
theorem deferential_actual_reply_uses_the_heard_word :
    (exchangeFrom modelDeferential aliceActual).reply.word =
      (exchangeFrom modelDeferential aliceActual).first.word := rfl

/--
Hearing makes no observable difference in the actual exchange, but it
makes a counterfactual difference between the rules.
-/
theorem hearing_makes_no_actual_observable_difference :
    (exchangeFrom modelSettled aliceActual).reply.word =
      (exchangeFrom modelDeferential aliceActual).reply.word := rfl

theorem hearing_makes_a_counterfactual_difference :
    (exchangeFrom modelSettled aliceAlternative).reply.word ≠
      (exchangeFrom modelDeferential aliceAlternative).reply.word := by
  decide

end CarrotRoom
```

## What Bob could say to Alice

> “The carrot looks orange to me. Read adjectivally, that means orange qualifies the carrot as it is presented to me. Read adverbially, it means that I see the carrot orangely. In this model those are differently typed descriptions of the same visual state, so they differ in what they characterize but not in truth value. A richer model could separate them, so that equivalence is a modeling choice rather than a logical truth.
>
> “The scene itself establishes only that the carrot is physically orange. Concluding that I have this orange-associated experience also uses the stipulated rule connecting physical colors to my perception. Calling that experience ‘orange’ uses the further naming rule. My public word by itself does not determine my private experience, and it does not establish that your experience and mine are alike.
>
> “Hearing you establishes that you said ‘orange,’ and our two utterances establish that we publicly agreed. It does not establish why I answered ‘orange.’ One possible version of me names my unchanged visual state and would say ‘orange’ regardless of what you said. Another simply repeats the color word he hears. Both versions see the carrot in exactly the same way, hear the same actual word, and produce the same accurate reply.
>
> “If you had instead said ‘white’ about this same carrot, the first version would still have said ‘orange,’ while the deferential version would have said ‘white.’ Thus the first answer would remain accurate, whereas the second model’s actual accuracy would turn out to have been dependent on your input.
>
> “Neither you nor I can recover that distinction from this actual dialogue, even if my fixed visual episode is added to the transcript. If I am granted direct access to the two counterfactual entries of my own response rule, then I can distinguish the cases—but that is extra self-knowledge, not something supplied by our conversation.
>
> “Finally, nothing about my reply establishes that the carrot changed how it looked to me. The deferential reply can change while the visual episode remains exactly fixed. A different reply would imply a different look only under the extra premise that equal appearances must always produce equal replies regardless of what I hear. That premise holds for the settled rule, fails for the deferential rule, and cannot itself be recovered from our actual exchange.”