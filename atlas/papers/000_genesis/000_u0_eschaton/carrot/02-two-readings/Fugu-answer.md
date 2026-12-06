```lean
/-
  Two people, one carrot, one exchange.

  This file uses only Lean's prelude.  It contains no `sorry` and declares no
  axioms.

  Important separation of assumptions:

  * `Asserted` and `Asked` record speech acts only.
  * `OwnAdjReportAccurate` and `OwnAdvReportAccurate` are explicit bridges from
    a first-person report to a fact about the reported episode.  They package
    sincerity and first-person accuracy; neither is derived from speech.
  * `OrangeBridge` is a separate substantive semantic premise saying that,
    for each episode, the adjectival and adverbial predicates co-classify it.
    The two readings are well-formed without this premise.
  * `Admissible` deliberately grants both speakers adjectival accuracy and the
    bridge.  Thus all countermodels below make both reports accurate on both
    readings.  Underdetermination under these strong assumptions is stronger
    than underdetermination from the bare speech record.
-/

namespace CarrotRoom

/-! ## 0. The room and the speech record -/

inductive Person where
  | A
  | B

inductive Thing where
  | carrot
  | wall

structure Room where
  windows    : Nat
  carrots    : Nat
  wallsWhite : Bool
  occupants  : Nat

def theRoom : Room where
  windows := 0
  carrots := 1
  wallsWhite := true
  occupants := 2

inductive Sentence where
  | looksOrange    (p : Person)
  | looksOrangeToo (p previous : Person)
  | sameWay        (p q : Person)

/-- These are records of assertions, not facts about experience. -/
inductive Asserted : Person → Sentence → Prop where
  | A_says :
      Asserted .A (.looksOrange .A)
  | B_says :
      Asserted .B (.looksOrangeToo .B .A)

/-- The final utterance is a question, not an assertion. -/
inductive Asked : Person → Sentence → Prop where
  | B_asks :
      Asked .B (.sameWay .A .B)

theorem the_exchange :
    Asserted .A (.looksOrange .A) ∧
      (Asserted .B (.looksOrangeToo .B .A) ∧
       Asked .B (.sameWay .A .B)) :=
  ⟨Asserted.A_says, ⟨Asserted.B_says, Asked.B_asks⟩⟩

/-
  We choose the following explicit treatment of additive "too":

  * B commits to the prejacent concerning B.
  * B also commits to the earlier claim concerning A.

  Treating the earlier claim as presupposed instead would not change the main
  results, because A has already asserted that claim independently.
-/
inductive Commits : Person → Sentence → Prop where
  | plain {speaker : Person} {s : Sentence} :
      Asserted speaker s →
      Commits speaker s
  | tooSelf {speaker subject previous : Person} :
      Asserted speaker (.looksOrangeToo subject previous) →
      Commits speaker (.looksOrange subject)
  | tooOther {speaker subject previous : Person} :
      Asserted speaker (.looksOrangeToo subject previous) →
      Commits speaker (.looksOrange previous)

theorem A_own_commitment :
    Commits .A (.looksOrange .A) :=
  Commits.plain Asserted.A_says

theorem B_own_commitment :
    Commits .B (.looksOrange .B) :=
  Commits.tooSelf Asserted.B_says

theorem B_commitment_about_A :
    Commits .B (.looksOrange .A) :=
  Commits.tooOther Asserted.B_says


/-! ## 1. One reported episode, with two coordinates -/

/-
  `seeing p t` selects the episode reported as p's seeing of t.  Thus A, the
  carrot, and the episode remain fixed when the two readings are compared.

  The common-scale assumption is introduced here:

    Episode : Type
    Manner  : Type
    Quality : Type

  None is indexed by `Person`.  In particular, both speakers' episodes map
  into one `Manner` type and one `Quality` type.  This is exactly what later
  makes cross-speaker equality type-correct.  The single `orangeM` and
  `orangeQ` predicates are also public classifiers on those shared types.
-/
structure Interp where
  room    : Room
  Episode : Type
  seeing  : Person → Thing → Episode

  Manner  : Type
  Quality : Type

  /-- The manner in which an episode is a seeing. -/
  mnr     : Episode → Manner

  /-- The quality the object is presented as having in an episode. -/
  qual    : Episode → Quality

  /-- The public adverbial classifier. -/
  orangeM : Manner → Prop

  /-- The public adjectival classifier. -/
  orangeQ : Quality → Prop

/--
Adjectival semantics: “orange” qualifies the quality under which the carrot
appears.
-/
def Interp.adj (I : Interp) : Sentence → Prop
  | .looksOrange p =>
      I.orangeQ (I.qual (I.seeing p .carrot))
  | .looksOrangeToo p previous =>
      I.orangeQ (I.qual (I.seeing p .carrot)) ∧
      I.orangeQ (I.qual (I.seeing previous .carrot))
  | .sameWay p q =>
      I.qual (I.seeing p .carrot) =
      I.qual (I.seeing q .carrot)

/--
Adverbial semantics: “orange” qualifies the manner of the seeing.
-/
def Interp.adv (I : Interp) : Sentence → Prop
  | .looksOrange p =>
      I.orangeM (I.mnr (I.seeing p .carrot))
  | .looksOrangeToo p previous =>
      I.orangeM (I.mnr (I.seeing p .carrot)) ∧
      I.orangeM (I.mnr (I.seeing previous .carrot))
  | .sameWay p q =>
      I.mnr (I.seeing p .carrot) =
      I.mnr (I.seeing q .carrot)

/--
A's sentence with A, the carrot, and the episode held fixed.  Only the
coordinate to which “orange” is applied changes.
-/
theorem A_sentence_has_two_readings (I : Interp) :
    (I.adj (.looksOrange .A) ↔
      I.orangeQ (I.qual (I.seeing .A .carrot))) ∧
    (I.adv (.looksOrange .A) ↔
      I.orangeM (I.mnr (I.seeing .A .carrot))) :=
  ⟨Iff.rfl, Iff.rfl⟩

/--
A substantive bridge between the two predicates.  It is not built into
`Interp`, and it is not a consequence of the exchange.
-/
def OrangeBridge (I : Interp) : Prop :=
  ∀ e : I.Episode,
    I.orangeQ (I.qual e) ↔ I.orangeM (I.mnr e)

theorem simple_readings_agree
    (I : Interp) (h : OrangeBridge I) (p : Person) :
    I.adj (.looksOrange p) ↔ I.adv (.looksOrange p) :=
  h (I.seeing p .carrot)

theorem too_readings_agree
    (I : Interp) (h : OrangeBridge I) (p q : Person) :
    I.adj (.looksOrangeToo p q) ↔
    I.adv (.looksOrangeToo p q) := by
  constructor
  · intro hp
    exact
      ⟨(h (I.seeing p .carrot)).mp hp.1,
       (h (I.seeing q .carrot)).mp hp.2⟩
  · intro hp
    exact
      ⟨(h (I.seeing p .carrot)).mpr hp.1,
       (h (I.seeing q .carrot)).mpr hp.2⟩


/-! ## 2. Explicit report-to-experience premises -/

/--
If p makes the relevant first-person commitment, the adjectival reading of
that report is accurate.  This combines sincerity and first-person accuracy.
-/
def OwnAdjReportAccurate (I : Interp) (p : Person) : Prop :=
  Commits p (.looksOrange p) →
    I.adj (.looksOrange p)

/-- The corresponding premise for the adverbial reading. -/
def OwnAdvReportAccurate (I : Interp) (p : Person) : Prop :=
  Commits p (.looksOrange p) →
    I.adv (.looksOrange p)

theorem adv_accuracy_from_adj_accuracy
    (I : Interp) (p : Person)
    (hBridge : OrangeBridge I)
    (hAcc : OwnAdjReportAccurate I p) :
    OwnAdvReportAccurate I p := by
  intro hc
  exact
    (hBridge (I.seeing p .carrot)).mp (hAcc hc)

theorem adj_accuracy_from_adv_accuracy
    (I : Interp) (p : Person)
    (hBridge : OrangeBridge I)
    (hAcc : OwnAdvReportAccurate I p) :
    OwnAdjReportAccurate I p := by
  intro hc
  exact
    (hBridge (I.seeing p .carrot)).mpr (hAcc hc)

/--
From A's sentence on the adjectival reading, plus A's accuracy premise.
-/
theorem A_quality_from_adjectival_report
    (I : Interp)
    (hA : OwnAdjReportAccurate I .A) :
    I.orangeQ (I.qual (I.seeing .A .carrot)) :=
  hA A_own_commitment

/--
From A's sentence on the adverbial reading, plus A's corresponding accuracy
premise.
-/
theorem A_manner_from_adverbial_report
    (I : Interp)
    (hA : OwnAdvReportAccurate I .A) :
    I.orangeM (I.mnr (I.seeing .A .carrot)) :=
  hA A_own_commitment

/--
If A's adjectival report is accurate and the semantic bridge is granted, then
both predicates apply to the same reported episode.
-/
theorem A_two_coordinates
    (I : Interp)
    (hBridge : OrangeBridge I)
    (hA : OwnAdjReportAccurate I .A) :
    I.orangeQ (I.qual (I.seeing .A .carrot)) ∧
    I.orangeM (I.mnr (I.seeing .A .carrot)) := by
  have hq :
      I.orangeQ (I.qual (I.seeing .A .carrot)) :=
    A_quality_from_adjectival_report I hA
  exact
    ⟨hq, (hBridge (I.seeing .A .carrot)).mp hq⟩


/-! ## 3. B's “too” -/

/--
What A may infer about B by accepting B's first-person report as accurate.
The accuracy premise is A's trust in B; hearing the sound alone does not
supply it.
-/
theorem B_quality_from_too
    (I : Interp)
    (hB : OwnAdjReportAccurate I .B) :
    I.orangeQ (I.qual (I.seeing .B .carrot)) :=
  hB B_own_commitment

theorem B_two_coordinates
    (I : Interp)
    (hBridge : OrangeBridge I)
    (hB : OwnAdjReportAccurate I .B) :
    I.orangeQ (I.qual (I.seeing .B .carrot)) ∧
    I.orangeM (I.mnr (I.seeing .B .carrot)) := by
  have hq :
      I.orangeQ (I.qual (I.seeing .B .carrot)) :=
    B_quality_from_too I hB
  exact
    ⟨hq, (hBridge (I.seeing .B .carrot)).mp hq⟩

/--
The earlier component of “too” is supplied by A's own accurate report, not by
treating B as an authority on A's experience.
-/
theorem too_true_on_both_readings
    (I : Interp)
    (hBridge : OrangeBridge I)
    (hA : OwnAdjReportAccurate I .A)
    (hB : OwnAdjReportAccurate I .B) :
    I.adj (.looksOrangeToo .B .A) ∧
    I.adv (.looksOrangeToo .B .A) := by
  have ha := A_two_coordinates I hBridge hA
  have hb := B_two_coordinates I hBridge hB
  exact
    ⟨⟨hb.1, ha.1⟩,
     ⟨hb.2, ha.2⟩⟩

/--
The class of interpretations used for the underdetermination results.

These assumptions are deliberately generous: the room is fixed, both
speakers are accurate about their own reports, and the two uses of “orange”
co-classify every represented episode.
-/
structure Admissible (I : Interp) : Prop where
  room_eq   : I.room = theRoom
  bridge    : OrangeBridge I
  accurateA : OwnAdjReportAccurate I .A
  accurateB : OwnAdjReportAccurate I .B

theorem admissible_accuracy_on_both_readings
    (I : Interp) (h : Admissible I) :
    (OwnAdjReportAccurate I .A ∧
      OwnAdvReportAccurate I .A) ∧
    (OwnAdjReportAccurate I .B ∧
      OwnAdvReportAccurate I .B) :=
  ⟨⟨h.accurateA,
     adv_accuracy_from_adj_accuracy I .A h.bridge h.accurateA⟩,
   ⟨h.accurateB,
     adv_accuracy_from_adj_accuracy I .B h.bridge h.accurateB⟩⟩

/-- Every assertion in the exchange is true on both readings. -/
theorem all_assertions_true
    (I : Interp) (h : Admissible I) :
    (I.adj (.looksOrange .A) ∧
      I.adv (.looksOrange .A)) ∧
    (I.adj (.looksOrangeToo .B .A) ∧
      I.adv (.looksOrangeToo .B .A)) :=
  ⟨A_two_coordinates I h.bridge h.accurateA,
   too_true_on_both_readings
     I h.bridge h.accurateA h.accurateB⟩

/--
Agreement in application of the public manner predicate; this is weaker than
equality of manners.
-/
def MannerWordAgreement
    (I : Interp) (e e' : I.Episode) : Prop :=
  I.orangeM (I.mnr e) ↔ I.orangeM (I.mnr e')

/-- The analogous public classification agreement for apparent qualities. -/
def QualityWordAgreement
    (I : Interp) (e e' : I.Episode) : Prop :=
  I.orangeQ (I.qual e) ↔ I.orangeQ (I.qual e')

/--
The total positive yield of the exchange: both episodes lie on the same side
of the public predicate, on both readings.
-/
theorem exchange_yields_word_agreement
    (I : Interp) (h : Admissible I) :
    MannerWordAgreement I
      (I.seeing .A .carrot) (I.seeing .B .carrot) ∧
    QualityWordAgreement I
      (I.seeing .A .carrot) (I.seeing .B .carrot) := by
  have ha := A_two_coordinates I h.bridge h.accurateA
  have hb := B_two_coordinates I h.bridge h.accurateB
  exact
    ⟨⟨fun _ => hb.2, fun _ => ha.2⟩,
     ⟨fun _ => hb.1, fun _ => ha.1⟩⟩


/-! ## 4. The comparative propositions and a one-fact criterion -/

/-- The adverbial reading of B's final question. -/
def SameManner (I : Interp) : Prop :=
  I.mnr (I.seeing .A .carrot) =
  I.mnr (I.seeing .B .carrot)

/-- The adjectival reading of B's final question. -/
def SameQuality (I : Interp) : Prop :=
  I.qual (I.seeing .A .carrot) =
  I.qual (I.seeing .B .carrot)

theorem final_question_readings (I : Interp) :
    (I.adj (.sameWay .A .B) ↔ SameQuality I) ∧
    (I.adv (.sameWay .A .B) ↔ SameManner I) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-
  Lean does not by itself formalize metaphysical identity of facts.  The
  following is an explicit structural test: the manner coordinate and the
  quality coordinate mutually determine one another on every represented
  episode.  If this holds, the two descriptions carry the same episode-level
  information.  If it fails, one coordinate can vary while the other does not.
-/
structure CoordLink (I : Interp) where
  toQuality : I.Manner → I.Quality
  toManner  : I.Quality → I.Manner

  quality_of_manner :
    ∀ e : I.Episode,
      toQuality (I.mnr e) = I.qual e

  manner_of_quality :
    ∀ e : I.Episode,
      toManner (I.qual e) = I.mnr e

def CoordinatesInterdefine (I : Interp) : Prop :=
  Nonempty (CoordLink I)

theorem linked_coordinates_individuate_alike
    (I : Interp) (c : CoordLink I)
    (e e' : I.Episode) :
    I.mnr e = I.mnr e' ↔ I.qual e = I.qual e' := by
  constructor
  · intro hm
    calc
      I.qual e = c.toQuality (I.mnr e) :=
        (c.quality_of_manner e).symm
      _ = c.toQuality (I.mnr e') :=
        congrArg c.toQuality hm
      _ = I.qual e' :=
        c.quality_of_manner e'
  · intro hq
    calc
      I.mnr e = c.toManner (I.qual e) :=
        (c.manner_of_quality e).symm
      _ = c.toManner (I.qual e') :=
        congrArg c.toManner hq
      _ = I.mnr e' :=
        c.manner_of_quality e'


/-! ## 5. Four finite accurate interpretations -/

/--
The four episodes are each person's carrot episode and each person's white-wall
episode.
-/
inductive Ep where
  | aCarrot
  | bCarrot
  | aWall
  | bWall

/--
`o1` and `o2` are distinct phenomenal characters both publicly classified as
orange.  `white` is the wall character.
-/
inductive Chr where
  | o1
  | o2
  | white

inductive Col where
  | orange
  | white

def seeEp : Person → Thing → Ep
  | .A, .carrot => .aCarrot
  | .B, .carrot => .bCarrot
  | .A, .wall   => .aWall
  | .B, .wall   => .bWall

def orangeChr : Chr → Prop
  | .o1    => True
  | .o2    => True
  | .white => False

def orangeCol : Col → Prop
  | .orange => True
  | .white  => False

def colOf : Chr → Col
  | .o1    => .orange
  | .o2    => .orange
  | .white => .white

/-- Both speakers receive the same character at corresponding objects. -/
def alike : Ep → Chr
  | .aCarrot => .o1
  | .bCarrot => .o1
  | .aWall   => .white
  | .bWall   => .white

/-- Their carrot characters differ but are both publicly orange. -/
def unlike : Ep → Chr
  | .aCarrot => .o1
  | .bCarrot => .o2
  | .aWall   => .white
  | .bWall   => .white

/-- Same manner, same quality; the two coordinates are identical. -/
def Isame : Interp where
  room := theRoom
  Episode := Ep
  seeing := seeEp
  Manner := Chr
  Quality := Chr
  mnr := alike
  qual := alike
  orangeM := orangeChr
  orangeQ := orangeChr

/-- Different manners and qualities; the two coordinates remain identical. -/
def Idiff : Interp where
  room := theRoom
  Episode := Ep
  seeing := seeEp
  Manner := Chr
  Quality := Chr
  mnr := unlike
  qual := unlike
  orangeM := orangeChr
  orangeQ := orangeChr

/--
Different manners but the same coarse apparent quality.  The quality coordinate
forgets the difference between `o1` and `o2`.
-/
def Icoarse : Interp where
  room := theRoom
  Episode := Ep
  seeing := seeEp
  Manner := Chr
  Quality := Col
  mnr := unlike
  qual := fun e => colOf (unlike e)
  orangeM := orangeChr
  orangeQ := orangeCol

/--
The same manner but different apparent qualities.  This makes the two
coordinates come apart in the opposite direction.
-/
def Icross : Interp where
  room := theRoom
  Episode := Ep
  seeing := seeEp
  Manner := Chr
  Quality := Chr
  mnr := alike
  qual := unlike
  orangeM := orangeChr
  orangeQ := orangeChr

theorem bridge_Isame : OrangeBridge Isame := by
  intro e
  exact Iff.rfl

theorem bridge_Idiff : OrangeBridge Idiff := by
  intro e
  exact Iff.rfl

theorem bridge_Icoarse : OrangeBridge Icoarse := by
  intro e
  cases e <;> exact Iff.rfl

theorem bridge_Icross : OrangeBridge Icross := by
  intro e
  cases e <;> exact Iff.rfl

theorem ownAdjAccurate_of_truth
    (I : Interp) (p : Person)
    (h : I.adj (.looksOrange p)) :
    OwnAdjReportAccurate I p :=
  fun _ => h

theorem adm_Isame : Admissible Isame :=
  ⟨rfl,
   bridge_Isame,
   ownAdjAccurate_of_truth Isame .A True.intro,
   ownAdjAccurate_of_truth Isame .B True.intro⟩

theorem adm_Idiff : Admissible Idiff :=
  ⟨rfl,
   bridge_Idiff,
   ownAdjAccurate_of_truth Idiff .A True.intro,
   ownAdjAccurate_of_truth Idiff .B True.intro⟩

theorem adm_Icoarse : Admissible Icoarse :=
  ⟨rfl,
   bridge_Icoarse,
   ownAdjAccurate_of_truth Icoarse .A True.intro,
   ownAdjAccurate_of_truth Icoarse .B True.intro⟩

theorem adm_Icross : Admissible Icross :=
  ⟨rfl,
   bridge_Icross,
   ownAdjAccurate_of_truth Icross .A True.intro,
   ownAdjAccurate_of_truth Icross .B True.intro⟩

theorem chr_o1_ne_o2 : Chr.o1 ≠ Chr.o2 := by
  intro h
  cases h

theorem Isame_sameManner : SameManner Isame :=
  rfl

theorem Isame_sameQuality : SameQuality Isame :=
  rfl

theorem Idiff_not_sameManner : ¬ SameManner Idiff := by
  intro h
  exact chr_o1_ne_o2 h

theorem Idiff_not_sameQuality : ¬ SameQuality Idiff := by
  intro h
  exact chr_o1_ne_o2 h

theorem Icoarse_not_sameManner : ¬ SameManner Icoarse := by
  intro h
  exact chr_o1_ne_o2 h

theorem Icoarse_sameQuality : SameQuality Icoarse :=
  rfl

theorem Icross_sameManner : SameManner Icross :=
  rfl

theorem Icross_not_sameQuality : ¬ SameQuality Icross := by
  intro h
  exact chr_o1_ne_o2 h

theorem Isame_coordinates_interdefine :
    CoordinatesInterdefine Isame := by
  constructor
  exact
    ⟨fun x => x,
     fun x => x,
     fun _ => rfl,
     fun _ => rfl⟩

theorem Idiff_coordinates_interdefine :
    CoordinatesInterdefine Idiff := by
  constructor
  exact
    ⟨fun x => x,
     fun x => x,
     fun _ => rfl,
     fun _ => rfl⟩

theorem Icoarse_coordinates_do_not_interdefine :
    ¬ CoordinatesInterdefine Icoarse := by
  intro h
  cases h with
  | intro c =>
      have ha :
          c.toManner Col.orange = Chr.o1 :=
        c.manner_of_quality Ep.aCarrot
      have hb :
          c.toManner Col.orange = Chr.o2 :=
        c.manner_of_quality Ep.bCarrot
      exact chr_o1_ne_o2 (ha.symm.trans hb)

theorem Icross_coordinates_do_not_interdefine :
    ¬ CoordinatesInterdefine Icross := by
  intro h
  cases h with
  | intro c =>
      have ha :
          c.toQuality Chr.o1 = Chr.o1 :=
        c.quality_of_manner Ep.aCarrot
      have hb :
          c.toQuality Chr.o1 = Chr.o2 :=
        c.quality_of_manner Ep.bCarrot
      exact chr_o1_ne_o2 (ha.symm.trans hb)

/--
Finite witnesses for the precise proposition `SameManner`.
Both interpretations preserve the room and make both reports accurate.
-/
theorem sameManner_finite_witnesses :
    (Admissible Isame ∧ SameManner Isame) ∧
    (Admissible Idiff ∧ ¬ SameManner Idiff) :=
  ⟨⟨adm_Isame, Isame_sameManner⟩,
   ⟨adm_Idiff, Idiff_not_sameManner⟩⟩

theorem sameManner_not_entailed :
    ¬ (∀ I : Interp, Admissible I → SameManner I) := by
  intro h
  exact Idiff_not_sameManner (h Idiff adm_Idiff)

theorem sameManner_not_refuted :
    ¬ (∀ I : Interp, Admissible I → ¬ SameManner I) := by
  intro h
  exact h Isame adm_Isame Isame_sameManner

/-- Finite witnesses for the precise proposition `SameQuality`. -/
theorem sameQuality_finite_witnesses :
    (Admissible Isame ∧ SameQuality Isame) ∧
    (Admissible Idiff ∧ ¬ SameQuality Idiff) :=
  ⟨⟨adm_Isame, Isame_sameQuality⟩,
   ⟨adm_Idiff, Idiff_not_sameQuality⟩⟩

theorem sameQuality_not_entailed :
    ¬ (∀ I : Interp, Admissible I → SameQuality I) := by
  intro h
  exact Idiff_not_sameQuality (h Idiff adm_Idiff)

theorem sameQuality_not_refuted :
    ¬ (∀ I : Interp, Admissible I → ¬ SameQuality I) := by
  intro h
  exact h Isame adm_Isame Isame_sameQuality

/--
The adjectival and adverbial comparisons can also come apart in either
direction while all assertions remain accurate.
-/
theorem adjective_and_adverb_comparisons_are_independent :
    (Admissible Icoarse ∧
      (SameQuality Icoarse ∧ ¬ SameManner Icoarse)) ∧
    (Admissible Icross ∧
      (¬ SameQuality Icross ∧ SameManner Icross)) :=
  ⟨⟨adm_Icoarse,
     ⟨Icoarse_sameQuality, Icoarse_not_sameManner⟩⟩,
   ⟨adm_Icross,
     ⟨Icross_not_sameQuality, Icross_sameManner⟩⟩⟩

/--
Finite witnesses for the precise structural one-description criterion
`CoordinatesInterdefine`.
-/
theorem coordinate_structure_finite_witnesses :
    (Admissible Isame ∧ CoordinatesInterdefine Isame) ∧
    (Admissible Icoarse ∧
      ¬ CoordinatesInterdefine Icoarse) :=
  ⟨⟨adm_Isame, Isame_coordinates_interdefine⟩,
   ⟨adm_Icoarse, Icoarse_coordinates_do_not_interdefine⟩⟩

theorem coordinates_not_entailed :
    ¬ (∀ I : Interp,
      Admissible I → CoordinatesInterdefine I) := by
  intro h
  exact
    Icoarse_coordinates_do_not_interdefine
      (h Icoarse adm_Icoarse)

theorem coordinates_not_refuted :
    ¬ (∀ I : Interp,
      Admissible I → ¬ CoordinatesInterdefine I) := by
  intro h
  exact
    h Isame adm_Isame Isame_coordinates_interdefine

/--
In `Icoarse`, B's final question is true adjectivally and false adverbially.
-/
theorem Icoarse_question_readings_diverge :
    Icoarse.adj (.sameWay .A .B) ∧
    ¬ Icoarse.adv (.sameWay .A .B) := by
  constructor
  · rfl
  · exact Icoarse_not_sameManner

/--
In `Icross`, the two readings diverge in the opposite direction.
-/
theorem Icross_question_readings_diverge :
    ¬ Icross.adj (.sameWay .A .B) ∧
    Icross.adv (.sameWay .A .B) := by
  constructor
  · exact Icross_not_sameQuality
  · rfl


/-! ## 6. Trust in B is an additional premise -/

def fibCharacter : Ep → Chr
  | .aCarrot => .o1
  | .bCarrot => .white
  | .aWall   => .white
  | .bWall   => .white

/--
Here A reports accurately, but B does not.  The speech act is still recorded.
This model is not an underdetermination witness; it only demonstrates that
hearing B does not itself supply B's accuracy.
-/
def Ifib : Interp where
  room := theRoom
  Episode := Ep
  seeing := seeEp
  Manner := Chr
  Quality := Chr
  mnr := fibCharacter
  qual := fibCharacter
  orangeM := orangeChr
  orangeQ := orangeChr

theorem bridge_Ifib : OrangeBridge Ifib := by
  intro e
  exact Iff.rfl

theorem B_speech_does_not_supply_accuracy :
    Asserted .B (.looksOrangeToo .B .A) ∧
    (Ifib.room = theRoom ∧
     (OrangeBridge Ifib ∧
      (OwnAdjReportAccurate Ifib .A ∧
       ¬ Ifib.adj (.looksOrange .B)))) :=
  ⟨Asserted.B_says,
   ⟨rfl,
    ⟨bridge_Ifib,
     ⟨ownAdjAccurate_of_truth Ifib .A True.intro,
      fun h => h⟩⟩⟩⟩


/-! ## 7. What further comparison would settle B's question? -/

/--
A relation is a sound manner comparator when observing it between two episodes
licenses equality of their manner coordinates.
-/
def MannerSound
    (I : Interp)
    (J : I.Episode → I.Episode → Prop) : Prop :=
  ∀ e e' : I.Episode,
    J e e' → I.mnr e = I.mnr e'

def QualitySound
    (I : Interp)
    (J : I.Episode → I.Episode → Prop) : Prop :=
  ∀ e e' : I.Episode,
    J e e' → I.qual e = I.qual e'

theorem manner_settled_by_sound_comparison
    (I : Interp)
    (J : I.Episode → I.Episode → Prop)
    (sound : MannerSound I J)
    (observed :
      J (I.seeing .A .carrot) (I.seeing .B .carrot)) :
    SameManner I :=
  sound _ _ observed

theorem quality_settled_by_sound_comparison
    (I : Interp)
    (J : I.Episode → I.Episode → Prop)
    (sound : QualitySound I J)
    (observed :
      J (I.seeing .A .carrot) (I.seeing .B .carrot)) :
    SameQuality I :=
  sound _ _ observed

/--
The exchange supplies public-word agreement, but that relation is not a sound
manner comparator.
-/
theorem public_word_is_not_a_sound_manner_comparator :
    ¬ (∀ I : Interp,
      Admissible I →
      MannerSound I (MannerWordAgreement I)) := by
  intro h
  have hw :
      MannerWordAgreement Idiff
        (Idiff.seeing .A .carrot)
        (Idiff.seeing .B .carrot) :=
    (exchange_yields_word_agreement Idiff adm_Idiff).1
  have heq :
      Idiff.mnr (Idiff.seeing .A .carrot) =
      Idiff.mnr (Idiff.seeing .B .carrot) :=
    (h Idiff adm_Idiff) _ _ hw
  exact Idiff_not_sameManner heq

/-- Nor is it a sound apparent-quality comparator. -/
theorem public_word_is_not_a_sound_quality_comparator :
    ¬ (∀ I : Interp,
      Admissible I →
      QualitySound I (QualityWordAgreement I)) := by
  intro h
  have hw :
      QualityWordAgreement Idiff
        (Idiff.seeing .A .carrot)
        (Idiff.seeing .B .carrot) :=
    (exchange_yields_word_agreement Idiff adm_Idiff).2
  have heq :
      Idiff.qual (Idiff.seeing .A .carrot) =
      Idiff.qual (Idiff.seeing .B .carrot) :=
    (h Idiff adm_Idiff) _ _ hw
  exact Idiff_not_sameQuality heq


/-! ## 8. Withdrawing the common cross-speaker scale -/

/-
  In `Interp`, `Manner` and `Quality` are unindexed shared types.  Without that
  choice, an expression comparing A's character with B's by ordinary equality
  is ill-typed.

  The following model gives A and B genuinely different character types.
  A cross-person question can then be stated only after adding a calibration,
  a heterogeneous sameness relation, or a common comparison space.
-/
structure SplitInterp where
  room    : Room
  Chars   : Person → Type
  chr     : (p : Person) → Thing → Chars p
  orange  : (p : Person) → Chars p → Prop
  similar : (p : Person) → Chars p → Chars p → Prop

inductive AChar where
  | o1
  | o2
  | white

inductive BChar where
  | o1
  | o2
  | white

def PrivateChars : Person → Type
  | .A => AChar
  | .B => BChar

def aChr : Thing → AChar
  | .carrot => .o1
  | .wall   => .white

def bChr : Thing → BChar
  | .carrot => .o1
  | .wall   => .white

def privateChr :
    (p : Person) → Thing → PrivateChars p
  | .A, t => aChr t
  | .B, t => bChr t

def aOrange : AChar → Prop
  | .o1    => True
  | .o2    => True
  | .white => False

def bOrange : BChar → Prop
  | .o1    => True
  | .o2    => True
  | .white => False

def privateOrange :
    (p : Person) → PrivateChars p → Prop
  | .A, x => aOrange x
  | .B, x => bOrange x

def aBand : AChar → Bool
  | .o1    => true
  | .o2    => true
  | .white => false

def bBand : BChar → Bool
  | .o1    => true
  | .o2    => true
  | .white => false

def privateSimilar :
    (p : Person) →
    PrivateChars p → PrivateChars p → Prop
  | .A, x, y => aBand x = aBand y
  | .B, x, y => bBand x = bBand y

def Sprivate : SplitInterp where
  room := theRoom
  Chars := PrivateChars
  chr := privateChr
  orange := privateOrange
  similar := privateSimilar

/--
A calibration identifies A's character space with B's while preserving the
public predicate and all stipulated within-person resemblance facts.
-/
structure Calibration (S : SplitInterp) where
  f : S.Chars .A → S.Chars .B
  g : S.Chars .B → S.Chars .A

  left_inv :
    ∀ x, g (f x) = x

  right_inv :
    ∀ y, f (g y) = y

  orange_preserved :
    ∀ x, S.orange .A x ↔ S.orange .B (f x)

  similar_preserved :
    ∀ x y,
      S.similar .A x y ↔
      S.similar .B (f x) (f y)

/-- B's question, now explicitly relative to a calibration. -/
def Calibration.yes
    {S : SplitInterp} (c : Calibration S) : Prop :=
  c.f (S.chr .A .carrot) = S.chr .B .carrot

def straightAB : AChar → BChar
  | .o1    => .o1
  | .o2    => .o2
  | .white => .white

def straightBA : BChar → AChar
  | .o1    => .o1
  | .o2    => .o2
  | .white => .white

def swapAB : AChar → BChar
  | .o1    => .o2
  | .o2    => .o1
  | .white => .white

def swapBA : BChar → AChar
  | .o1    => .o2
  | .o2    => .o1
  | .white => .white

def straightCalibration : Calibration Sprivate where
  f := straightAB
  g := straightBA

  left_inv := by
    intro x
    cases x <;> rfl

  right_inv := by
    intro y
    cases y <;> rfl

  orange_preserved := by
    intro x
    cases x <;> exact Iff.rfl

  similar_preserved := by
    intro x y
    cases x <;> cases y <;> exact Iff.rfl

def swappedCalibration : Calibration Sprivate where
  f := swapAB
  g := swapBA

  left_inv := by
    intro x
    cases x <;> rfl

  right_inv := by
    intro y
    cases y <;> rfl

  orange_preserved := by
    intro x
    cases x <;> exact Iff.rfl

  similar_preserved := by
    intro x y
    cases x <;> cases y <;> exact Iff.rfl

theorem split_world_preserves_room_and_reports :
    Sprivate.room = theRoom ∧
    (Sprivate.orange .A
      (Sprivate.chr .A .carrot) ∧
     Sprivate.orange .B
      (Sprivate.chr .B .carrot)) :=
  ⟨rfl, ⟨True.intro, True.intro⟩⟩

theorem b_o2_ne_o1 : BChar.o2 ≠ BChar.o1 := by
  intro h
  cases h

/--
The world, public classifications, and all stipulated resemblance facts stay
fixed.  Two admissible calibrations nevertheless answer B oppositely.
-/
theorem calibration_changes_the_answer :
    straightCalibration.yes ∧
    ¬ swappedCalibration.yes := by
  constructor
  · rfl
  · intro h
    exact b_o2_ne_o1 h


/-! ## 9. Axiom audit -/

#print axioms all_assertions_true
#print axioms sameManner_not_entailed
#print axioms sameManner_not_refuted
#print axioms sameQuality_not_entailed
#print axioms sameQuality_not_refuted
#print axioms coordinates_not_entailed
#print axioms coordinates_not_refuted
#print axioms Icoarse_question_readings_diverge
#print axioms public_word_is_not_a_sound_manner_comparator
#print axioms calibration_changes_the_answer

end CarrotRoom
```

**Short answer to B.**

From the utterances alone, we know only what each person said. If I treat my own report as accurate, its adjectival reading says that the carrot’s apparent quality is orange; its adverbial reading says that my seeing has an orange manner. A semantic bridge between those predicates lets me infer both descriptions of the same reported episode.

If I also trust your first-person report, your “too” establishes that both episodes fall under the same public word, “orange,” on both readings. It does **not** establish that our apparent qualities are identical, that our manners of seeing are identical, or that those two coordinates describe one rather than two independently varying phenomenal facts. Accurate finite models give opposite answers to each of those questions.

A sound cross-person comparison or an independently justified calibration would settle the relevant equality. Our agreement on the word “orange” is not such a comparison. Moreover, comparing our experiences by ordinary equality already assumes a shared scale; the exchange and the white room do not supply that scale. So I have no justified yes-or-no answer to whether it looks to me exactly the way it looks to you.