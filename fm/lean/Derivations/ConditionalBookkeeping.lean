/-!
Propositional skeletons for two remarks in the discussion.

`bridgesAndAllFourAreImpossible` and the four deletion theorems use the
bridge implications as hypotheses. They do not prove those bridges from the
words "witness" or "contrast".

The loop theorems show that mutual implication by itself does not decide
consistency, truth, or separation. They are not a theory of constitution.
-/

theorem bridgesAndAllFourAreImpossible
    (P1 P2 P3 P4 C D : Prop)
    (b12 : P1 ∧ P2 → C)
    (b3 : C ∧ P3 → D)
    (b4 : D ∧ P4 → False)
    (h1 : P1) (h2 : P2) (h3 : P3) (h4 : P4) : False :=
  b4 ⟨b3 ⟨b12 ⟨h1, h2⟩, h3⟩, h4⟩

theorem dropP1Realizable :
    ∃ P1 P2 P3 P4 C D : Prop,
      (P1 ∧ P2 → C) ∧ (C ∧ P3 → D) ∧ (D ∧ P4 → False) ∧
        ¬ P1 ∧ P2 ∧ P3 ∧ P4 :=
  ⟨False, True, True, True, False, False,
    fun h => False.elim h.1,
    fun h => False.elim h.1,
    fun h => False.elim h.1,
    fun h => False.elim h, trivial, trivial, trivial⟩

theorem dropP2Realizable :
    ∃ P1 P2 P3 P4 C D : Prop,
      (P1 ∧ P2 → C) ∧ (C ∧ P3 → D) ∧ (D ∧ P4 → False) ∧
        P1 ∧ ¬ P2 ∧ P3 ∧ P4 :=
  ⟨True, False, True, True, False, False,
    fun h => False.elim h.2,
    fun h => False.elim h.1,
    fun h => False.elim h.1,
    trivial, fun h => False.elim h, trivial, trivial⟩

theorem dropP3Realizable :
    ∃ P1 P2 P3 P4 C D : Prop,
      (P1 ∧ P2 → C) ∧ (C ∧ P3 → D) ∧ (D ∧ P4 → False) ∧
        P1 ∧ P2 ∧ ¬ P3 ∧ P4 ∧ C ∧ ¬ D :=
  ⟨True, True, False, True, True, False,
    fun _ => trivial,
    fun h => False.elim h.2,
    fun h => False.elim h.1,
    trivial, trivial, fun h => False.elim h, trivial, trivial, fun h => False.elim h⟩

theorem dropP4Realizable :
    ∃ P1 P2 P3 P4 C D : Prop,
      (P1 ∧ P2 → C) ∧ (C ∧ P3 → D) ∧ (D ∧ P4 → False) ∧
        P1 ∧ P2 ∧ P3 ∧ ¬ P4 ∧ C ∧ D :=
  ⟨True, True, True, False, True, True,
    fun _ => trivial,
    fun _ => trivial,
    fun h => False.elim h.2,
    trivial, trivial, trivial, fun h => False.elim h, trivial, trivial⟩

theorem reciprocalLoopCanFail :
    ∃ A B : Prop, (A → B) ∧ (B → A) ∧ ¬ (A ∧ B) :=
  ⟨False, False, fun h => False.elim h, fun h => False.elim h, fun h => False.elim h.1⟩

theorem reciprocalLoopCanHold :
    ∃ A B : Prop, (A → B) ∧ (B → A) ∧ A ∧ B :=
  ⟨True, True, fun _ => trivial, fun _ => trivial, trivial, trivial⟩

/-- Equivalent sides satisfy reciprocity. The loop does not force them apart. -/
theorem reciprocalLoopNeedNotSeparate :
    ∃ A B : Prop, (A → B) ∧ (B → A) ∧ (A ↔ B) :=
  ⟨True, True, fun _ => trivial, fun _ => trivial, Iff.rfl⟩
