/-!
# Aleph.«1.2.0.0.29.IncidenceIdentity»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/IncidenceIdentity.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.29.IncidenceIdentity` is a filing address.
-/

/-!
# Local noncollapse and global occupant identity

The model supplies an
incidence index, two poles per incidence, and Lean equality. A completion
assigns occupants while keeping the two poles of every incidence distinct.

The first part classifies identity across two incidences. The second part
characterizes the consistency of declared identifications on any index type.
The model contains a filling function and no observer interface.
-/

set_option autoImplicit false

namespace OmegaCodex.IncidenceIdentity

universe u v

abbrev Pole (I : Type u) := I × Bool

def LocallyDistinct {I : Type u} {A : Type v} (fill : Pole I → A) : Prop :=
  ∀ i, fill (i, false) ≠ fill (i, true)

theorem local_identity_iff {I : Type u} {A : Type v} {fill : Pole I → A}
    (localDistinct : LocallyDistinct fill) (i : I) (a b : Bool) :
    fill (i, a) = fill (i, b) ↔ a = b := by
  constructor
  · intro h
    cases a <;> cases b
    · rfl
    · exact (localDistinct i h).elim
    · exact (localDistinct i h.symm).elim
    · rfl
  · rintro rfl
    rfl

/-! ## Two incidences -/

structure PartialMatching (r : Bool → Bool → Prop) : Prop where
  uniqueRight : ∀ {a b c}, r a b → r a c → b = c
  uniqueLeft : ∀ {a b c}, r a c → r b c → a = b

theorem filling_gives_partial_matching {A : Type v} (fill : Pole Bool → A)
    (localDistinct : LocallyDistinct fill) :
    PartialMatching (fun a b => fill (false, a) = fill (true, b)) := by
  constructor
  · intro a b c hab hac
    exact (local_identity_iff localDistinct true b c).mp (hab.symm.trans hac)
  · intro a b c hac hbc
    exact (local_identity_iff localDistinct false a b).mp (hac.trans hbc.symm)

/-- Compare poles by equality within an incidence and by the declared matching
between incidences. Symmetry reverses the direction of the matching. -/
def matchingEquivalence (r : Bool → Bool → Prop) : Pole Bool → Pole Bool → Prop
  | (false, a), (false, b) => a = b
  | (false, a), (true, b) => r a b
  | (true, a), (false, b) => r b a
  | (true, a), (true, b) => a = b

def matchingSetoid (r : Bool → Bool → Prop) (matching : PartialMatching r) :
    Setoid (Pole Bool) where
  r := matchingEquivalence r
  iseqv := by
    constructor
    · rintro ⟨incidence, pole⟩
      cases incidence <;> rfl
    · rintro ⟨i, a⟩ ⟨j, b⟩ h
      cases i <;> cases j
      · exact Eq.symm h
      · exact h
      · exact h
      · exact Eq.symm h
    · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ hab hbc
      cases i <;> cases j <;> cases k
      · exact Eq.trans hab hbc
      · exact Eq.symm hab ▸ hbc
      · exact matching.uniqueLeft hab hbc
      · exact hbc ▸ hab
      · exact hbc ▸ hab
      · exact matching.uniqueRight hab hbc
      · exact Eq.symm hab ▸ hbc
      · exact Eq.trans hab hbc

/-- Exactly the partial matchings can be realized by global occupant equality
while preserving both local distinctions. The quotient realizes each matching
with precisely its specified cross-incidence equalities. -/
theorem partial_matching_iff_realizable (r : Bool → Bool → Prop) :
    PartialMatching r ↔
      ∃ (A : Type) (fill : Pole Bool → A), LocallyDistinct fill ∧
        ∀ a b, r a b ↔ fill (false, a) = fill (true, b) := by
  constructor
  · intro matching
    let s := matchingSetoid r matching
    refine ⟨Quotient s, Quotient.mk s, ?_, ?_⟩
    · intro i h
      have heq : s.r (i, false) (i, true) := Quotient.exact h
      cases i <;> exact Bool.noConfusion heq
    · intro a b
      constructor
      · intro h
        exact Quotient.sound (s := s) (show s.r (false, a) (true, b) from h)
      · intro h
        exact (show s.r (false, a) (true, b) from Quotient.exact h)
  · rintro ⟨A, fill, localDistinct, exactMatch⟩
    have matching := filling_gives_partial_matching fill localDistinct
    exact ⟨fun hab hac => matching.uniqueRight ((exactMatch _ _).mp hab) ((exactMatch _ _).mp hac),
      fun hac hbc => matching.uniqueLeft ((exactMatch _ _).mp hac) ((exactMatch _ _).mp hbc)⟩

def sharedFill (pole : Pole Bool) : Bool := pole.2

def freshFill (pole : Pole Bool) : Pole Bool := pole

/-- The same local identity facts allow different answers about recurrence.
The readout in this statement is the mathematical restriction to local
equality. No participant is given a procedure to obtain that readout. -/
theorem same_local_identity_different_recurrence :
    LocallyDistinct sharedFill ∧ LocallyDistinct freshFill ∧
      (∀ i a b, sharedFill (i, a) = sharedFill (i, b) ↔
        freshFill (i, a) = freshFill (i, b)) ∧
      sharedFill (false, false) = sharedFill (true, false) ∧
      freshFill (false, false) ≠ freshFill (true, false) := by
  have sharedLocal : LocallyDistinct sharedFill := fun _ h => Bool.noConfusion h
  have freshLocal : LocallyDistinct freshFill := fun _ h =>
    Bool.noConfusion (congrArg Prod.snd h)
  refine ⟨sharedLocal, freshLocal, ?_, rfl, ?_⟩
  · intro i a b
    exact (local_identity_iff sharedLocal i a b).trans
      (local_identity_iff freshLocal i a b).symm
  · intro h
    exact Bool.noConfusion (congrArg Prod.fst h)

/-! ## Arbitrary declared identifications -/

/-- Equivalence generated by the declared identifications. Transitivity is a
rule for external equality proofs. It does not use a participant's counting
or an internal history. -/
inductive Identified {I : Type u} (links : Pole I → Pole I → Prop) :
    Pole I → Pole I → Prop where
  | link {p q : Pole I} : links p q → Identified links p q
  | refl (p : Pole I) : Identified links p p
  | symm {p q : Pole I} : Identified links p q → Identified links q p
  | trans {p q r : Pole I} :
      Identified links p q → Identified links q r → Identified links p r

def NoLocalCollapse {I : Type u} (links : Pole I → Pole I → Prop) : Prop :=
  ∀ i, ¬ Identified links (i, false) (i, true)

def RespectsLinks {I : Type u} {A : Type v}
    (links : Pole I → Pole I → Prop) (fill : Pole I → A) : Prop :=
  ∀ ⦃p q⦄, links p q → fill p = fill q

theorem respects_generated_identity {I : Type u} {A : Type v}
    {links : Pole I → Pole I → Prop} {fill : Pole I → A}
    (respects : RespectsLinks links fill) {p q : Pole I}
    (h : Identified links p q) : fill p = fill q := by
  induction h with
  | link h => exact respects h
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def identitySetoid {I : Type u} (links : Pole I → Pole I → Prop) :
    Setoid (Pole I) where
  r := Identified links
  iseqv := ⟨Identified.refl, Identified.symm, Identified.trans⟩

abbrev QuotientOccupants {I : Type u} (links : Pole I → Pole I → Prop) :=
  Quotient (identitySetoid links)

def quotientFill {I : Type u} (links : Pole I → Pole I → Prop) :
    Pole I → QuotientOccupants links :=
  Quotient.mk (identitySetoid links)

theorem quotient_fill_eq_iff {I : Type u} (links : Pole I → Pole I → Prop)
    (p q : Pole I) : quotientFill links p = quotientFill links q ↔
      Identified links p q :=
  ⟨Quotient.exact, Quotient.sound (s := identitySetoid links)⟩

theorem quotient_fill_respects {I : Type u} (links : Pole I → Pole I → Prop) :
    RespectsLinks links (quotientFill links) := by
  intro p q h
  exact Quotient.sound (s := identitySetoid links) (Identified.link h)

theorem quotient_fill_locally_distinct {I : Type u} {links : Pole I → Pole I → Prop}
    (consistent : NoLocalCollapse links) : LocallyDistinct (quotientFill links) :=
  fun i h => consistent i (Quotient.exact h)

/-- A global completion exists exactly when declared identifications and their
equality consequences keep each incidence's two occupants apart. -/
theorem completion_iff_no_local_collapse {I : Type u} (links : Pole I → Pole I → Prop) :
    (∃ (A : Type u) (fill : Pole I → A), LocallyDistinct fill ∧ RespectsLinks links fill) ↔
      NoLocalCollapse links := by
  constructor
  · rintro ⟨A, fill, localDistinct, respects⟩ i h
    exact localDistinct i (respects_generated_identity respects h)
  · intro consistent
    exact ⟨QuotientOccupants links, quotientFill links,
      quotient_fill_locally_distinct consistent, quotient_fill_respects links⟩

/-- Any filling respecting the declared links factors uniquely through the
quotient. Local noncollapse is required for the quotient to be a completion,
and factorization itself uses only preservation of the links. -/
theorem quotient_factorization {I : Type u} {A : Type v}
    {links : Pole I → Pole I → Prop} (fill : Pole I → A)
    (respects : RespectsLinks links fill) :
    ∃ f : QuotientOccupants links → A,
      (∀ p, f (quotientFill links p) = fill p) ∧
      ∀ g : QuotientOccupants links → A,
        (∀ p, g (quotientFill links p) = fill p) → g = f := by
  let f := Quotient.lift (s := identitySetoid links) fill (fun _ _ h => by
    change Identified links _ _ at h
    exact respects_generated_identity respects h)
  refine ⟨f, fun _ => rfl, ?_⟩
  intro g hg
  funext q
  refine Quotient.inductionOn q ?_
  intro p
  exact hg p

/-- For consistent declarations, equality in every completion coincides with
the generated equivalence. The quotient supplies a counterexample whenever
the proposed equality is absent from the generated equivalence. -/
theorem forced_identity_iff {I : Type u} {links : Pole I → Pole I → Prop}
    (consistent : NoLocalCollapse links) (p q : Pole I) :
    (∀ (A : Type u) (fill : Pole I → A), LocallyDistinct fill →
      RespectsLinks links fill → fill p = fill q) ↔ Identified links p q := by
  constructor
  · intro forced
    exact Quotient.exact (forced (QuotientOccupants links) (quotientFill links)
      (quotient_fill_locally_distinct consistent) (quotient_fill_respects links))
  · intro identified A fill _ respects
    exact respects_generated_identity respects identified

def addIdentification {I : Type u} (links : Pole I → Pole I → Prop)
    (p q : Pole I) (x y : Pole I) : Prop :=
  links x y ∨ (x = p ∧ y = q)

/-- A proposed equality is realized in some completion exactly when adding it
to the declarations preserves local noncollapse. -/
theorem possible_identity_iff {I : Type u} (links : Pole I → Pole I → Prop)
    (p q : Pole I) :
    (∃ (A : Type u) (fill : Pole I → A), LocallyDistinct fill ∧
      RespectsLinks links fill ∧ fill p = fill q) ↔
      NoLocalCollapse (addIdentification links p q) := by
  constructor
  · rintro ⟨A, fill, localDistinct, respects, equal⟩
    apply (completion_iff_no_local_collapse (addIdentification links p q)).mp
    refine ⟨A, fill, localDistinct, ?_⟩
    intro x y link
    rcases link with old | ⟨rfl, rfl⟩
    · exact respects old
    · exact equal
  · intro consistent
    let extended := addIdentification links p q
    have respects := quotient_fill_respects extended
    exact ⟨QuotientOccupants extended, quotientFill extended,
      quotient_fill_locally_distinct consistent,
      fun {_ _} h => respects (Or.inl h), respects (Or.inr ⟨rfl, rfl⟩)⟩

/-! ## Three-incidence obstruction -/

def cycleFrom (edge : Fin 3) : Pole (Fin 3) := (edge, false)

def cycleTo (edge : Fin 3) : Pole (Fin 3) :=
  if edge = 0 then (1, false) else if edge = 1 then (2, false) else (0, true)

def cycleLinks (keep : Fin 3 → Prop) (p q : Pole (Fin 3)) : Prop :=
  ∃ edge, keep edge ∧ p = cycleFrom edge ∧ q = cycleTo edge

/-- The three links give the chain 0⁻ = 1⁻ = 2⁻ = 0⁺. -/
theorem three_links_force_collapse :
    Identified (cycleLinks (fun _ => True)) (0, false) (0, true) := by
  have first : Identified (cycleLinks (fun _ => True)) (0, false) (1, false) :=
    .link ⟨0, trivial, rfl, rfl⟩
  have second : Identified (cycleLinks (fun _ => True)) (1, false) (2, false) :=
    .link ⟨1, trivial, rfl, rfl⟩
  have third : Identified (cycleLinks (fun _ => True)) (2, false) (0, true) :=
    .link ⟨2, trivial, rfl, rfl⟩
  exact .trans first (.trans second third)

theorem three_links_have_no_completion :
    ¬ ∃ (A : Type) (fill : Pole (Fin 3) → A), LocallyDistinct fill ∧
      RespectsLinks (cycleLinks (fun _ => True)) fill :=
  fun h => (completion_iff_no_local_collapse _).mp h 0 three_links_force_collapse

def omitFlip (omitted incidence : Fin 3) : Bool :=
  (omitted == 0 && incidence == 0) || (omitted == 1 && incidence == 2)

def fillAfterOmitting (omitted : Fin 3) (p : Pole (Fin 3)) : Bool :=
  Bool.xor p.2 (omitFlip omitted p.1)

theorem fill_after_omitting_locally_distinct (omitted : Fin 3) :
    LocallyDistinct (fillAfterOmitting omitted) := by
  intro i
  change Bool.xor false (omitFlip omitted i) ≠ Bool.xor true (omitFlip omitted i)
  cases omitFlip omitted i <;> decide

theorem fill_after_omitting_respects_kept_edges :
    ∀ omitted edge : Fin 3, edge ≠ omitted →
      fillAfterOmitting omitted (cycleFrom edge) =
        fillAfterOmitting omitted (cycleTo edge) := by
  decide

/-- Every deletion of one of these three links allows a two-occupant
completion. This is minimal under deletion for this displayed set of links. -/
theorem each_two_links_have_completion (omitted : Fin 3) :
    LocallyDistinct (fillAfterOmitting omitted) ∧
      RespectsLinks (cycleLinks (fun edge => edge ≠ omitted)) (fillAfterOmitting omitted) := by
  refine ⟨fill_after_omitting_locally_distinct omitted, ?_⟩
  rintro _ _ ⟨edge, kept, rfl, rfl⟩
  exact fill_after_omitting_respects_kept_edges omitted edge kept

end OmegaCodex.IncidenceIdentity
