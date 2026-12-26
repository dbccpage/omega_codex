import WitnessedInternalTransition
import Research.UnnamedStructure.C2.UnnamedStructure

/-! Transport between the standalone transition experiment and the canonical C2 definitions.
Both presentations use the same carrier and partner map. Only the data readout needs
a decision procedure for equality. -/

set_option autoImplicit false

namespace ZjhcWitnessedTransition.CanonicalBridge

abbrev toCanonical (u : U0) : Unnamed.Unpointed :=
  ⟨u.H, ⟨u.ends.swap, u.ends.invol, u.ends.free, u.ends.oneOrbit⟩⟩

abbrev ofCanonical (u : Unnamed.Unpointed) : U0 :=
  ⟨u.H, ⟨u.ends.swap, u.ends.invol, u.ends.free, u.ends.oneOrbit⟩⟩

@[simp] theorem ofCanonical_toCanonical (u : U0) : ofCanonical (toCanonical u) = u := rfl
@[simp] theorem toCanonical_ofCanonical (u : Unnamed.Unpointed) : toCanonical (ofCanonical u) = u := rfl

theorem toCanonical_boolU0 : toCanonical boolU0 = Unnamed.boolModel := rfl

theorem orbit_eq (u : Unnamed.Unpointed) : (ofCanonical u).Orbit = u.Orbit := rfl

private def toCanonicalLabel {H : Type} (p : PairLabel H) : Unnamed.PairLabel H :=
  ⟨p.a, p.b, p.distinct, p.covers⟩

private def ofCanonicalLabel {H : Type} (p : Unnamed.PairLabel H) : PairLabel H :=
  ⟨p.a, p.b, p.distinct, p.covers⟩

/-- Each representative maps to the same two entries. The two swap relations
reduce to the same proposition, so both maps descend to the quotients. -/
def toCanonicalOccurrence {H : Type} : UnorderedOccurrence H → Unnamed.UnorderedOccurrence H :=
  Quot.lift (fun p => Quot.mk Unnamed.SamePair (toCanonicalLabel p))
    (fun _ _ h => Quot.sound (r := Unnamed.SamePair) h)

def ofCanonicalOccurrence {H : Type} : Unnamed.UnorderedOccurrence H → UnorderedOccurrence H :=
  Quot.lift (fun p => Quot.mk SamePair (ofCanonicalLabel p))
    (fun _ _ h => Quot.sound (r := SamePair) h)

@[simp] theorem ofCanonicalOccurrence_toCanonicalOccurrence {H : Type} (o : UnorderedOccurrence H) :
    ofCanonicalOccurrence (toCanonicalOccurrence o) = o :=
  Quot.inductionOn o fun _ => rfl

@[simp] theorem toCanonicalOccurrence_ofCanonicalOccurrence {H : Type} (o : Unnamed.UnorderedOccurrence H) :
    toCanonicalOccurrence (ofCanonicalOccurrence o) = o :=
  Quot.inductionOn o fun _ => rfl

/-- A bare canonical endomorphism commuting with the partner is injective. -/
theorem map_injective (u : Unnamed.Unpointed) (f : Unnamed.Map u u) :
    ∀ x y, f.f x = f.f y → x = y :=
  u0_equivariant_endomorphism_injective (ofCanonical u) f.f f.commutes

theorem occurrence_inhabited (u : Unnamed.Unpointed) : Nonempty (Unnamed.UnorderedOccurrence u.H) := by
  obtain ⟨o⟩ := native_unordered_occurrence_inhabited (ofCanonical u)
  exact ⟨toCanonicalOccurrence o⟩

theorem occurrence_subsingleton (u : Unnamed.Unpointed) (o p : Unnamed.UnorderedOccurrence u.H) :
    o = p := by
  have h := native_unordered_occurrence_subsingleton (ofCanonical u)
    (ofCanonicalOccurrence o) (ofCanonicalOccurrence p)
  calc
    o = _ := (toCanonicalOccurrence_ofCanonicalOccurrence o).symm
    _ = _ := congrArg toCanonicalOccurrence h
    _ = p := toCanonicalOccurrence_ofCanonicalOccurrence p

/-- The supplied update sends every two-copy configuration to the image of the canonical occurrence. -/
theorem step_eq_occurrence (u : Unnamed.Unpointed) (c : UnorderedPair u.H)
    (o : Unnamed.UnorderedOccurrence u.H) :
    makeDiffStep (ofCanonical u) c = embedNativeOcc (ofCanonicalOccurrence o) := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  exact (makeDiffStep_eq_mixed (ofCanonical u) c a).trans
    (embedNativeOcc_eq_mixed (ofCanonical u) (ofCanonicalOccurrence o) a).symm

theorem unique_noninjective_step (u : Unnamed.Unpointed) (f : UnorderedPair u.H → UnorderedPair u.H)
    (commutes : ∀ c, f (exchAct (ofCanonical u) c) = exchAct (ofCanonical u) (f c))
    (noninj : ¬ (∀ c d, f c = f d → c = d)) :
    ∀ c, f c = makeDiffStep (ofCanonical u) c :=
  unique_equivariant_noninjective_step (ofCanonical u) f commutes noninj

/-- The equal-to-different witness with its exchanged twin and persistent update,
specialized to an arbitrary canonical carrier with decidable equality. -/
theorem witnessed_transition (u : Unnamed.Unpointed) [DecidableEq u.H] :
    let step := makeDiffStep (ofCanonical u)
    let exchange := exchAct (ofCanonical u)
    ∃ before : UnorderedPair u.H,
      relReadout before = RelState.equal ∧
      relReadout (step before) = RelState.different ∧
      relReadout before ≠ relReadout (step before) ∧
      relReadout (exchange before) = RelState.equal ∧
      step (exchange before) = step before ∧ step (step before) = step before :=
  witnessed_internal_transition_on_u0 (ofCanonical u)

#print axioms ofCanonical_toCanonical
#print axioms toCanonical_ofCanonical
#print axioms toCanonical_boolU0
#print axioms orbit_eq
#print axioms ofCanonicalOccurrence_toCanonicalOccurrence
#print axioms toCanonicalOccurrence_ofCanonicalOccurrence
#print axioms map_injective
#print axioms occurrence_inhabited
#print axioms occurrence_subsingleton
#print axioms step_eq_occurrence
#print axioms unique_noninjective_step
#print axioms witnessed_transition

end ZjhcWitnessedTransition.CanonicalBridge
