import Init
namespace LivePfpCandidate
def supportProb (n : Nat) : Bool := !(n == 0)
theorem prob_mass_zero_sum_free : ∀ w0 w1 : Nat, w0 + w1 = 0 → w0 = 0 ∧ w1 = 0 := by
  intro w0 w1 h; exact Nat.add_eq_zero_iff.mp h
theorem prob_support_commutes : ∀ w0 w1 : Nat, supportProb (w0 + w1) = (supportProb w0 || supportProb w1) := by
  intro w0 w1; cases w0 <;> cases w1 <;> rfl
theorem signed_amplitude_cancels : ∃ a b : Int × Nat, a.1 ≠ 0 ∧ b.1 ≠ 0 ∧ a.2 = b.2 ∧ a.1 + b.1 = 0 := by
  refine ⟨(1, 4), (-1, 4), by decide, by decide, rfl, by decide⟩
end LivePfpCandidate

import Init
namespace LivePfpCandidate
theorem bad : False := by sorry
end LivePfpCandidate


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


import Init

/-!
# ClassicalComputationDefinitive.lean
AuthorityEffect: None.

Constructive Lean 4.33.0 (`import Init` only, zero `Classical.choice`, zero `sorryAx`)
characterization of "What is a Classical Computation?" on explicit `Terms` in Omega Codex,
together with constructive formalizations of six aligned Grade 5 open-obligation targets
(`OWE-05` Ranks 19 & 24, `OWE-350` Ranks 20 & 25, `OWE-10` Ranks 22 & 27).
-/

namespace ZjhcClassicalComputation

/-! ## Helper lemmas (constructive, zero `Classical.choice`) -/

private theorem bool_not_eq_self (b : Bool) : (!b) = b → False := by
  cases b <;> decide

private theorem bool_xor_false_left (b : Bool) : Bool.xor false b = b := by
  cases b <;> rfl

private theorem bool_xor_assoc (a b c : Bool) :
    Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_cancel_right (a b : Bool) :
    Bool.xor b (Bool.xor b a) = a := by
  cases a <;> cases b <;> rfl

/-! ## Pillar 1: Carrier & Occurrence License (`OWE-05` Ranks 19 & 24) -/

/-- Iterate a partner map `p` `n` times starting from `a`. -/
def orbitWalk {X : Type} (p : X → X) (a : X) : Nat → X
  | 0 => a
  | n + 1 => p (orbitWalk p a n)

/-- Parity classification of the orbit walk under an involutive partner map (Rank 19). -/
theorem orbitWalk_parity {X : Type} (p : X → X) (p_inv : ∀ x, p (p x) = x) (a : X) :
    ∀ k : Nat, orbitWalk p a (2 * k) = a ∧ orbitWalk p a (2 * k + 1) = p a := by
  intro k
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have heven : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hodd : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by omega
    have e1 : orbitWalk p a (2 * (k + 1)) = a := by
      rw [heven, orbitWalk, ih.2, p_inv a]
    have e2 : orbitWalk p a (2 * (k + 1) + 1) = p a := by
      rw [hodd, orbitWalk, e1]
    exact ⟨e1, e2⟩

/-- Coverage predicate asserting `{a, p a}` exhausts all of `X`. -/
def OrbitCovers (X : Type) (a : X) (p : X → X) : Prop :=
  ∀ x : X, x = a ∨ x = p a

/-- Witness-transfer equivalence for an involutive free orbit on `X` (Rank 19). -/
theorem orbit_covers_iff_two_point_readings {X : Type} (p : X → X)
    (p_free : ∀ x, p x ≠ x) (a : X) :
    OrbitCovers X a p ↔
      (∃ b : X, b ≠ a ∧ ∀ x : X, x = a ∨ x = b) := by
  constructor
  · intro hcov
    exact ⟨p a, p_free a, hcov⟩
  · rintro ⟨b, hne, hcov⟩ x
    have hb : b = a ∨ b = p a := by
      cases hcov (p a) with
      | inl hpa => exact False.elim (p_free a hpa)
      | inr hpb => exact Or.inr hpb.symm
    cases hb with
    | inl hba => exact False.elim (hne hba)
    | inr hbp =>
      rw [← hbp]
      exact hcov x

/-- Operational carrier license supplying `[DecidableEq X]` alongside propositional `OrbitCovers`
so a constructive Boolean `encode`/`decode` equivalence can be built without `Classical.choice`. -/
structure OperationalCarrierLicense (X : Type) where
  decEq : DecidableEq X
  anchor : X
  partner : X → X
  partner_inv : ∀ x, partner (partner x) = x
  partner_free : ∀ x, partner x ≠ x
  orbit_covers : OrbitCovers X anchor partner

/-- Encode `X` into `Bool` (`false` for `anchor`, `true` otherwise) using the supplied `decEq`. -/
def encodeCarrierBool {X : Type} (L : OperationalCarrierLicense X) (x : X) : Bool :=
  cond (@decide (x = L.anchor) (L.decEq x L.anchor)) false true

/-- Decode `Bool` into `{anchor, partner anchor}` (`false ↦ anchor`, `true ↦ partner anchor`). -/
def decodeCarrierBool {X : Type} (L : OperationalCarrierLicense X) (b : Bool) : X :=
  cond b (L.partner L.anchor) L.anchor

theorem decodeCarrierBool_encode {X : Type} (L : OperationalCarrierLicense X) (x : X) :
    decodeCarrierBool L (encodeCarrierBool L x) = x := by
  unfold encodeCarrierBool decodeCarrierBool
  cases h : @decide (x = L.anchor) (L.decEq x L.anchor) with
  | true =>
    have hx : x = L.anchor := by
      letI := L.decEq
      exact of_decide_eq_true (by simpa using h)
    subst hx
    rfl
  | false =>
    have hxne : x ≠ L.anchor := by
      letI := L.decEq
      exact of_decide_eq_false (by simpa using h)
    cases L.orbit_covers x with
    | inl ha => exact False.elim (hxne ha)
    | inr hpa => exact hpa.symm

theorem encodeCarrierBool_decode {X : Type} (L : OperationalCarrierLicense X) (b : Bool) :
    encodeCarrierBool L (decodeCarrierBool L b) = b := by
  unfold encodeCarrierBool decodeCarrierBool
  cases b with
  | false =>
    have h : @decide (L.anchor = L.anchor) (L.decEq L.anchor L.anchor) = true := by
      letI := L.decEq
      exact decide_eq_true rfl
    change cond (@decide (L.anchor = L.anchor) (L.decEq L.anchor L.anchor)) false true = false
    rw [h]; rfl
  | true =>
    have h : @decide (L.partner L.anchor = L.anchor) (L.decEq (L.partner L.anchor) L.anchor) = false := by
      letI := L.decEq
      exact decide_eq_false (L.partner_free L.anchor)
    change cond (@decide (L.partner L.anchor = L.anchor) (L.decEq (L.partner L.anchor) L.anchor)) false true = true
    rw [h]; rfl

theorem operational_carrier_equiv_bool {X : Type} (L : OperationalCarrierLicense X) :
    (∀ x : X, decodeCarrierBool L (encodeCarrierBool L x) = x) ∧
    (∀ b : Bool, encodeCarrierBool L (decodeCarrierBool L b) = b) :=
  ⟨decodeCarrierBool_encode L, encodeCarrierBool_decode L⟩

/-- Disjoint 2-cycle involution on `Fin 4`: `0 ↔ 1`, `2 ↔ 3` (Rank 19 control). -/
def fin4TwoCycle (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨3, by decide⟩
  | _ => ⟨2, by decide⟩

theorem fin4TwoCycle_inv : ∀ x : Fin 4, fin4TwoCycle (fin4TwoCycle x) = x := by
  intro ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => omega

theorem fin4TwoCycle_free : ∀ x : Fin 4, fin4TwoCycle x ≠ x := by
  intro ⟨v, hv⟩ h
  match v with
  | 0 => cases h
  | 1 => cases h
  | 2 => cases h
  | 3 => cases h
  | n + 4 => omega

theorem fin4TwoCycle_orbit_unreached :
    ¬ OrbitCovers (Fin 4) ⟨0, by decide⟩ fin4TwoCycle := by
  intro h
  have h2 := h ⟨2, by decide⟩
  cases h2 with
  | inl h0 => cases h0
  | inr h1 =>
    change (⟨2, by decide⟩ : Fin 4) = ⟨1, by decide⟩ at h1
    cases h1

/-- Rank 24: finite chart family with `numCharts` two-ended charts and pole links `(c1, p1, c2, p2)`. -/
structure ChartFamily where
  numCharts : Nat
  links : List (Nat × Bool × Nat × Bool)

/-- Color of chart pole `(c, p)` under chart coloring `col : Nat → Bool`. -/
def poleColor (col : Nat → Bool) (c : Nat) (p : Bool) : Bool :=
  if p then !(col c) else col c

/-- Propositional validity of a global 2-coloring on `fam`. -/
def ChartColoringHolds (fam : ChartFamily) (col : Nat → Bool) : Prop :=
  ∀ c1 p1 c2 p2, (c1, p1, c2, p2) ∈ fam.links →
    poleColor col c1 p1 = poleColor col c2 p2

/-- Executable checker for a candidate global chart 2-coloring list. -/
def checkChartColoring (fam : ChartFamily) (col : List Bool) : Bool :=
  (col.length == fam.numCharts) &&
  fam.links.all fun (c1, p1, c2, p2) =>
    match col[c1]?, col[c2]? with
    | some b1, some b2 =>
      (if p1 then !b1 else b1) == (if p2 then !b2 else b2)
    | _, _ => false

theorem checkChartColoring_sound (fam : ChartFamily) (col : List Bool)
    (hok : checkChartColoring fam col = true) :
    ChartColoringHolds fam (fun i => col.getD i false) := by
  intro c1 p1 c2 p2 hmem
  unfold checkChartColoring at hok
  cases hlen : (col.length == fam.numCharts)
  · rw [hlen] at hok; cases hok
  · rw [hlen] at hok
    have h2 : (fam.links.all fun (a1, q1, a2, q2) =>
        match col[a1]?, col[a2]? with
        | some b1, some b2 => (if q1 then !b1 else b1) == (if q2 then !b2 else b2)
        | _, _ => false) = true := by
      simpa using hok
    have hel := List.all_eq_true.mp h2 (c1, p1, c2, p2) hmem
    dsimp only at hel
    cases hg1 : col[c1]? with
    | none => rw [hg1] at hel; cases hel
    | some b1 =>
      cases hg2 : col[c2]? with
      | none => rw [hg1, hg2] at hel; cases hel
      | some b2 =>
        rw [hg1, hg2] at hel
        have hdg1 : col.getD c1 false = b1 := by simp [List.getD, hg1]
        have hdg2 : col.getD c2 false = b2 := by simp [List.getD, hg2]
        unfold poleColor
        dsimp only
        rw [hdg1, hdg2]
        exact eq_of_beq hel

/-- Check whether one undirected link step connects `(c1, p1)` and `(c2, p2)` in `fam`. -/
def checkWalkStep (fam : ChartFamily) (c1 : Nat) (p1 : Bool) (c2 : Nat) (p2 : Bool) : Bool :=
  fam.links.any fun (a1, q1, a2, q2) =>
    ((a1 == c1) && (q1 == p1) && (a2 == c2) && (q2 == p2)) ||
    ((a2 == c1) && (q2 == p1) && (a1 == c2) && (q1 == p2))

theorem checkWalkStep_sound (fam : ChartFamily) (col : Nat → Bool)
    (hcol : ChartColoringHolds fam col) {c1 c2 : Nat} {p1 p2 : Bool}
    (hstep : checkWalkStep fam c1 p1 c2 p2 = true) :
    poleColor col c1 p1 = poleColor col c2 p2 := by
  unfold checkWalkStep at hstep
  obtain ⟨⟨a1, q1, a2, q2⟩, hmem, heq⟩ := List.any_eq_true.mp hstep
  dsimp only at heq
  have h1 := hcol a1 q1 a2 q2 hmem
  cases hdir : ((a1 == c1) && (q1 == p1) && (a2 == c2) && (q2 == p2))
  · rw [hdir] at heq
    simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := heq
    exact h1.symm
  · simp only [Bool.and_eq_true, beq_iff_eq] at hdir
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hdir
    exact h1

/-- Parity accumulator across links + opposite-end chart crossings.
`sameColor` is `true` iff current pole has same color as `(startC, startP)`.
Crossing chart `(nextC, nextInP) → (nextC, !nextInP)` always flips color. -/
def checkOddParityChainAux (fam : ChartFamily) (startC : Nat) (startP : Bool) :
    Nat → Bool → Bool → List (Nat × Bool) → Bool
  | curC, curP, sameColor, [] =>
    (curC == startC) && (curP == startP) && (!sameColor)
  | curC, curP, sameColor, (nextC, nextInP) :: rest =>
    checkWalkStep fam curC curP nextC nextInP &&
    checkOddParityChainAux fam startC startP nextC (!nextInP) (!sameColor) rest

def checkOddParityChain (fam : ChartFamily) (startC : Nat) (startP : Bool)
    (steps : List (Nat × Bool)) : Bool :=
  checkOddParityChainAux fam startC startP startC startP true steps

private theorem poleColor_flip (col : Nat → Bool) (c : Nat) (p : Bool) :
    poleColor col c (!p) = !(poleColor col c p) := by
  unfold poleColor
  cases p <;> cases col c <;> rfl

theorem checkOddParityChainAux_refutes (fam : ChartFamily) (col : Nat → Bool)
    (hcol : ChartColoringHolds fam col) (startC : Nat) (startP : Bool)
    (steps : List (Nat × Bool)) (curC : Nat) (curP sameColor : Bool)
    (hchain : checkOddParityChainAux fam startC startP curC curP sameColor steps = true)
    (hinv : poleColor col curC curP =
      if sameColor then poleColor col startC startP else !(poleColor col startC startP)) :
    False := by
  induction steps generalizing curC curP sameColor with
  | nil =>
    unfold checkOddParityChainAux at hchain
    simp only [Bool.and_eq_true, beq_iff_eq] at hchain
    obtain ⟨⟨rfl, rfl⟩, hnot⟩ := hchain
    have hs : sameColor = false := by cases sameColor <;> simp_all
    rw [hs] at hinv
    exact bool_not_eq_self _ hinv.symm
  | cons hd rest ih =>
    rcases hd with ⟨nextC, nextInP⟩
    unfold checkOddParityChainAux at hchain
    simp only [Bool.and_eq_true] at hchain
    obtain ⟨hstep, hrest⟩ := hchain
    have hlink := checkWalkStep_sound fam col hcol hstep
    have hnext : poleColor col nextC (!nextInP) =
        if !sameColor then poleColor col startC startP else !(poleColor col startC startP) := by
      rw [poleColor_flip, ← hlink, hinv]
      cases sameColor <;> cases poleColor col startC startP <;> rfl
    exact ih nextC (!nextInP) (!sameColor) hrest hnext

theorem checkOddParityChain_refutes_coloring (fam : ChartFamily)
    (startC : Nat) (startP : Bool) (steps : List (Nat × Bool))
    (hchain : checkOddParityChain fam startC startP steps = true) :
    ¬ ∃ col : Nat → Bool, ChartColoringHolds fam col := by
  rintro ⟨col, hcol⟩
  exact checkOddParityChainAux_refutes fam col hcol startC startP steps startC startP true
    hchain (by simp)

/-- Link quotient compatibility condition for Rank 24. -/
def LinkRespectsQuotient (fam : ChartFamily) (q : Nat × Bool → Nat) : Prop :=
  ∀ c1 p1 c2 p2, (c1, p1, c2, p2) ∈ fam.links → q (c1, p1) = q (c2, p2)

/-- A consistent descended fixed-point-free partner `g : Nat → Nat` on quotient vertices
maps `q (c, p)` to `q (c, !p)`. -/
def DescendedPartnerWellDefined (fam : ChartFamily) (q : Nat × Bool → Nat) (g : Nat → Nat) : Prop :=
  LinkRespectsQuotient fam q ∧
  (∀ v, g (q v) = q (v.1, !v.2)) ∧
  (∀ k, g k ≠ k)

/-- If linked poles `(c1, p1)` and `(c2, p2)` have opposites in distinct quotient classes
`q (c1, !p1) ≠ q (c2, !p2)`, no descended partner `g` can exist (Rank 24). -/
theorem opposite_mismatch_refutes_descended_partner (fam : ChartFamily)
    (q : Nat × Bool → Nat) (c1 c2 : Nat) (p1 p2 : Bool)
    (hlink : (c1, p1, c2, p2) ∈ fam.links)
    (hne : q (c1, !p1) ≠ q (c2, !p2)) :
    ¬ ∃ g : Nat → Nat, DescendedPartnerWellDefined fam q g := by
  rintro ⟨g, hq, hcomp, _⟩
  have h1 := hcomp (c1, p1)
  have h2 := hcomp (c2, p2)
  have hqeq : q (c1, p1) = q (c2, p2) := hq c1 p1 c2 p2 hlink
  dsimp only at h1 h2
  rw [hqeq, h2] at h1
  exact hne h1.symm

/-- Rank 24 odd-triangle control: 3 charts, neither 2-colorable nor admitting partner descent. -/
def triangleFam : ChartFamily :=
  { numCharts := 3
    links := [(0, false, 2, false), (2, true, 1, false), (1, true, 0, true)] }

theorem triangleFam_no_coloring :
    ¬ ∃ col : Nat → Bool, ChartColoringHolds triangleFam col := by
  apply checkOddParityChain_refutes_coloring triangleFam 0 false [(2, false), (1, false), (0, true)]
  decide

def triangleQ : Nat × Bool → Nat
  | (0, false) => 0
  | (2, false) => 0
  | (2, true)  => 1
  | (1, false) => 1
  | _          => 2

theorem triangleFam_no_descended_partner :
    ¬ ∃ g : Nat → Nat, DescendedPartnerWellDefined triangleFam triangleQ g := by
  apply opposite_mismatch_refutes_descended_partner triangleFam triangleQ 0 2 false false
  · decide
  · decide

/-- Rank 24 colorable-square control: 4 charts, globally 2-colorable, yet partner descent fails. -/
def squareCompetingFam : ChartFamily :=
  { numCharts := 4
    links := [(0, false, 3, false), (0, true, 1, false), (1, true, 2, false), (2, true, 3, true)] }

theorem squareCompetingFam_two_colorable :
    ∃ col : Nat → Bool, ChartColoringHolds squareCompetingFam col := by
  refine ⟨fun i => [false, true, false, false].getD i false, ?_⟩
  apply checkChartColoring_sound squareCompetingFam [false, true, false, false]
  decide

def squareQ : Nat × Bool → Nat
  | (0, false) => 0
  | (3, false) => 0
  | (0, true)  => 1
  | (1, false) => 1
  | (1, true)  => 2
  | (2, false) => 2
  | _          => 3

theorem squareCompetingFam_no_descended_partner :
    ¬ ∃ g : Nat → Nat, DescendedPartnerWellDefined squareCompetingFam squareQ g := by
  apply opposite_mismatch_refutes_descended_partner squareCompetingFam squareQ 0 3 false false
  · decide
  · decide

/-- Rank 24 positive control: isolated single chart (`1` chart, no cross-links). -/
def isolatedChartFam : ChartFamily :=
  { numCharts := 1, links := [] }

theorem isolatedChartFam_positive :
    (∃ col : Nat → Bool, ChartColoringHolds isolatedChartFam col) ∧
    (∃ g : Nat → Nat, DescendedPartnerWellDefined isolatedChartFam (fun p => if p.2 then 1 else 0) g) := by
  refine ⟨⟨fun i => [false].getD i false, ?_⟩, ⟨fun k => if k == 0 then 1 else 0, ?_, ?_, ?_⟩⟩
  · apply checkChartColoring_sound isolatedChartFam [false]
    decide
  · intro c1 p1 c2 p2 hmem; cases hmem
  · intro ⟨c, p⟩; cases p <;> rfl
  · intro k
    cases k with
    | zero => decide
    | succ n => exact Nat.zero_ne_add_one n

/-! ## Pillar 2: Finite Rewrites, Causal History Quotient & Finite-Wire Carriers (`OWE-350` Ranks 20 & 25) -/

inductive Sym where
  | one
  | two
  deriving DecidableEq, Repr

open Sym

def countTwos : List Sym → Nat
  | [] => 0
  | Sym.two :: rest => countTwos rest + 1
  | Sym.one :: rest => countTwos rest

def invCount : List Sym → Nat
  | [] => 0
  | Sym.one :: rest => countTwos rest + invCount rest
  | Sym.two :: rest => invCount rest

/-- Perform rewrite `12 → 21` at zero-based offset `k`, matching `k` first for definitional reduction. -/
def applySwap (w : List Sym) (k : Nat) : Option (List Sym) :=
  match k, w with
  | 0, Sym.one :: Sym.two :: rest => some (Sym.two :: Sym.one :: rest)
  | 0, _ => none
  | _ + 1, [] => none
  | k' + 1, x :: rest => (applySwap rest k').map (x :: ·)

private theorem applySwap_succ_def (x : Sym) (xs : List Sym) (k : Nat) :
    applySwap (x :: xs) (k + 1) = (applySwap xs k).map (x :: ·) := by
  rfl

private theorem applySwap_countTwos : ∀ (w w' : List Sym) (k : Nat),
    applySwap w k = some w' → countTwos w' = countTwos w := by
  intro w
  induction w with
  | nil => intro w' k h; cases k <;> cases h
  | cons x xs ih =>
    intro w' k h
    cases k with
    | zero =>
      cases x with
      | two => cases h
      | one =>
        cases xs with
        | nil => cases h
        | cons y rest =>
          cases y with
          | one => cases h
          | two =>
            cases h
            simp [countTwos]
    | succ k' =>
      rw [applySwap_succ_def] at h
      cases hs : applySwap xs k' with
      | none => rw [hs] at h; cases h
      | some ys =>
        rw [hs] at h
        cases h
        have hct := ih ys k' hs
        cases x <;> simp [countTwos, hct]

theorem applySwap_decreases_invCount : ∀ (w w' : List Sym) (k : Nat),
    applySwap w k = some w' → invCount w' + 1 = invCount w := by
  intro w
  induction w with
  | nil => intro w' k h; cases k <;> cases h
  | cons x xs ih =>
    intro w' k h
    cases k with
    | zero =>
      cases x with
      | two => cases h
      | one =>
        cases xs with
        | nil => cases h
        | cons y rest =>
          cases y with
          | one => cases h
          | two =>
            cases h
            simp [invCount, countTwos]
            omega
    | succ k' =>
      rw [applySwap_succ_def] at h
      cases hs : applySwap xs k' with
      | none => rw [hs] at h; cases h
      | some ys =>
        rw [hs] at h
        cases h
        have hi := ih ys k' hs
        have hct := applySwap_countTwos xs ys k' hs
        cases x
        · simp [invCount, hct]; omega
        · simp [invCount, hi]

/-- Replay a list of move offsets on a starting word. -/
def replayMoves : List Sym → List Nat → Option (List Sym)
  | w, [] => some w
  | w, k :: ks =>
    match applySwap w k with
    | some w' => replayMoves w' ks
    | none => none

private theorem applySwap_ge_two (x y : Sym) (rest : List Sym) (k : Nat) :
    applySwap (x :: y :: rest) (k + 2) = (applySwap rest k).map (fun r => x :: y :: r) := by
  rw [applySwap_succ_def, applySwap_succ_def]
  cases applySwap rest k <;> rfl

theorem disjoint_swaps_commute (i j : Nat) (hij : i + 2 ≤ j) (w : List Sym) :
    replayMoves w [i, j] = replayMoves w [j, i] := by
  induction w generalizing i j with
  | nil =>
    cases i <;> cases j <;> simp [replayMoves, applySwap]
  | cons x xs ih =>
    cases i with
    | zero =>
      cases xs with
      | nil =>
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        simp [replayMoves, applySwap]
      | cons y rest =>
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        cases x with
        | two =>
          cases hsr : applySwap rest k <;> simp [replayMoves, applySwap, hsr]
        | one =>
          cases y with
          | one =>
            cases hsr : applySwap rest k <;> simp [replayMoves, applySwap, hsr]
          | two =>
            cases hsr : applySwap rest k <;> simp [replayMoves, applySwap, hsr]
    | succ i' =>
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hij' : i' + 2 ≤ j' := by omega
      have hih := ih i' j' hij'
      unfold replayMoves
      rw [applySwap_succ_def, applySwap_succ_def]
      cases hsi : applySwap xs i' with
      | none =>
        cases hsj : applySwap xs j' with
        | none => simp
        | some ys_j =>
          dsimp only [Option.map]
          unfold replayMoves
          rw [applySwap_succ_def]
          simp only [replayMoves, hsi, hsj] at hih
          cases hsji : applySwap ys_j i' with
          | none => simp
          | some _ => rw [hsji] at hih; simp at hih
      | some ys_i =>
        cases hsj : applySwap xs j' with
        | none =>
          dsimp only [Option.map]
          unfold replayMoves
          rw [applySwap_succ_def]
          simp only [replayMoves, hsi, hsj] at hih
          cases hsij : applySwap ys_i j' with
          | none => simp
          | some _ => rw [hsij] at hih; simp at hih
        | some ys_j =>
          dsimp only [Option.map]
          unfold replayMoves
          rw [applySwap_succ_def, applySwap_succ_def]
          simp only [replayMoves, hsi, hsj] at hih
          cases hsij : applySwap ys_i j' with
          | none =>
            cases hsji : applySwap ys_j i' with
            | none => simp
            | some _ => rw [hsij, hsji] at hih; simp at hih
          | some zs_ij =>
            cases hsji : applySwap ys_j i' with
            | none => rw [hsij, hsji] at hih; simp at hih
            | some zs_ji =>
              rw [hsij, hsji] at hih
              simp only at hih
              have hzs : zs_ij = zs_ji := by injection hih
              simp [hzs]

/-- Rank 20: Adjacent disjoint-interchange equivalence on move lists. -/
inductive InterchangeEqv : List Nat → List Nat → Prop
  | refl (m : List Nat) : InterchangeEqv m m
  | swap (pre post : List Nat) (i j : Nat) (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
      InterchangeEqv (pre ++ i :: j :: post) (pre ++ j :: i :: post)
  | symm {a b : List Nat} : InterchangeEqv a b → InterchangeEqv b a
  | trans {a b c : List Nat} : InterchangeEqv a b → InterchangeEqv b c → InterchangeEqv a c

theorem diamond_1212_witness :
    replayMoves [one, two, one, two] [0, 2] = some [two, one, two, one] ∧
    replayMoves [one, two, one, two] [2, 0] = some [two, one, two, one] ∧
    ([0, 2] : List Nat) ≠ [2, 0] ∧
    InterchangeEqv [0, 2] [2, 0] := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  exact InterchangeEqv.swap [] [] 0 2 (Or.inl (by decide))

/-- Canonical leftmost-first normalization for commuting independent adjacent moves. -/
def sortPass : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    if a + 2 ≤ b ∨ b + 2 ≤ a then
      if b < a then b :: sortPass (a :: rest) else a :: sortPass (b :: rest)
    else
      a :: sortPass (b :: rest)

def repeatSort : Nat → List Nat → List Nat
  | 0, xs => xs
  | n + 1, xs => repeatSort n (sortPass xs)

def normalizeMoves (m : List Nat) : List Nat :=
  repeatSort m.length m

theorem normalize_examples :
    normalizeMoves [2, 0] = [0, 2] ∧ normalizeMoves [0, 2] = [0, 2] ∧
    normalizeMoves [1, 0] = [1, 0] := by
  simp [normalizeMoves, repeatSort, sortPass]

/-- Rank 25: Finite-wire carrier (`BitWord := List Bool`) and finite flip supports. -/
abbrev BitWord := List Bool

def bitWordLt : BitWord → BitWord → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | false :: _, true :: _ => true
  | true :: _, false :: _ => false
  | _ :: xs, _ :: ys => bitWordLt xs ys

/-- Recursive XOR parity flip predicate on finite support list `L`. -/
def wireFlipParity : List BitWord → BitWord → Bool
  | [], _ => false
  | u :: us, w => Bool.xor (u == w) (wireFlipParity us w)

def evalWireSupport (L : List BitWord) (f : BitWord → Bool) (w : BitWord) : Bool :=
  if wireFlipParity L w then !(f w) else f w

theorem wireFlipParity_pair_cancel (u w : BitWord) (L : List BitWord) :
    wireFlipParity (u :: u :: L) w = wireFlipParity L w := by
  dsimp [wireFlipParity]
  exact bool_xor_cancel_right (wireFlipParity L w) (u == w)

def insertToggleWord (w : BitWord) : List BitWord → List BitWord
  | [] => [w]
  | u :: us =>
    if w == u then us
    else if bitWordLt w u then w :: u :: us
    else u :: insertToggleWord w us

def canonSupportAux : List BitWord → List BitWord → List BitWord
  | [], acc => acc
  | w :: ws, acc => canonSupportAux ws (insertToggleWord w acc)

def canonSupport (L : List BitWord) : List BitWord :=
  canonSupportAux L []

theorem wireFlipParity_insertToggleWord (x w : BitWord) (L : List BitWord) :
    wireFlipParity (insertToggleWord x L) w = Bool.xor (x == w) (wireFlipParity L w) := by
  induction L with
  | nil => rfl
  | cons u us ih =>
    unfold insertToggleWord
    split
    · next hxu =>
      have hx_eq : x = u := eq_of_beq hxu
      subst hx_eq
      dsimp [wireFlipParity]
      exact (bool_xor_cancel_right (wireFlipParity us w) (x == w)).symm
    · split
      · rfl
      · dsimp [wireFlipParity]
        rw [ih]
        rw [← bool_xor_assoc, ← bool_xor_assoc]
        cases (u == w) <;> cases (x == w) <;> rfl

theorem wireFlipParity_canonSupportAux (L acc : List BitWord) (w : BitWord) :
    wireFlipParity (canonSupportAux L acc) w =
      Bool.xor (wireFlipParity acc w) (wireFlipParity L w) := by
  induction L generalizing acc with
  | nil =>
    dsimp [canonSupportAux, wireFlipParity]
    cases wireFlipParity acc w <;> rfl
  | cons x xs ih =>
    dsimp [canonSupportAux]
    rw [ih (insertToggleWord x acc), wireFlipParity_insertToggleWord]
    dsimp [wireFlipParity]
    rw [bool_xor_assoc]
    cases wireFlipParity acc w <;> cases (x == w) <;> cases wireFlipParity xs w <;> rfl

theorem wireFlipParity_canonSupport (L : List BitWord) (w : BitWord) :
    wireFlipParity (canonSupport L) w = wireFlipParity L w := by
  unfold canonSupport
  rw [wireFlipParity_canonSupportAux]
  exact bool_xor_false_left (wireFlipParity L w)

theorem canonSupport_preserves_action (L : List BitWord) (f : BitWord → Bool) (w : BitWord) :
    evalWireSupport (canonSupport L) f w = evalWireSupport L f w := by
  unfold evalWireSupport
  rw [wireFlipParity_canonSupport]

def maxWordLen : List BitWord → Nat
  | [] => 0
  | w :: ws => Nat.max w.length (maxWordLen ws)

private theorem length_le_maxWordLen {w : BitWord} {L : List BitWord} (hm : w ∈ L) :
    w.length ≤ maxWordLen L := by
  induction L with
  | nil => cases hm
  | cons hd tl ih =>
    cases hm with
    | head => exact Nat.le_max_left w.length (maxWordLen tl)
    | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_max_right hd.length (maxWordLen tl))

def everywhereFlip (f : BitWord → Bool) (w : BitWord) : Bool := !(f w)

/-- Every finite wire support leaves `replicate (maxWordLen L + 1) false` unflipped (Rank 25). -/
theorem everywhereFlip_not_finite_wire (L : List BitWord) (f : BitWord → Bool) :
    ∃ w : BitWord, evalWireSupport L f w ≠ everywhereFlip f w := by
  let w : BitWord := List.replicate (maxWordLen L + 1) false
  have hnot : wireFlipParity L w = false := by
    suffices h : ∀ M : List BitWord, (∀ v ∈ M, v ≠ w) → wireFlipParity M w = false by
      apply h L
      intro v hv heq
      have hlen : v.length ≤ maxWordLen L := length_le_maxWordLen hv
      have hwlen : w.length = maxWordLen L + 1 := List.length_replicate
      rw [heq, hwlen] at hlen
      omega
    intro M hne
    induction M with
    | nil => rfl
    | cons hd tl ih =>
      dsimp [wireFlipParity]
      have hu : (hd == w) = false := by
        cases hc : (hd == w)
        · rfl
        · exact False.elim (hne hd (List.Mem.head tl) (eq_of_beq hc))
      have htl := ih (fun v hv => hne v (List.Mem.tail hd hv))
      rw [hu, htl]
      rfl
  refine ⟨w, ?_⟩
  unfold evalWireSupport everywhereFlip
  rw [hnot]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro h
  exact bool_not_eq_self (f w) h.symm

/-! ## Pillar 3: Finite-State Comparison, Transcript Locality & Ancilla Price (`OWE-10` Ranks 22 & 27) -/

structure FSGen where
  states : Nat
  pos : 0 < states
  init : Fin states
  step : Fin states → Fin states
  out : Fin states → Bool

def fsRun {g : FSGen} : Nat → Fin g.states → Fin g.states
  | 0, s => s
  | n + 1, s => fsRun n (g.step s)

def fsEmit (g : FSGen) (k : Nat) : Bool :=
  g.out (fsRun k g.init)

def findGeneratorMismatchAux (g1 g2 : FSGen) :
    Nat → Nat → Fin g1.states → Fin g2.states → Option Nat
  | 0, _, _, _ => none
  | rem + 1, idx, s1, s2 =>
    if g1.out s1 != g2.out s2 then some idx
    else findGeneratorMismatchAux g1 g2 rem (idx + 1) (g1.step s1) (g2.step s2)

def findGeneratorMismatch (g1 g2 : FSGen) (bound : Nat) : Option Nat :=
  findGeneratorMismatchAux g1 g2 bound 0 g1.init g2.init

private theorem findGeneratorMismatchAux_some (g1 g2 : FSGen) :
    ∀ (rem idx : Nat) (s1 : Fin g1.states) (s2 : Fin g2.states) (k : Nat),
      findGeneratorMismatchAux g1 g2 rem idx s1 s2 = some k →
      ∃ d : Nat, d < rem ∧ k = idx + d ∧
        g1.out (fsRun d s1) ≠ g2.out (fsRun d s2) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h; cases h
  | succ rem ih =>
    intro idx s1 s2 k h
    unfold findGeneratorMismatchAux at h
    cases hne : (g1.out s1 != g2.out s2)
    · rw [hne] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨d, hdlt, rfl, hout⟩ := ih (idx + 1) (g1.step s1) (g2.step s2) k h
      refine ⟨d + 1, Nat.succ_lt_succ hdlt, by omega, ?_⟩
      simpa [fsRun] using hout
    · rw [hne] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨0, Nat.zero_lt_succ rem, by omega, ?_⟩
      simpa [fsRun, bne_iff_ne] using hne

theorem findGeneratorMismatch_some_spec (g1 g2 : FSGen) (bound k : Nat)
    (h : findGeneratorMismatch g1 g2 bound = some k) :
    k < bound ∧ fsEmit g1 k ≠ fsEmit g2 k := by
  obtain ⟨d, hdlt, hk, hout⟩ := findGeneratorMismatchAux_some g1 g2 bound 0 g1.init g2.init k h
  rw [Nat.zero_add] at hk
  subst hk
  exact ⟨hdlt, hout⟩

private theorem findGeneratorMismatchAux_none (g1 g2 : FSGen) :
    ∀ (rem idx : Nat) (s1 : Fin g1.states) (s2 : Fin g2.states),
      findGeneratorMismatchAux g1 g2 rem idx s1 s2 = none →
      ∀ d : Nat, d < rem → g1.out (fsRun d s1) = g2.out (fsRun d s2) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ d hd; omega
  | succ rem ih =>
    intro idx s1 s2 h d hd
    unfold findGeneratorMismatchAux at h
    cases hne : (g1.out s1 != g2.out s2)
    · rw [hne] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases d with
      | zero =>
        simp [fsRun]
        cases ha : g1.out s1 <;> cases hb : g2.out s2 <;> simp_all
      | succ d' =>
        exact ih (idx + 1) (g1.step s1) (g2.step s2) h d' (Nat.lt_of_succ_lt_succ hd)
    · rw [hne] at h; simp at h

theorem findGeneratorMismatch_none_spec (g1 g2 : FSGen) (bound : Nat)
    (h : findGeneratorMismatch g1 g2 bound = none) :
    ∀ k : Nat, k < bound → fsEmit g1 k = fsEmit g2 k :=
  findGeneratorMismatchAux_none g1 g2 bound 0 g1.init g2.init h

def genPrefixA : FSGen :=
  { states := 16
    pos := by decide
    init := ⟨0, by decide⟩
    step := fun s => ⟨(s.val + 1) % 16, Nat.mod_lt _ (by decide)⟩
    out := fun s => s.val == 15 }

def genPrefixB : FSGen :=
  { states := 16
    pos := by decide
    init := ⟨0, by decide⟩
    step := fun s => ⟨(s.val + 1) % 16, Nat.mod_lt _ (by decide)⟩
    out := fun _ => false }

theorem rank22_prefix_divergence_witness :
    findGeneratorMismatch genPrefixA genPrefixB 256 = some 15 ∧
    (∀ k : Nat, k < 15 → fsEmit genPrefixA k = fsEmit genPrefixB k) ∧
    fsEmit genPrefixA 15 ≠ fsEmit genPrefixB 15 := by
  refine ⟨by decide, ?_, by decide⟩
  apply findGeneratorMismatch_none_spec genPrefixA genPrefixB 15
  decide

/-! ### Constructive Finite-State Pigeonhole & Rank 22 Product-Scan Completeness -/

private def findMatchFirst {α : Type} (p : α → Bool) (f : Nat → α) :
    Nat → Nat → Option Nat
  | _, 0 => none
  | start, len + 1 =>
    if p (f start) then some start else findMatchFirst p f (start + 1) len

private theorem findMatchFirst_some {α : Type} (p : α → Bool) (f : Nat → α) :
    ∀ (start len j : Nat),
      findMatchFirst p f start len = some j →
      start ≤ j ∧ j < start + len ∧ p (f j) = true ∧
      (∀ m : Nat, start ≤ m → m < j → p (f m) = false)
  | _, 0, _, h => by simp [findMatchFirst] at h
  | start, len + 1, j, h => by
    unfold findMatchFirst at h
    cases hp : p (f start)
    · rw [hp] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hs, hlt, htrue, hbefore⟩ := findMatchFirst_some p f (start + 1) len j h
      refine ⟨Nat.le_trans (Nat.le_succ start) hs, by omega, htrue, ?_⟩
      intro m hsm hmj
      by_cases hmeq : m = start
      · subst hmeq; exact hp
      · exact hbefore m (by omega) hmj
    · rw [hp] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, by omega, hp, fun m hsm hms => by omega⟩

private theorem findMatchFirst_none {α : Type} (p : α → Bool) (f : Nat → α) :
    ∀ (start len : Nat),
      findMatchFirst p f start len = none →
      ∀ m : Nat, start ≤ m → m < start + len → p (f m) = false
  | _, 0, _, _, _, hlt => by omega
  | start, len + 1, h, m, hsm, hlt => by
    unfold findMatchFirst at h
    cases hp : p (f start)
    · rw [hp] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hmeq : m = start
      · subst hmeq; exact hp
      · exact findMatchFirst_none p f (start + 1) len h m (by omega) (by omega)
    · rw [hp] at h; simp at h

/-- Constructive Pigeonhole Principle on `Fin (m + 1)` over inputs `[0 .. m + 1]` (zero `Classical.choice`). -/
theorem fin_pigeonhole_repeat_succ :
    ∀ (m : Nat) (f : Nat → Fin (m + 1)),
      ∃ i j : Nat, i < j ∧ j ≤ m + 1 ∧ f i = f j
  | 0, f => by
    refine ⟨0, 1, by decide, by decide, Fin.ext ?_⟩
    have h0 : (f 0).val < 1 := (f 0).isLt
    have h1 : (f 1).val < 1 := (f 1).isLt
    omega
  | m + 1, f => by
    let p : Fin (m + 2) → Bool := fun x => Nat.beq x.val (m + 1)
    cases h1 : findMatchFirst p f 0 (m + 3) with
    | none =>
      have hmiss := findMatchFirst_none p f 0 (m + 3) h1
      let g : Nat → Fin (m + 1) := fun k =>
        ⟨(f k).val % (m + 1), Nat.mod_lt _ (Nat.zero_lt_succ m)⟩
      obtain ⟨i, j, hij, hjm, heq⟩ := fin_pigeonhole_repeat_succ m g
      have hfi : (f i).val < m + 1 := by
        have hfalse := hmiss i (Nat.zero_le _) (by omega)
        have hlt := (f i).isLt
        have hne : (f i).val ≠ m + 1 := by
          intro hveq
          have hp1 : p (f i) = true := by
            change Nat.beq (f i).val (m + 1) = true
            rw [hveq, Nat.beq_refl]
          rw [hp1] at hfalse; cases hfalse
        omega
      have hfj : (f j).val < m + 1 := by
        have hfalse := hmiss j (Nat.zero_le _) (by omega)
        have hlt := (f j).isLt
        have hne : (f j).val ≠ m + 1 := by
          intro hveq
          have hp1 : p (f j) = true := by
            change Nat.beq (f j).val (m + 1) = true
            rw [hveq, Nat.beq_refl]
          rw [hp1] at hfalse; cases hfalse
        omega
      have hgi : (g i).val = (f i).val := Nat.mod_eq_of_lt hfi
      have hgj : (g j).val = (f j).val := Nat.mod_eq_of_lt hfj
      have hval : (f i).val = (f j).val := by
        rw [← hgi, ← hgj]
        exact congrArg Fin.val heq
      exact ⟨i, j, hij, by omega, Fin.ext hval⟩
    | some i =>
      obtain ⟨_, hi_lt, hi_p, hbefore⟩ := findMatchFirst_some p f 0 (m + 3) i h1
      have hi_val : (f i).val = m + 1 := Nat.eq_of_beq_eq_true hi_p
      cases h2 : findMatchFirst p f (i + 1) (m + 2 - i) with
      | some j =>
        obtain ⟨hj_ge, hj_lt, hj_p, _⟩ := findMatchFirst_some p f (i + 1) (m + 2 - i) j h2
        have hj_val : (f j).val = m + 1 := Nat.eq_of_beq_eq_true hj_p
        exact ⟨i, j, by omega, by omega, Fin.ext (by omega)⟩
      | none =>
        have hafter := findMatchFirst_none p f (i + 1) (m + 2 - i) h2
        let skip : Nat → Nat := fun k => cond (Nat.blt k i) k (k + 1)
        let g : Nat → Fin (m + 1) := fun k =>
          ⟨(f (skip k)).val % (m + 1), Nat.mod_lt _ (Nat.zero_lt_succ m)⟩
        obtain ⟨a, b, hab, hbm, heq⟩ := fin_pigeonhole_repeat_succ m g
        have hskip_lt : ∀ k : Nat, k ≤ m + 1 → (f (skip k)).val < m + 1 := by
          intro k hk
          dsimp [skip]
          cases hltb : Nat.blt k i
          · simp only [cond_false]
            have hge : i ≤ k := Nat.le_of_not_lt (fun hklt => by
              have : Nat.blt k i = true := Nat.blt_eq.mpr hklt
              rw [this] at hltb; cases hltb)
            have hfalse := hafter (k + 1) (by omega) (by omega)
            have hflt := (f (k + 1)).isLt
            have hne : (f (k + 1)).val ≠ m + 1 := by
              intro hveq
              have hp1 : p (f (k + 1)) = true := by
                change Nat.beq (f (k + 1)).val (m + 1) = true
                rw [hveq, Nat.beq_refl]
              rw [hp1] at hfalse; cases hfalse
            omega
          · simp only [cond_true]
            have hki : k < i := Nat.blt_eq.mp hltb
            have hfalse := hbefore k (Nat.zero_le _) hki
            have hflt := (f k).isLt
            have hne : (f k).val ≠ m + 1 := by
              intro hveq
              have hp1 : p (f k) = true := by
                change Nat.beq (f k).val (m + 1) = true
                rw [hveq, Nat.beq_refl]
              rw [hp1] at hfalse; cases hfalse
            omega
        have hfa := hskip_lt a (by omega)
        have hfb := hskip_lt b (by omega)
        have hga : (g a).val = (f (skip a)).val := Nat.mod_eq_of_lt hfa
        have hgb : (g b).val = (f (skip b)).val := Nat.mod_eq_of_lt hfb
        have hval : (f (skip a)).val = (f (skip b)).val := by
          rw [← hga, ← hgb]
          exact congrArg Fin.val heq
        have hsab : skip a < skip b ∧ skip b ≤ m + 2 := by
          dsimp [skip]
          cases ha_lt : Nat.blt a i <;> cases hb_lt : Nat.blt b i
          · simp only [cond_false]; exact ⟨by omega, by omega⟩
          · simp only [cond_false, cond_true]
            have ha_ge : i ≤ a := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at ha_lt; cases ha_lt)
            have hb_lt' : b < i := Nat.blt_eq.mp hb_lt
            omega
          · simp only [cond_true, cond_false]; exact ⟨by omega, by omega⟩
          · simp only [cond_true]; exact ⟨hab, by omega⟩
        exact ⟨skip a, skip b, hsab.1, hsab.2, Fin.ext hval⟩

theorem fin_pigeonhole_repeat {n : Nat} (f : Nat → Fin n) :
    ∃ i j : Nat, i < j ∧ j ≤ n ∧ f i = f j := by
  cases n with
  | zero => exact Fin.elim0 (f 0)
  | succ m => exact fin_pigeonhole_repeat_succ m f

private theorem fsRun_add {g : FSGen} (a b : Nat) (s : Fin g.states) :
    fsRun (a + b) s = fsRun b (fsRun a s) := by
  induction a generalizing s with
  | zero => simp [fsRun]
  | succ a ih =>
    have hadd : (a + 1) + b = (a + b) + 1 := by omega
    rw [hadd, fsRun, fsRun, ih]

private theorem pair_fin_lt (a A b B : Nat) (ha : a < A) (hb : b < B) :
    a * B + b < A * B := by
  have hle : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
  have h1 : a * B + B = (a + 1) * B := by rw [Nat.succ_mul]
  omega

private theorem pair_fin_inj (a1 a2 b1 b2 B : Nat)
    (hb1 : b1 < B) (hb2 : b2 < B)
    (heq : a1 * B + b1 = a2 * B + b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hlt1 : a1 < a2 → False := fun h => by
    have hmul : (a1 + 1) * B ≤ a2 * B := Nat.mul_le_mul_right B h
    have hsucc : a1 * B + B = (a1 + 1) * B := by rw [Nat.succ_mul]
    omega
  have hlt2 : a2 < a1 → False := fun h => by
    have hmul : (a2 + 1) * B ≤ a1 * B := Nat.mul_le_mul_right B h
    have hsucc : a2 * B + B = (a2 + 1) * B := by rw [Nat.succ_mul]
    omega
  have haeq : a1 = a2 := by
    cases Nat.lt_or_ge a1 a2 with
    | inl h => exact False.elim (hlt1 h)
    | inr h =>
      cases Nat.lt_or_ge a2 a1 with
      | inl h' => exact False.elim (hlt2 h')
      | inr h' => omega
  exact ⟨haeq, by subst haeq; omega⟩

/-- Rank 22 completeness: if `findGeneratorMismatch` finds no difference across all `g1.states * g2.states`
steps, then `fsEmit g1 k = fsEmit g2 k` for every `k : Nat` (by product-state pigeonhole repeat). -/
theorem fsGen_product_scan_complete (g1 g2 : FSGen)
    (hnone : findGeneratorMismatch g1 g2 (g1.states * g2.states) = none) :
    ∀ k : Nat, fsEmit g1 k = fsEmit g2 k := by
  intro k
  let N : Nat := g1.states * g2.states
  let prodState : Nat → Fin N := fun t =>
    let s1 := fsRun t g1.init
    let s2 := fsRun t g2.init
    ⟨s1.val * g2.states + s2.val, pair_fin_lt s1.val g1.states s2.val g2.states s1.isLt s2.isLt⟩
  refine Nat.strongRecOn k ?_
  intro n ih
  cases Nat.lt_or_ge n N with
  | inl hlt => exact findGeneratorMismatch_none_spec g1 g2 N hnone n hlt
  | inr hge =>
    obtain ⟨i, j, hij, hjN, heq⟩ := fin_pigeonhole_repeat prodState
    have hval := congrArg Fin.val heq
    dsimp [prodState] at hval
    have ⟨hs1_val, hs2_val⟩ := pair_fin_inj
      (fsRun i g1.init).val (fsRun j g1.init).val
      (fsRun i g2.init).val (fsRun j g2.init).val g2.states
      (fsRun i g2.init).isLt (fsRun j g2.init).isLt hval
    have hs1 : fsRun i g1.init = fsRun j g1.init := Fin.ext hs1_val
    have hs2 : fsRun i g2.init = fsRun j g2.init := Fin.ext hs2_val
    have hlt_prev : i + (n - j) < n := by omega
    have hdecomp : j + (n - j) = n := by omega
    have hr1 : fsRun n g1.init = fsRun (i + (n - j)) g1.init := by
      calc fsRun n g1.init
          = fsRun (j + (n - j)) g1.init := congrArg (fun x => fsRun x g1.init) hdecomp.symm
        _ = fsRun (n - j) (fsRun j g1.init) := fsRun_add j (n - j) g1.init
        _ = fsRun (n - j) (fsRun i g1.init) := congrArg (fsRun (n - j)) hs1.symm
        _ = fsRun (i + (n - j)) g1.init := (fsRun_add i (n - j) g1.init).symm
    have hr2 : fsRun n g2.init = fsRun (i + (n - j)) g2.init := by
      calc fsRun n g2.init
          = fsRun (j + (n - j)) g2.init := congrArg (fun x => fsRun x g2.init) hdecomp.symm
        _ = fsRun (n - j) (fsRun j g2.init) := fsRun_add j (n - j) g2.init
        _ = fsRun (n - j) (fsRun i g2.init) := congrArg (fsRun (n - j)) hs2.symm
        _ = fsRun (i + (n - j)) g2.init := (fsRun_add i (n - j) g2.init).symm
    have ihprev := ih (i + (n - j)) hlt_prev
    unfold fsEmit at ihprev ⊢
    rw [hr1, hr2]
    exact ihprev

/-- Rank 27: Dyadic threads (`Nat → Bool`) and terminating finite-transcript query trees. -/
abbrev Thread := Nat → Bool

inductive QueryTree (S : Type) where
  | leaf (val : S) : QueryTree S
  | node (idx : Nat) (next : Bool → QueryTree S) : QueryTree S

def evalQ {S : Type} : QueryTree S → Thread → S
  | QueryTree.leaf v, _ => v
  | QueryTree.node idx f, t => evalQ (f (t idx)) t

def queriedIndices {S : Type} : QueryTree S → Thread → List Nat
  | QueryTree.leaf _, _ => []
  | QueryTree.node idx f, t => idx :: queriedIndices (f (t idx)) t

theorem evalQ_depends_only_on_queried {S : Type} (q : QueryTree S) (t1 t2 : Thread)
    (hagree : ∀ i ∈ queriedIndices q t1, t1 i = t2 i) :
    evalQ q t1 = evalQ q t2 := by
  induction q with
  | leaf v => rfl
  | node idx f ih =>
    have hidx : t1 idx = t2 idx := hagree idx (List.Mem.head _)
    unfold evalQ
    rw [← hidx]
    exact ih (t1 idx) (fun i hi => hagree i (List.Mem.tail idx hi))

def maxNatList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxNatList xs)

private theorem le_maxNatList {x : Nat} {L : List Nat} (hm : x ∈ L) :
    x ≤ maxNatList L := by
  induction L with
  | nil => cases hm
  | cons hd tl ih =>
    cases hm with
    | head => exact Nat.le_max_left x (maxNatList tl)
    | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_max_right hd (maxNatList tl))

def twinThread {S : Type} (q : QueryTree S) (t : Thread) : Thread :=
  fun i => cond (Nat.beq i (maxNatList (queriedIndices q t) + 1)) (!(t i)) (t i)

theorem evalQ_twinThread_eq {S : Type} (q : QueryTree S) (t : Thread) :
    evalQ q (twinThread q t) = evalQ q t := by
  symm
  apply evalQ_depends_only_on_queried
  intro i hi
  have hle : i ≤ maxNatList (queriedIndices q t) := le_maxNatList hi
  have hne : Nat.beq i (maxNatList (queriedIndices q t) + 1) = false := by
    cases h : Nat.beq i (maxNatList (queriedIndices q t) + 1)
    · rfl
    · have heq : i = maxNatList (queriedIndices q t) + 1 := Nat.eq_of_beq_eq_true h
      omega
  dsimp [twinThread]
  rw [hne]
  rfl

theorem twinThread_ne {S : Type} (q : QueryTree S) (t : Thread) :
    twinThread q t ≠ t := by
  intro heq
  let bad := maxNatList (queriedIndices q t) + 1
  have hbad : twinThread q t bad = t bad := congrArg (fun f => f bad) heq
  change cond (Nat.beq bad bad) (!(t bad)) (t bad) = t bad at hbad
  rw [Nat.beq_refl bad] at hbad
  exact bool_not_eq_self (t bad) hbad

/-- Rank 27 negative theorem: No terminating finite-transcript procedure can realize all threads
without retaining thread access (zero `Classical.choice`). -/
theorem no_finite_transcript_realizer {S : Type}
    (Realizes : S → Thread → Prop)
    (hfaithful : ∀ s t1 t2, Realizes s t1 → Realizes s t2 → t1 = t2) :
    ¬ ∃ q : QueryTree S, ∀ t : Thread, Realizes (evalQ q t) t := by
  rintro ⟨q, hq⟩
  let t0 : Thread := fun _ => false
  let t1 : Thread := twinThread q t0
  have h0 : Realizes (evalQ q t0) t0 := hq t0
  have h1 : Realizes (evalQ q t1) t1 := hq t1
  rw [evalQ_twinThread_eq q t0] at h1
  exact (twinThread_ne q t0).symm (hfaithful (evalQ q t0) t0 t1 h0 h1)

/-- Bounded finite-state iteration on `Fin n` necessarily repeats within `n` steps (zero `Classical.choice`). -/
def natIter {α : Type} (step : α → α) (x : α) : Nat → α
  | 0 => x
  | k + 1 => natIter step (step x) k

theorem finite_state_iter_repeats {n : Nat} (step : Fin n → Fin n) (s₀ : Fin n) :
    ∃ i j : Nat, i < j ∧ j ≤ n ∧ natIter step s₀ i = natIter step s₀ j :=
  fin_pigeonhole_repeat (natIter step s₀)

private theorem natIter_succ (k a : Nat) : natIter (· + 1) a k = a + k := by
  induction k generalizing a with
  | zero => simp [natIter]
  | succ k ih =>
    unfold natIter
    rw [ih (a + 1)]
    omega

/-- Unbounded `Nat` counter `· + 1` from `0` never repeats across distinct step indices. -/
theorem unbounded_counter_no_repeat :
    ∀ i j : Nat, i < j → natIter (· + 1) 0 i ≠ natIter (· + 1) 0 j := by
  intro i j hij heq
  rw [natIter_succ, natIter_succ] at heq
  omega

/-! ## Pillar 4: `CommAddMonoid` Pushforward, Regrouping Countermodel, and Upgraded `ClassicalComputationTerms` -/

def ZeroSumFree {M : Type} (zero : M) (add : M → M → M) : Prop :=
  ∀ x y : M, add x y = zero → x = zero ∧ y = zero

def FaithfulSupportHom {M : Type} (zero : M) (add : M → M → M) (supp : M → Bool) : Prop :=
  (∀ x : M, supp x = false ↔ x = zero) ∧
  (∀ x y : M, supp (add x y) = (supp x || supp y))

theorem faithful_support_iff_zero_sum_free {M : Type} [DecidableEq M]
    (zero : M) (add : M → M → M) (hzz : add zero zero = zero) :
    (∃ supp : M → Bool, FaithfulSupportHom zero add supp) ↔ ZeroSumFree zero add := by
  constructor
  · rintro ⟨supp, hfalse, hadd⟩ x y hxy
    have hs : (supp x || supp y) = false := by
      rw [← hadd, hxy]
      exact (hfalse zero).mpr rfl
    cases hx : supp x with
    | true => rw [hx] at hs; cases hs
    | false =>
      cases hy : supp y with
      | true => rw [hx, hy] at hs; cases hs
      | false =>
        exact ⟨(hfalse x).mp hx, (hfalse y).mp hy⟩
  · intro hzsf
    let supp : M → Bool := fun x => !(x == zero)
    refine ⟨supp, ?_, ?_⟩
    · intro x
      constructor
      · intro h
        have hbeq : (x == zero) = true := by
          cases hc : (x == zero)
          · simp [supp, hc] at h
          · rfl
        exact eq_of_beq hbeq
      · intro rfl
        simp [supp]
    · intro x y
      cases hsum : (add x y == zero)
      · have hne : add x y ≠ zero := by intro heq; rw [heq] at hsum; simp at hsum
        have hnotboth : ¬ (x = zero ∧ y = zero) := by
          rintro ⟨rfl, rfl⟩
          exact hne hzz
        cases hx : (x == zero) <;> cases hy : (y == zero)
        · simp [supp, hsum, hx, hy]
        · simp [supp, hsum, hx, hy]
        · simp [supp, hsum, hx, hy]
        · exact False.elim (hnotboth ⟨eq_of_beq hx, eq_of_beq hy⟩)
      · have heq : add x y = zero := eq_of_beq hsum
        obtain ⟨rfl, rfl⟩ := hzsf x y heq
        simp [supp, hsum]

/-- Commutative additive monoid carrier for order-independent finite boundary aggregation
(matching `OmegaCodex.Computation.BoundaryProjectionBridge.CommAddMonoid`). -/
structure CommAddMonoid (S : Type) where
  zero : S
  add : S → S → S
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

/-- Finite monoid fold over a list. -/
def finSum {α S : Type} (M : CommAddMonoid S) : List α → (α → S) → S
  | [], _ => M.zero
  | x :: xs, f => M.add (f x) (finSum M xs f)

/-- Finite boundary projection `(q_* w)(b) = ∑_{e ∈ carrier, q e = b} w e`. -/
def pushforward {E B S : Type} [DecidableEq B] (M : CommAddMonoid S)
    (carrier : List E) (q : E → B) (w : E → S) (b : B) : S :=
  finSum M (carrier.filter fun e => decide (q e = b)) w

theorem finSum_zero {α S : Type} (M : CommAddMonoid S) :
    ∀ (xs : List α), finSum M xs (fun _ => M.zero) = M.zero
  | [] => rfl
  | _ :: rest => by simp only [finSum, M.zero_add, finSum_zero M rest]

theorem finSum_congr {α S : Type} (M : CommAddMonoid S) :
    ∀ (xs : List α) {f g : α → S}, (∀ x ∈ xs, f x = g x) → finSum M xs f = finSum M xs g
  | [], _, _, _ => rfl
  | x :: rest, _, _, h => by
    simp only [finSum]
    rw [h x (List.mem_cons_self ..),
        finSum_congr M rest (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem finSum_point_indicator {B S : Type} [DecidableEq B] (M : CommAddMonoid S)
    (b₀ : B) (val : S) :
    ∀ {bs : List B}, bs.Nodup → b₀ ∈ bs →
      finSum M bs (fun b => if b = b₀ then val else M.zero) = val := by
  intro bs hnd hmem
  induction bs with
  | nil => exact nomatch hmem
  | cons b rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [finSum]
    by_cases hb : b = b₀
    · subst hb
      rw [if_pos rfl]
      have hrest0 : finSum M rest (fun y => if y = b then val else M.zero) = M.zero := by
        rw [finSum_congr M rest (g := fun _ => M.zero)]
        · exact finSum_zero M rest
        · intro y hy
          have hne : y ≠ b := fun h => hnd.1 (h ▸ hy)
          rw [if_neg hne]
      rw [hrest0, M.add_zero]
    · rw [if_neg hb, M.zero_add]
      have hr : b₀ ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hb
        · exact hr
      exact ih hnd.2 hr

private theorem filter_cons_eq {α : Type} (p : α → Bool) (x : α) (xs : List α) :
    (x :: xs).filter p = if p x then x :: xs.filter p else xs.filter p := by
  cases hp : p x <;> simp [List.filter, hp]

private theorem nodup_filter_pred {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xr, hnd => by
    rw [List.nodup_cons] at hnd
    rw [filter_cons_eq]
    cases p x with
    | false => exact nodup_filter_pred p hnd.2
    | true =>
      simp only [ite_true, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter_pred p hnd.2⟩

/-- Functorial regrouping law `(f ∘ q)_* w = f_* (q_* w)` for commutative additive monoids `M`. -/
theorem pushforward_comp {E B C S : Type} [DecidableEq B] [DecidableEq C]
    (M : CommAddMonoid S) (carrier : List E) (bs : List B)
    (hbs_nd : bs.Nodup) (q : E → B) (hq_mem : ∀ e ∈ carrier, q e ∈ bs)
    (f : B → C) (w : E → S) (c : C) :
    pushforward M carrier (fun e => f (q e)) w c =
      pushforward M bs f (pushforward M carrier q w) c := by
  unfold pushforward
  induction carrier with
  | nil =>
    have hnil : ([] : List E).filter (fun e => decide (f (q e) = c)) = [] := rfl
    have hnil_b : ∀ b : B, ([] : List E).filter (fun e => decide (q e = b)) = [] := fun _ => rfl
    rw [hnil, finSum_congr M (bs.filter fun e => decide (f e = c))
      (g := fun _ => M.zero) (fun b _ => by rw [hnil_b b]; rfl), finSum_zero M]
    rfl
  | cons e rest ih =>
    have hrest_mem : ∀ e' ∈ rest, q e' ∈ bs :=
      fun e' he' => hq_mem e' (List.mem_cons_of_mem _ he')
    have hih := ih hrest_mem
    have he_bs : q e ∈ bs := hq_mem e (List.mem_cons_self ..)
    have hadd_sum : ∀ (xs : List B) (g₁ g₂ : B → S),
        finSum M xs (fun b => M.add (g₁ b) (g₂ b)) =
          M.add (finSum M xs g₁) (finSum M xs g₂) := by
      intro xs g₁ g₂
      induction xs with
      | nil => simp only [finSum, M.add_zero]
      | cons x xr ihx =>
        simp only [finSum, ihx]
        calc
          M.add (M.add (g₁ x) (g₂ x)) (M.add (finSum M xr g₁) (finSum M xr g₂))
            = M.add (g₁ x) (M.add (g₂ x) (M.add (finSum M xr g₁) (finSum M xr g₂))) := by
                rw [M.add_assoc (g₁ x)]
          _ = M.add (g₁ x) (M.add (M.add (g₂ x) (finSum M xr g₁)) (finSum M xr g₂)) := by
                rw [← M.add_assoc (g₂ x)]
          _ = M.add (g₁ x) (M.add (M.add (finSum M xr g₁) (g₂ x)) (finSum M xr g₂)) := by
                rw [M.add_comm (g₂ x) (finSum M xr g₁)]
          _ = M.add (g₁ x) (M.add (finSum M xr g₁) (M.add (g₂ x) (finSum M xr g₂))) := by
                rw [M.add_assoc (finSum M xr g₁)]
          _ = M.add (M.add (g₁ x) (finSum M xr g₁)) (M.add (g₂ x) (finSum M xr g₂)) := by
                rw [← M.add_assoc (g₁ x)]
    have hsplit_rhs : ∀ b : B,
        finSum M ((e :: rest).filter fun x => decide (q x = b)) w =
          M.add (if b = q e then w e else M.zero)
                (finSum M (rest.filter fun x => decide (q x = b)) w) := by
      intro b
      rw [filter_cons_eq]
      by_cases hqb : q e = b
      · simp only [decide_eq_true hqb, ite_true]
        rw [if_pos hqb.symm]; rfl
      · simp only [decide_eq_false hqb, Bool.false_eq_true, ite_false]
        rw [if_neg (fun h => hqb h.symm), M.zero_add]
    have hrhs_congr := finSum_congr M (bs.filter fun b => decide (f b = c))
      (fun b _ => hsplit_rhs b)
    rw [hrhs_congr, hadd_sum, ← hih]
    have hbsF_nd : (bs.filter fun b => decide (f b = c)).Nodup :=
      nodup_filter_pred _ hbs_nd
    rw [filter_cons_eq]
    by_cases hfc : f (q e) = c
    · simp only [decide_eq_true hfc, ite_true]
      dsimp only [finSum]
      have hmemF : q e ∈ bs.filter (fun b => decide (f b = c)) :=
        List.mem_filter.mpr ⟨he_bs, decide_eq_true hfc⟩
      rw [finSum_point_indicator M (q e) (w e) hbsF_nd hmemF]
    · simp only [decide_eq_false hfc, Bool.false_eq_true, ite_false]
      have h0 : finSum M (bs.filter fun b => decide (f b = c))
          (fun b => if b = q e then w e else M.zero) = M.zero := by
        rw [finSum_congr M _ (g := fun _ => M.zero)]
        · exact finSum_zero M _
        · intro b hb
          have hfb : f b = c := of_decide_eq_true (List.mem_filter.mp hb).2
          have hne : b ≠ q e := fun h => hfc (h ▸ hfb)
          rw [if_neg hne]
      rw [h0, M.zero_add]

theorem pushforward_hom {E B S₁ S₂ : Type} [DecidableEq B]
    (M₁ : CommAddMonoid S₁) (M₂ : CommAddMonoid S₂)
    (φ : S₁ → S₂) (hzero : φ M₁.zero = M₂.zero)
    (hadd : ∀ x y, φ (M₁.add x y) = M₂.add (φ x) (φ y))
    (carrier : List E) (q : E → B) (w : E → S₁) (b : B) :
    φ (pushforward M₁ carrier q w b) = pushforward M₂ carrier q (fun e => φ (w e)) b := by
  unfold pushforward
  have hsum : ∀ xs : List E, φ (finSum M₁ xs w) = finSum M₂ xs (fun e => φ (w e)) := by
    intro xs
    induction xs with
    | nil => exact hzero
    | cons x xr ih => simp only [finSum, hadd, ih]
  exact hsum _

def boolOrMonoid : CommAddMonoid Bool where
  zero := false
  add := (· || ·)
  add_zero x := by cases x <;> rfl
  zero_add x := by cases x <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

def natAddMonoid : CommAddMonoid Nat where
  zero := 0
  add := (· + ·)
  add_zero := Nat.add_zero
  zero_add := Nat.zero_add
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc

def intAddMonoid : CommAddMonoid Int where
  zero := 0
  add := (· + ·)
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc

def natPairMonoid : CommAddMonoid (Nat × Nat) where
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  add_zero a := by cases a; simp
  zero_add a := by cases a; simp
  add_comm a b := by cases a; cases b; exact Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _)
  add_assoc a b c := by cases a; cases b; cases c; exact Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)

def tropMin : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (Nat.min a b)

def tropMinMonoid : CommAddMonoid (Option Nat) where
  zero := none
  add := tropMin
  add_zero x := by cases x <;> rfl
  zero_add x := by cases x <;> rfl
  add_comm x y := by
    cases x <;> cases y <;> simp [tropMin]
    exact Nat.min_comm _ _
  add_assoc x y z := by
    cases x <;> cases y <;> cases z <;> simp [tropMin, Nat.min_assoc]

def giAdd (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)

def giAddMonoid : CommAddMonoid (Int × Int) where
  zero := (0, 0)
  add := giAdd
  add_zero a := by cases a; simp [giAdd]
  zero_add a := by cases a; simp [giAdd]
  add_comm a b := by cases a; cases b; simp [giAdd]; exact ⟨Int.add_comm _ _, Int.add_comm _ _⟩
  add_assoc a b c := by cases a; cases b; cases c; simp [giAdd]; exact ⟨Int.add_assoc _ _ _, Int.add_assoc _ _ _⟩

/-- Full finite-carrier pushforward support theorem on a `CommAddMonoid S`:
`supp ((q_* w)(b)) = (q_* (supp ∘ w))(b)` over arbitrary finite lists iff `ZeroSumFree`. -/
theorem pushforward_comm_monoid_support_iff_zero_sum_free {S : Type} [DecidableEq S]
    (M : CommAddMonoid S) :
    (∃ supp : S → Bool,
        (∀ x, supp x = false ↔ x = M.zero) ∧
        (∀ {E B : Type} [DecidableEq B] (carrier : List E) (q : E → B) (w : E → S) (b : B),
          supp (pushforward M carrier q w b) =
            pushforward boolOrMonoid carrier q (fun e => supp (w e)) b)) ↔
      ZeroSumFree M.zero M.add := by
  constructor
  · rintro ⟨supp, hfalse, hpf⟩ x y hxy
    let q : Bool → Unit := fun _ => ()
    let w : Bool → S := fun b => cond b y x
    have hs := @hpf Bool Unit inferInstance [false, true] q w ()
    have hsum : pushforward M [false, true] q w () = M.add x y := by
      change finSum M [false, true] w = M.add x y
      simp only [finSum, w, cond_false, cond_true, M.add_zero]
    have hbool : pushforward boolOrMonoid [false, true] q (fun e => supp (w e)) () =
        (supp x || supp y) := by
      change finSum boolOrMonoid [false, true] (fun e => supp (w e)) = (supp x || supp y)
      simp only [finSum, boolOrMonoid, w, cond_false, cond_true, Bool.or_false]
    rw [hsum, hbool, hxy, (hfalse M.zero).mpr rfl] at hs
    symm at hs
    cases hx : supp x with
    | true => rw [hx] at hs; cases hs
    | false =>
      cases hy : supp y with
      | true => rw [hx, hy] at hs; cases hs
      | false => exact ⟨(hfalse x).mp hx, (hfalse y).mp hy⟩
  · intro hzsf
    obtain ⟨supp, hfalse, hadd⟩ := (faithful_support_iff_zero_sum_free M.zero M.add (M.add_zero M.zero)).mpr hzsf
    refine ⟨supp, hfalse, ?_⟩
    intro E B _ carrier q w b
    exact pushforward_hom M boolOrMonoid supp ((hfalse M.zero).mpr rfl) hadd carrier q w b

def fibrePushforward2 {M : Type} (add : M → M → M) (w : Bool → M) : M :=
  add (w false) (w true)

theorem pushforward_support_iff_zero_sum_free {M : Type} [DecidableEq M]
    (zero : M) (add : M → M → M) (hzz : add zero zero = zero) :
    (∃ supp : M → Bool,
        (∀ x, supp x = false ↔ x = zero) ∧
        (∀ w : Bool → M, supp (fibrePushforward2 add w) = (supp (w false) || supp (w true)))) ↔
      ZeroSumFree zero add := by
  constructor
  · rintro ⟨supp, hfalse, hpf⟩ x y hxy
    let w : Bool → M := fun b => if b then y else x
    have hs := hpf w
    have hsum : fibrePushforward2 add w = zero := by
      simpa [fibrePushforward2, w] using hxy
    rw [hsum, (hfalse zero).mpr rfl] at hs
    symm at hs
    cases hx : supp (w false) with
    | true => rw [hx] at hs; cases hs
    | false =>
      cases hy : supp (w true) with
      | true => rw [hx, hy] at hs; cases hs
      | false =>
        exact ⟨(hfalse x).mp (by simpa [w] using hx), (hfalse y).mp (by simpa [w] using hy)⟩
  · intro hzsf
    obtain ⟨supp, hfalse, hadd⟩ := (faithful_support_iff_zero_sum_free zero add hzz).mpr hzsf
    refine ⟨supp, hfalse, ?_⟩
    intro w
    exact hadd (w false) (w true)

theorem bool_or_zero_sum_free : ZeroSumFree false (· || ·) := by
  intro x y h; cases x <;> cases y <;> simp_all

theorem nat_add_zero_sum_free : ZeroSumFree (0 : Nat) (· + ·) := by
  intro x y h
  exact Nat.add_eq_zero_iff.mp h

theorem natPair_zero_sum_free : ZeroSumFree natPairMonoid.zero natPairMonoid.add := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  simp only [natPairMonoid, Prod.mk.injEq] at h
  have ha := Nat.add_eq_zero_iff.mp h.1
  have hb := Nat.add_eq_zero_iff.mp h.2
  exact ⟨Prod.ext ha.1 hb.1, Prod.ext ha.2 hb.2⟩

theorem tropMin_zero_sum_free : ZeroSumFree none tropMin := by
  intro x y h
  cases x <;> cases y <;> simp [tropMin] at h ⊢

theorem int_add_not_zero_sum_free : ¬ ZeroSumFree (0 : Int) (· + ·) := by
  intro h
  have := h 1 (-1) (by decide)
  cases this.1

theorem xor_not_zero_sum_free : ¬ ZeroSumFree false Bool.xor := by
  intro h
  have := h true true rfl
  cases this.1

theorem gi_not_zero_sum_free : ¬ ZeroSumFree (0, 0) giAdd := by
  intro h
  have := h (1, 0) (-1, 0) (by decide)
  cases this.1

/-- Non-associative 3-element countermodel showing `ZeroSumFree` + commutativity + identity
without associativity allows regrouping of three contributions to change the aggregate. -/
def nonAssoc3Add (a b : Fin 3) : Fin 3 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => ⟨2, by decide⟩
  | _, _ => ⟨1, by decide⟩

theorem nonAssoc3_zero_comm_zsf_but_not_assoc :
    (∀ x : Fin 3, nonAssoc3Add x ⟨0, by decide⟩ = x ∧ nonAssoc3Add ⟨0, by decide⟩ x = x) ∧
    (∀ x y : Fin 3, nonAssoc3Add x y = nonAssoc3Add y x) ∧
    ZeroSumFree (⟨0, by decide⟩ : Fin 3) nonAssoc3Add ∧
    nonAssoc3Add (nonAssoc3Add ⟨1, by decide⟩ ⟨1, by decide⟩) ⟨2, by decide⟩ ≠
      nonAssoc3Add ⟨1, by decide⟩ (nonAssoc3Add ⟨1, by decide⟩ ⟨2, by decide⟩) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · decide
  · decide
  · intro x y h
    rcases x with ⟨xv, hx⟩
    rcases y with ⟨yv, hy⟩
    match xv, yv with
    | 0, 0 => exact ⟨rfl, rfl⟩
    | 0, 1 => cases h
    | 0, 2 => cases h
    | 1, 0 => cases h
    | 1, 1 => cases h
    | 1, 2 => cases h
    | 2, 0 => cases h
    | 2, 1 => cases h
    | 2, 2 => cases h
    | n + 3, _ => omega
    | _, n + 3 => omega

/-- Cancellation in `Int` vs postponed readout `r(p, n) = p - n` over zero-sum-free `Nat × Nat`. -/
def diffReadout (pn : Nat × Nat) : Int := (pn.1 : Int) - (pn.2 : Int)

theorem z_vs_natPair_readout_shift :
    (1 : Int) + (-1 : Int) = 0 ∧
    natPairMonoid.add (1, 0) (0, 1) = (1, 1) ∧
    natPairMonoid.add (1, 0) (0, 1) ≠ natPairMonoid.zero ∧
    diffReadout (natPairMonoid.add (1, 0) (0, 1)) = 0 ∧
    ZeroSumFree natPairMonoid.zero natPairMonoid.add := by
  exact ⟨by decide, rfl, by decide, by decide, natPair_zero_sum_free⟩

/-- Composition connecting `Swap2` `"1212"` schedules -> causal class -> endpoint via `pushforward_comp`. -/
theorem swap1212_schedule_vs_class_pushforward :
    let schedules : List (List Nat) := [[0, 2], [2, 0]]
    let qClass : List Nat → Unit := fun _ => ()
    let qEnd : Unit → Option (List Sym) := fun _ => replayMoves [one, two, one, two] [0, 2]
    let target : Option (List Sym) := some [two, one, two, one]
    pushforward natAddMonoid schedules (fun s => qEnd (qClass s)) (fun _ => 1) target = 2 ∧
    pushforward natAddMonoid [()] qEnd (pushforward natAddMonoid schedules qClass (fun _ => 1)) target = 2 ∧
    pushforward natAddMonoid schedules (fun s => qEnd (qClass s)) (fun _ => 1) target =
      pushforward natAddMonoid [()] qEnd (pushforward natAddMonoid schedules qClass (fun _ => 1)) target ∧
    InterchangeEqv [0, 2] [2, 0] := by
  refine ⟨rfl, rfl, ?_, diamond_1212_witness.2.2.2⟩
  exact pushforward_comp natAddMonoid [[0, 2], [2, 0]] [()]
    (by decide) (fun _ => ()) (fun _ _ => by simp) (fun _ => replayMoves [one, two, one, two] [0, 2])
    (fun _ => 1) (some [two, one, two, one])

/-- 4-slot `ClassicalComputationTerms` equipped with full `CommAddMonoid M` and finite-carrier
pushforward / regrouping semantics. -/
structure ClassicalComputationTerms (X M : Type) where
  partner : X → X
  anchor : X
  partner_inv : ∀ x, partner (partner x) = x
  partner_free : ∀ x, partner x ≠ x
  orbit_covers : OrbitCovers X anchor partner
  stepCostPositive : Nat
  cost_pos : 0 < stepCostPositive
  monoid : CommAddMonoid M
  zero_sum_free : ZeroSumFree monoid.zero monoid.add
  endpointQuotient : Bool

theorem classical_computation_terms_soundness {X M : Type} [DecidableEq M]
    (T : ClassicalComputationTerms X M) :
    (∃ b : X, b ≠ T.anchor ∧ ∀ x : X, x = T.anchor ∨ x = b) ∧
    (∃ supp : M → Bool,
      (∀ m, supp m = false ↔ m = T.monoid.zero) ∧
      (∀ {E B : Type} [DecidableEq B] (carrier : List E) (q : E → B) (w : E → M) (b : B),
        supp (pushforward T.monoid carrier q w b) =
          pushforward boolOrMonoid carrier q (fun e => supp (w e)) b)) ∧
    (∀ {E B C : Type} [DecidableEq B] [DecidableEq C]
      (carrier : List E) (bs : List B) (_hbs_nd : bs.Nodup)
      (q : E → B) (_hq_mem : ∀ e ∈ carrier, q e ∈ bs)
      (f : B → C) (w : E → M) (c : C),
      pushforward T.monoid carrier (fun e => f (q e)) w c =
        pushforward T.monoid bs f (pushforward T.monoid carrier q w) c) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (orbit_covers_iff_two_point_readings T.partner T.partner_free T.anchor).mp T.orbit_covers
  · exact (pushforward_comm_monoid_support_iff_zero_sum_free T.monoid).mpr T.zero_sum_free
  · intro E B C _ _ carrier bs hbs_nd q hq_mem f w c
    exact pushforward_comp T.monoid carrier bs hbs_nd q hq_mem f w c

def canonicalNatBoolTerms : ClassicalComputationTerms Bool Nat :=
  { partner := Bool.not
    anchor := false
    partner_inv := Bool.not_not
    partner_free := fun b => by cases b <;> decide
    orbit_covers := fun b => by cases b <;> decide
    stepCostPositive := 1
    cost_pos := by decide
    monoid := natAddMonoid
    zero_sum_free := nat_add_zero_sum_free
    endpointQuotient := false }

theorem canonicalNatBoolTerms_check :
    (∃ b : Bool, b ≠ false ∧ ∀ x : Bool, x = false ∨ x = b) ∧
    (∃ supp : Nat → Bool,
      (∀ m, supp m = false ↔ m = 0) ∧
      (∀ {E B : Type} [DecidableEq B] (carrier : List E) (q : E → B) (w : E → Nat) (b : B),
        supp (pushforward natAddMonoid carrier q w b) =
          pushforward boolOrMonoid carrier q (fun e => supp (w e)) b)) := by
  have hs := classical_computation_terms_soundness canonicalNatBoolTerms
  exact ⟨hs.1, hs.2.1⟩

/-! ## Axiom Audit Section -/

#print axioms orbitWalk_parity
#print axioms orbit_covers_iff_two_point_readings
#print axioms decodeCarrierBool_encode
#print axioms encodeCarrierBool_decode
#print axioms operational_carrier_equiv_bool
#print axioms fin4TwoCycle_inv
#print axioms fin4TwoCycle_free
#print axioms fin4TwoCycle_orbit_unreached
#print axioms checkChartColoring_sound
#print axioms checkOddParityChain_refutes_coloring
#print axioms opposite_mismatch_refutes_descended_partner
#print axioms triangleFam_no_coloring
#print axioms triangleFam_no_descended_partner
#print axioms squareCompetingFam_two_colorable
#print axioms squareCompetingFam_no_descended_partner
#print axioms isolatedChartFam_positive
#print axioms applySwap_decreases_invCount
#print axioms disjoint_swaps_commute
#print axioms diamond_1212_witness
#print axioms normalize_examples
#print axioms wireFlipParity_pair_cancel
#print axioms canonSupport_preserves_action
#print axioms everywhereFlip_not_finite_wire
#print axioms findGeneratorMismatch_some_spec
#print axioms findGeneratorMismatch_none_spec
#print axioms rank22_prefix_divergence_witness
#print axioms fin_pigeonhole_repeat_succ
#print axioms fin_pigeonhole_repeat
#print axioms fsGen_product_scan_complete
#print axioms evalQ_depends_only_on_queried
#print axioms evalQ_twinThread_eq
#print axioms twinThread_ne
#print axioms no_finite_transcript_realizer
#print axioms finite_state_iter_repeats
#print axioms unbounded_counter_no_repeat
#print axioms faithful_support_iff_zero_sum_free
#print axioms finSum_zero
#print axioms finSum_congr
#print axioms pushforward_comp
#print axioms pushforward_hom
#print axioms pushforward_comm_monoid_support_iff_zero_sum_free
#print axioms pushforward_support_iff_zero_sum_free
#print axioms bool_or_zero_sum_free
#print axioms nat_add_zero_sum_free
#print axioms natPair_zero_sum_free
#print axioms tropMin_zero_sum_free
#print axioms int_add_not_zero_sum_free
#print axioms xor_not_zero_sum_free
#print axioms gi_not_zero_sum_free
#print axioms nonAssoc3_zero_comm_zsf_but_not_assoc
#print axioms z_vs_natPair_readout_shift
#print axioms swap1212_schedule_vs_class_pushforward
#print axioms classical_computation_terms_soundness
#print axioms canonicalNatBoolTerms_check

end ZjhcClassicalComputation


import Init

/-!
# WitnessedInternalTransition.lean
AuthorityEffect: None.

Constructive Lean 4.33.0 (`import Init` only, zero `Classical.choice`, zero `sorryAx`)
formalization of one witnessed internal transition on fixed `Terms` starting from `U0`:
1. Standalone reconstructions of `U0` (`U0Ends`, `U0`) and `UnorderedOccurrence` / `U0.Orbit` obstructions.
   `CanonicalU0Bridge.lean` transports these declarations to `Unnamed.Unpointed` and its occurrence quotient.
2. Why `U0` alone and bare `UnorderedOccurrence` cannot host a witnessed equal-to-different
   transition (`u0_equivariant_endomorphism_injective`, `u0_invariant_unary_readout_constant`,
   `native_unordered_occurrence_subsingleton`, `subsingleton_no_witnessed_transition`).
3. The `fugu.md` equal-to-different construction on `UnorderedPair H` (`SwapPairRel` quotient),
   inherited pole-exchange symmetry `exchAct`, unique equivariant non-injective update
   `makeDiffStep`, symmetry-respecting readout `relReadout` (`[DecidableEq H]`), and quotient
   two-state latch `equal -> different -> different`.
4. Checked before/after witnesses (abstract `U0` and concrete `boolU0`) and explicit inventory
   `WitnessedTransitionTerms` connecting every added term to `U0`.
-/

set_option autoImplicit false

namespace ZjhcWitnessedTransition

/-! ## 1. Standalone `U0` and Unordered Occurrence Terms -/

/-- Free involutive single-orbit two-end structure matching `Unnamed.Ends` in
`lean4/Research/UnnamedStructure/C2/UnnamedStructure.lean`. -/
structure U0Ends (H : Type) where
  swap : H → H
  invol : ∀ x, swap (swap x) = x
  free : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

/-- Standalone two-ended carrier matching the fields of `Unnamed.Unpointed`. -/
structure U0 where
  H : Type
  ends : U0Ends H

/-- Ordered distinct covering pair (`Unnamed.PairLabel`). Note `distinct : a ≠ b`. -/
structure PairLabel (H : Type) where
  a : H
  b : H
  distinct : a ≠ b
  covers : ∀ x : H, x = a ∨ x = b

/-- Unordered identification of distinct pairs (`Unnamed.SamePair`). -/
def SamePair {H : Type} (p q : PairLabel H) : Prop :=
  (p.a = q.a ∧ p.b = q.b) ∨ (p.a = q.b ∧ p.b = q.a)

/-- Reconstructed unordered occurrence quotient (`Unnamed.UnorderedOccurrence`). -/
def UnorderedOccurrence (H : Type) : Type :=
  Quot (@SamePair H)

/-- Reconstructed single-orbit quotient (`Unnamed.Unpointed.Orbit`). -/
def U0.Orbit (u : U0) : Type :=
  Quot (fun x y : u.H => x = y ∨ y = u.ends.swap x)

private theorem bool_not_free (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

private theorem bool_one_orbit : ∀ b : Bool, b = false ∨ b = !false := by
  intro b
  cases b <;> decide

/-- Concrete `Bool` realization of `U0` (`Unnamed.boolModel`). -/
def boolU0 : U0 :=
  ⟨Bool, ⟨Bool.not, Bool.not_not, bool_not_free, ⟨false, bool_one_orbit⟩⟩⟩

/-- Exhaustiveness helper on `U0`: any point `x₀` generates the same single orbit. -/
theorem u0_orbit_from_any (u : U0) (x₀ : u.H) :
    ∀ x : u.H, x = x₀ ∨ x = u.ends.swap x₀ := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  intro x
  cases ha x₀ with
  | inl hx0 =>
    rw [hx0]
    exact ha x
  | inr hx0 =>
    have hsw : u.ends.swap x₀ = a := by
      rw [hx0, u.ends.invol a]
    cases ha x with
    | inl hxa => exact Or.inr (hxa.trans hsw.symm)
    | inr hxs => exact Or.inl (hxs.trans hx0.symm)

/-! ## 2. Obstructions on Bare `U0` and Native `UnorderedOccurrence` -/

/-- No internal pole selection can be invariant under `u.ends.swap`. -/
theorem u0_no_invariant_pole (u : U0) : ¬ ∃ p : u.H, u.ends.swap p = p := by
  rintro ⟨p, hp⟩
  exact u.ends.free p hp

/-- On bare `u.H`, every `swap`-equivariant endomorphism is either `id` or `swap`. -/
theorem u0_equivariant_endomorphism_is_id_or_swap (u : U0) (f : u.H → u.H)
    (heq : ∀ x, f (u.ends.swap x) = u.ends.swap (f x)) :
    (∀ x, f x = x) ∨ (∀ x, f x = u.ends.swap x) := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  cases ha (f a) with
  | inl hfa =>
    left
    intro x
    cases ha x with
    | inl hxa => exact hxa ▸ hfa
    | inr hxs =>
      rw [hxs, heq a, hfa]
  | inr hfa =>
    right
    intro x
    cases ha x with
    | inl hxa => exact hxa ▸ hfa
    | inr hxs =>
      rw [hxs, heq a, hfa, u.ends.invol a]

/-- On bare `u.H` itself, every `swap`-equivariant update is injective (no irreversible step). -/
theorem u0_equivariant_endomorphism_injective (u : U0) (f : u.H → u.H)
    (heq : ∀ x, f (u.ends.swap x) = u.ends.swap (f x)) :
    ∀ x y, f x = f y → x = y := by
  cases u0_equivariant_endomorphism_is_id_or_swap u f heq with
  | inl hid =>
    intro x y hxy
    rw [hid x, hid y] at hxy
    exact hxy
  | inr hsw =>
    intro x y hxy
    rw [hsw x, hsw y] at hxy
    have h := congrArg u.ends.swap hxy
    rw [u.ends.invol x, u.ends.invol y] at h
    exact h

/-- Any unary readout on `u.H` invariant under `u.ends.swap` is constant. -/
theorem u0_invariant_unary_readout_constant {O : Type} (u : U0) (R : u.H → O)
    (hinv : ∀ x, R (u.ends.swap x) = R x) : ∀ x y : u.H, R x = R y := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  intro x y
  have rx : R x = R a := by
    cases ha x with
    | inl hx => rw [hx]
    | inr hx => rw [hx, hinv a]
  have ry : R y = R a := by
    cases ha y with
    | inl hy => rw [hy]
    | inr hy => rw [hy, hinv a]
  exact rx.trans ry.symm

/-- Native `UnorderedOccurrence u.H` contains at most one element (`PairLabel` requires `a ≠ b`,
so no diagonal `[x, x]` configuration exists in `UnorderedOccurrence u.H`). -/
theorem native_unordered_occurrence_subsingleton (u : U0) :
    ∀ o₁ o₂ : UnorderedOccurrence u.H, o₁ = o₂ := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  let canon : PairLabel u.H := ⟨a, u.ends.swap a, (u.ends.free a).symm, ha⟩
  have hcanon : ∀ o : UnorderedOccurrence u.H, o = Quot.mk SamePair canon := by
    intro o
    refine Quot.inductionOn o fun p => ?_
    apply Quot.sound
    change SamePair p canon
    cases ha p.a with
    | inl hpa =>
      cases ha p.b with
      | inl hpb => exact False.elim (p.distinct (hpa.trans hpb.symm))
      | inr hpb => exact Or.inl ⟨hpa, hpb⟩
    | inr hpa =>
      cases ha p.b with
      | inl hpb => exact Or.inr ⟨hpa, hpb⟩
      | inr hpb => exact False.elim (p.distinct (hpa.trans hpb.symm))
  intro o₁ o₂
  exact (hcanon o₁).trans (hcanon o₂).symm

/-- Native `UnorderedOccurrence u.H` is inhabited given `u : U0`. -/
theorem native_unordered_occurrence_inhabited (u : U0) :
    Nonempty (UnorderedOccurrence u.H) := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  exact ⟨Quot.mk SamePair ⟨a, u.ends.swap a, (u.ends.free a).symm, ha⟩⟩

/-- Native `u.Orbit` is likewise a subsingleton. -/
theorem u0_orbit_subsingleton (u : U0) : ∀ o₁ o₂ : u.Orbit, o₁ = o₂ := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  let rel : u.H → u.H → Prop := fun x y => x = y ∨ y = u.ends.swap x
  have hcanon : ∀ o : u.Orbit, o = Quot.mk rel a := by
    intro o
    refine Quot.inductionOn o fun x => ?_
    cases ha x with
    | inl hx => exact congrArg (Quot.mk rel) hx
    | inr hx => exact (Quot.sound (r := rel) (Or.inr hx)).symm
  intro o₁ o₂
  exact (hcanon o₁).trans (hcanon o₂).symm

/-- On any subsingleton configuration type (including `UnorderedOccurrence u.H` and `u.Orbit`),
no transition can change any readout. -/
theorem subsingleton_no_witnessed_transition {C O : Type} (hsub : ∀ x y : C, x = y)
    (T : C → C) (R : C → O) : ∀ c : C, R (T c) = R c :=
  fun c => congrArg R (hsub (T c) c)

/-! ## 3. Equal-to-Different Construction on Fixed Terms (`UnorderedPair H`) -/

/-- Equivalence relation identifying ordered pairs `(x, y)` and `(y, x)`, retaining diagonals. -/
def SwapPairRel {H : Type} (p q : H × H) : Prop :=
  (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1)

/-- Configuration carrier `[x, y] = [y, x]` of unordered two-copy configurations over `H`. -/
def UnorderedPair (H : Type) : Type :=
  Quot (@SwapPairRel H)

/-- Smart constructor `[x, y]` for an unordered two-copy configuration. -/
def upair {H : Type} (x y : H) : UnorderedPair H :=
  Quot.mk SwapPairRel (x, y)

theorem upair_comm {H : Type} (x y : H) : upair x y = upair y x :=
  Quot.sound (r := SwapPairRel) (Or.inr ⟨rfl, rfl⟩)

private def swapPairPred {H : Type} (x y : H) : UnorderedPair H → Prop :=
  Quot.lift (fun q : H × H => (x = q.1 ∧ y = q.2) ∨ (x = q.2 ∧ y = q.1)) (by
    intro ⟨q1, q2⟩ ⟨r1, r2⟩ h
    apply propext
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      subst h1; subst h2
      exact Iff.rfl
    · simp only at h1 h2
      subst h1; subst h2
      exact ⟨fun h => h.symm, fun h => h.symm⟩)

/-- Constructive characterization of equality in `UnorderedPair H` (zero `Classical.choice`). -/
theorem upair_eq_iff {H : Type} (x y z w : H) :
    upair x y = upair z w ↔ (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  constructor
  · intro heq
    have hs : swapPairPred x y (upair x y) = swapPairPred x y (upair z w) :=
      congrArg (swapPairPred x y) heq
    have hself : swapPairPred x y (upair x y) := Or.inl ⟨rfl, rfl⟩
    rw [hs] at hself
    exact hself
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact upair_comm x y

/-- Diagonal embedding of the original carrier `H` into `UnorderedPair H`: `x ↦ [x, x]`. -/
def embedDiag {H : Type} (x : H) : UnorderedPair H :=
  upair x x

theorem embedDiag_injective {H : Type} {x y : H} (h : embedDiag x = embedDiag y) : x = y := by
  cases (upair_eq_iff x x y y).mp h with
  | inl hxy => exact hxy.1
  | inr hxy => exact hxy.1

/-- Canonical embedding of native `UnorderedOccurrence H` into `UnorderedPair H`. -/
def embedNativeOcc {H : Type} : UnorderedOccurrence H → UnorderedPair H :=
  Quot.lift (fun l : PairLabel H => upair l.a l.b) (by
    intro p q h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb]
      exact upair_comm q.b q.a)

/-- The mixed configuration `μ = [x, swap x]` does not depend on which representative `x` is used. -/
theorem mixed_unique (u : U0) (x y : u.H) :
    upair x (u.ends.swap x) = upair y (u.ends.swap y) := by
  obtain ⟨a, ha⟩ := u.ends.oneOrbit
  cases ha x with
  | inl hx =>
    cases ha y with
    | inl hy => rw [hx, hy]
    | inr hy =>
      rw [hx, hy, u.ends.invol a]
      exact upair_comm a (u.ends.swap a)
  | inr hx =>
    cases ha y with
    | inl hy =>
      rw [hx, hy, u.ends.invol a]
      exact upair_comm (u.ends.swap a) a
    | inr hy => rw [hx, hy]

/-- Every native `UnorderedOccurrence u.H` maps to the unique mixed configuration `μ`. -/
theorem embedNativeOcc_eq_mixed (u : U0) (o : UnorderedOccurrence u.H) (x : u.H) :
    embedNativeOcc o = upair x (u.ends.swap x) := by
  refine Quot.inductionOn o fun l => ?_
  change upair l.a l.b = upair x (u.ends.swap x)
  have h1 := u0_orbit_from_any u l.a l.b
  cases h1 with
  | inl hba => exact False.elim (l.distinct hba.symm)
  | inr hba =>
    rw [hba]
    exact mixed_unique u l.a x

/-- Exactly three configurations populate `UnorderedPair u.H`: `[a, a]`, `[swap a, swap a]`,
and the mixed configuration `[a, swap a]`. -/
theorem unorderedPair_three_states (u : U0) (a : u.H) (c : UnorderedPair u.H) :
    c = upair a a ∨
    c = upair (u.ends.swap a) (u.ends.swap a) ∨
    c = upair a (u.ends.swap a) := by
  have cov := u0_orbit_from_any u a
  refine Quot.inductionOn c fun ⟨x, y⟩ => ?_
  cases cov x with
  | inl hx =>
    cases cov y with
    | inl hy => exact Or.inl (by subst hx; subst hy; rfl)
    | inr hy => exact Or.inr (Or.inr (by subst hx; subst hy; rfl))
  | inr hx =>
    cases cov y with
    | inl hy =>
      refine Or.inr (Or.inr ?_)
      change upair x y = upair a (u.ends.swap a)
      rw [hx, hy]
      exact upair_comm (u.ends.swap a) a
    | inr hy => exact Or.inr (Or.inl (by subst hx; subst hy; rfl))

/-- The three states `[a, a]`, `[swap a, swap a]`, and `[a, swap a]` are pairwise distinct. -/
theorem three_states_pairwise_ne (u : U0) (a : u.H) :
    upair a a ≠ upair (u.ends.swap a) (u.ends.swap a) ∧
    upair a a ≠ upair a (u.ends.swap a) ∧
    upair (u.ends.swap a) (u.ends.swap a) ≠ upair a (u.ends.swap a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases (upair_eq_iff a a (u.ends.swap a) (u.ends.swap a)).mp h with
    | inl hs => exact (u.ends.free a).symm hs.1
    | inr hs => exact (u.ends.free a).symm hs.1
  · intro h
    cases (upair_eq_iff a a a (u.ends.swap a)).mp h with
    | inl hs => exact (u.ends.free a).symm hs.2
    | inr hs => exact (u.ends.free a).symm hs.1
  · intro h
    cases (upair_eq_iff (u.ends.swap a) (u.ends.swap a) a (u.ends.swap a)).mp h with
    | inl hs => exact u.ends.free a hs.1
    | inr hs => exact u.ends.free a hs.2

/-! ## 4. Inherited Exchange Symmetry and Internal Transition -/

/-- Inherited `U0` exchange action `G([x, y]) = [swap x, swap y]` on `UnorderedPair u.H`. -/
def exchAct (u : U0) : UnorderedPair u.H → UnorderedPair u.H :=
  Quot.lift (fun p : u.H × u.H => upair (u.ends.swap p.1) (u.ends.swap p.2)) (by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩ h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1; cases h2; rfl
    · cases h1; cases h2; exact upair_comm _ _)

theorem exchAct_invol (u : U0) (c : UnorderedPair u.H) : exchAct u (exchAct u c) = c := by
  refine Quot.inductionOn c fun ⟨x, y⟩ => ?_
  change upair (u.ends.swap (u.ends.swap x)) (u.ends.swap (u.ends.swap y)) = upair x y
  rw [u.ends.invol x, u.ends.invol y]

theorem embedDiag_equivariant (u : U0) (x : u.H) :
    exchAct u (embedDiag x) = embedDiag (u.ends.swap x) :=
  rfl

theorem exchAct_fixes_mixed (u : U0) (x : u.H) :
    exchAct u (upair x (u.ends.swap x)) = upair x (u.ends.swap x) := by
  change upair (u.ends.swap x) (u.ends.swap (u.ends.swap x)) = upair x (u.ends.swap x)
  rw [u.ends.invol x]
  exact upair_comm (u.ends.swap x) x

/-- Internal transition `makeDiffStep` ("make different; if already different, keep different"):
uses only `u.ends.swap`, selecting no pole and requiring no `[DecidableEq]`. -/
def makeDiffStep (u : U0) : UnorderedPair u.H → UnorderedPair u.H :=
  Quot.lift (fun p : u.H × u.H => upair p.1 (u.ends.swap p.1))
    (fun p q _ => mixed_unique u p.1 q.1)

theorem makeDiffStep_eq_mixed (u : U0) (c : UnorderedPair u.H) (x : u.H) :
    makeDiffStep u c = upair x (u.ends.swap x) := by
  refine Quot.inductionOn c fun ⟨y, _⟩ => mixed_unique u y x

theorem makeDiffStep_commutes_exchAct (u : U0) (c : UnorderedPair u.H) :
    makeDiffStep u (exchAct u c) = exchAct u (makeDiffStep u c) := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  rw [makeDiffStep_eq_mixed u (exchAct u c) a, makeDiffStep_eq_mixed u c a, exchAct_fixes_mixed u a]

theorem makeDiffStep_idem (u : U0) (c : UnorderedPair u.H) :
    makeDiffStep u (makeDiffStep u c) = makeDiffStep u c := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  rw [makeDiffStep_eq_mixed u (makeDiffStep u c) a, makeDiffStep_eq_mixed u c a]

theorem makeDiffStep_constant (u : U0) (c₁ c₂ : UnorderedPair u.H) :
    makeDiffStep u c₁ = makeDiffStep u c₂ := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  rw [makeDiffStep_eq_mixed u c₁ a, makeDiffStep_eq_mixed u c₂ a]

theorem makeDiffStep_not_injective (u : U0) :
    ¬ (∀ c₁ c₂ : UnorderedPair u.H, makeDiffStep u c₁ = makeDiffStep u c₂ → c₁ = c₂) := by
  intro hinj
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  have h12 := makeDiffStep_constant u (upair a a) (upair a (u.ends.swap a))
  exact (three_states_pairwise_ne u a).2.1 (hinj _ _ h12)

/-- Complete classification of `exchAct`-equivariant endomorphisms on `UnorderedPair u.H`:
identity, diagonal swap, or `makeDiffStep`. -/
theorem equivariant_endomorphism_classification (u : U0)
    (f : UnorderedPair u.H → UnorderedPair u.H)
    (heq : ∀ c, f (exchAct u c) = exchAct u (f c)) :
    (∀ c, f c = c) ∨ (∀ c, f c = exchAct u c) ∨ (∀ c, f c = makeDiffStep u c) := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  let aa : UnorderedPair u.H := upair a a
  let bb : UnorderedPair u.H := upair (u.ends.swap a) (u.ends.swap a)
  let mu : UnorderedPair u.H := upair a (u.ends.swap a)
  have hne := three_states_pairwise_ne u a
  have hmu_fix : exchAct u (f mu) = f mu := by
    rw [← heq mu, exchAct_fixes_mixed u a]
  have hfmu : f mu = mu := by
    cases unorderedPair_three_states u a (f mu) with
    | inl haa =>
      rw [haa] at hmu_fix
      exact False.elim (hne.1 hmu_fix.symm)
    | inr hrest =>
      cases hrest with
      | inl hbb =>
        have hba : exchAct u bb = aa := by
          change upair (u.ends.swap (u.ends.swap a)) (u.ends.swap (u.ends.swap a)) = upair a a
          rw [u.ends.invol a]
        rw [hbb, hba] at hmu_fix
        exact False.elim (hne.1 hmu_fix)
      | inr hmu => exact hmu
  cases unorderedPair_three_states u a (f aa) with
  | inl haa =>
    left
    intro c
    have hbb : f bb = bb := by
      have h1 : f bb = f (exchAct u aa) := rfl
      rw [h1, heq aa, haa]
      rfl
    cases unorderedPair_three_states u a c with
    | inl h => rw [h, haa]
    | inr h =>
      cases h with
      | inl h => rw [h, hbb]
      | inr h => rw [h, hfmu]
  | inr hrest =>
    cases hrest with
    | inl hbb =>
      right; left
      intro c
      have hfbb : f bb = aa := by
        have h1 : f bb = f (exchAct u aa) := rfl
        rw [h1, heq aa, hbb]
        change upair (u.ends.swap (u.ends.swap a)) (u.ends.swap (u.ends.swap a)) = aa
        rw [u.ends.invol a]
      have hxbb : exchAct u bb = aa := by
        change upair (u.ends.swap (u.ends.swap a)) (u.ends.swap (u.ends.swap a)) = aa
        rw [u.ends.invol a]
      cases unorderedPair_three_states u a c with
      | inl h => rw [h, hbb]; rfl
      | inr h =>
        cases h with
        | inl h => rw [h, hfbb, hxbb]
        | inr h => rw [h, hfmu, exchAct_fixes_mixed u a]
    | inr hmu =>
      right; right
      intro c
      have hfbb : f bb = mu := by
        have h1 : f bb = f (exchAct u aa) := rfl
        rw [h1, heq aa, hmu, exchAct_fixes_mixed u a]
      cases unorderedPair_three_states u a c with
      | inl h => exact ((congrArg f h).trans hmu).trans (makeDiffStep_eq_mixed u c a).symm
      | inr h =>
        cases h with
        | inl h => exact ((congrArg f h).trans hfbb).trans (makeDiffStep_eq_mixed u c a).symm
        | inr h => exact ((congrArg f h).trans hfmu).trans (makeDiffStep_eq_mixed u c a).symm

/-- Any non-injective `exchAct`-equivariant update on `UnorderedPair u.H` equals `makeDiffStep u`. -/
theorem unique_equivariant_noninjective_step (u : U0)
    (f : UnorderedPair u.H → UnorderedPair u.H)
    (heq : ∀ c, f (exchAct u c) = exchAct u (f c))
    (hni : ¬ (∀ c₁ c₂ : UnorderedPair u.H, f c₁ = f c₂ → c₁ = c₂)) :
    ∀ c, f c = makeDiffStep u c := by
  cases equivariant_endomorphism_classification u f heq with
  | inl hid =>
    exfalso
    apply hni
    intro c₁ c₂ h
    rw [hid c₁, hid c₂] at h
    exact h
  | inr hrest =>
    cases hrest with
    | inl hsw =>
      exfalso
      apply hni
      intro c₁ c₂ h
      rw [hsw c₁, hsw c₂] at h
      have hi := congrArg (exchAct u) h
      rw [exchAct_invol u c₁, exchAct_invol u c₂] at hi
      exact hi
    | inr hmake => exact hmake

/-! ## 5. Symmetry-Respecting Readouts (Propositional and Data-Level) -/

/-- Propositional equal-pair predicate on `UnorderedPair H` (needs no `DecidableEq`). -/
def IsEqual {H : Type} : UnorderedPair H → Prop :=
  Quot.lift (fun p : H × H => p.1 = p.2) (by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩ h
    apply propext
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1; cases h2; exact Iff.rfl
    · cases h1; cases h2; exact eq_comm)

/-- Propositional different-pair predicate on `UnorderedPair H` (needs no `DecidableEq`). -/
def IsDifferent {H : Type} : UnorderedPair H → Prop :=
  Quot.lift (fun p : H × H => p.1 ≠ p.2) (by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩ h
    apply propext
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1; cases h2; exact Iff.rfl
    · cases h1; cases h2; exact ne_comm)

theorem isEqual_exchAct_iff (u : U0) (c : UnorderedPair u.H) :
    IsEqual (exchAct u c) ↔ IsEqual c := by
  refine Quot.inductionOn c fun ⟨x, y⟩ => ?_
  change (u.ends.swap x = u.ends.swap y) ↔ (x = y)
  constructor
  · intro h
    have h2 := congrArg u.ends.swap h
    rw [u.ends.invol x, u.ends.invol y] at h2
    exact h2
  · intro h
    exact congrArg u.ends.swap h

theorem isDifferent_exchAct_iff (u : U0) (c : UnorderedPair u.H) :
    IsDifferent (exchAct u c) ↔ IsDifferent c := by
  refine Quot.inductionOn c fun ⟨x, y⟩ => ?_
  change (u.ends.swap x ≠ u.ends.swap y) ↔ (x ≠ y)
  have heq := isEqual_exchAct_iff u (upair x y)
  exact not_congr heq

theorem isEqual_after_makeDiffStep_false (u : U0) (c : UnorderedPair u.H) :
    ¬ IsEqual (makeDiffStep u c) := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  rw [makeDiffStep_eq_mixed u c a]
  exact (u.ends.free a).symm

theorem isDifferent_after_makeDiffStep (u : U0) (c : UnorderedPair u.H) :
    IsDifferent (makeDiffStep u c) := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  rw [makeDiffStep_eq_mixed u c a]
  exact (u.ends.free a).symm

/-- Two-value relative readout type (`equal` vs `different`, without `Bool` pole labels). -/
inductive RelState : Type where
  | equal : RelState
  | different : RelState
  deriving DecidableEq

private def pairRelState {H : Type} (dec : DecidableEq H) (p : H × H) : RelState :=
  match dec p.1 p.2 with
  | isTrue _ => RelState.equal
  | isFalse _ => RelState.different

/-- Constructive symmetry-respecting readout on `UnorderedPair H` supplied `[DecidableEq H]`. -/
def relReadout {H : Type} [dec : DecidableEq H] : UnorderedPair H → RelState :=
  Quot.lift (pairRelState dec) (by
    intro ⟨a, b⟩ ⟨c, d⟩ h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      subst h1; subst h2; rfl
    · simp only at h1 h2
      subst h1; subst h2
      unfold pairRelState
      cases dec a b with
      | isTrue hab =>
        cases dec b a with
        | isTrue _ => rfl
        | isFalse hne => exact False.elim (hne hab.symm)
      | isFalse hne =>
        cases dec b a with
        | isTrue hba => exact False.elim (hne hba.symm)
        | isFalse _ => rfl)

theorem relReadout_eq_equal_iff {H : Type} [dec : DecidableEq H] (x y : H) :
    relReadout (upair x y) = RelState.equal ↔ x = y := by
  change pairRelState dec (x, y) = RelState.equal ↔ x = y
  unfold pairRelState
  cases dec x y with
  | isTrue h => exact Iff.intro (fun _ => h) (fun _ => rfl)
  | isFalse h => exact Iff.intro (fun he => Bool.noConfusion (congrArg (fun s => match s with | RelState.equal => true | RelState.different => false) he)) (fun he => False.elim (h he))

theorem relReadout_diag {H : Type} [dec : DecidableEq H] (x : H) :
    relReadout (embedDiag x) = RelState.equal :=
  (relReadout_eq_equal_iff x x).mpr rfl

theorem relReadout_exchAct_invariant (u : U0) [DecidableEq u.H] (c : UnorderedPair u.H) :
    relReadout (exchAct u c) = relReadout c := by
  refine Quot.inductionOn c fun ⟨x, y⟩ => ?_
  have hsx := (isEqual_exchAct_iff u (upair x y))
  change relReadout (upair (u.ends.swap x) (u.ends.swap y)) = relReadout (upair x y)
  cases h1 : relReadout (upair (u.ends.swap x) (u.ends.swap y)) with
  | equal =>
    have heq1 : u.ends.swap x = u.ends.swap y := (relReadout_eq_equal_iff _ _).mp h1
    have heq2 : x = y := hsx.mp heq1
    exact ((relReadout_eq_equal_iff x y).mpr heq2).symm
  | different =>
    cases h2 : relReadout (upair x y) with
    | different => rfl
    | equal =>
      have heq2 : x = y := (relReadout_eq_equal_iff x y).mp h2
      have heq1 : u.ends.swap x = u.ends.swap y := hsx.mpr heq2
      have h1eq : relReadout (upair (u.ends.swap x) (u.ends.swap y)) = RelState.equal :=
        (relReadout_eq_equal_iff _ _).mpr heq1
      rw [h1] at h1eq
      cases h1eq

theorem relReadout_after_step (u : U0) [DecidableEq u.H] (c : UnorderedPair u.H) :
    relReadout (makeDiffStep u c) = RelState.different := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  rw [makeDiffStep_eq_mixed u c a]
  cases h : relReadout (upair a (u.ends.swap a)) with
  | different => rfl
  | equal =>
    have heq := (relReadout_eq_equal_iff a (u.ends.swap a)).mp h
    exact False.elim ((u.ends.free a).symm heq)

/-- Exact necessity and sufficiency of `[DecidableEq H]` for the data-level `RelState` readout:
an explicit data readout separating diagonal from off-diagonal configurations exists iff `DecidableEq H`
is inhabited. -/
theorem data_readout_iff_decidableEq (H : Type) :
    (∃ R : UnorderedPair H → RelState, ∀ x y : H, R (upair x y) = RelState.equal ↔ x = y) ↔
      Nonempty (DecidableEq H) := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨fun x y => ?_⟩
    cases h : R (upair x y) with
    | equal => exact isTrue ((hR x y).mp h)
    | different =>
      exact isFalse (fun he => by
        have heq := (hR x y).mpr he
        rw [h] at heq
        cases heq)
  · rintro ⟨dec⟩
    exact ⟨@relReadout H dec, fun x y => @relReadout_eq_equal_iff H dec x y⟩

/-- Induced one-shot quotient latch on `RelState`: `equal -> different`, `different -> different`. -/
def relLatchStep (_ : RelState) : RelState :=
  RelState.different

theorem relReadout_factors_latch (u : U0) [DecidableEq u.H] (c : UnorderedPair u.H) :
    relReadout (makeDiffStep u c) = relLatchStep (relReadout c) :=
  relReadout_after_step u c

theorem relLatchStep_not_injective :
    relLatchStep RelState.equal = relLatchStep RelState.different ∧
      RelState.equal ≠ RelState.different :=
  ⟨rfl, fun h => by cases h⟩

/-! ## 6. Checked Before / After Witnesses and Additional Terms Inventory -/

/-- Abstract witnessed internal transition theorem over any `u : U0` with `[DecidableEq u.H]`. -/
theorem witnessed_internal_transition_on_u0 (u : U0) [DecidableEq u.H] :
    ∃ before : UnorderedPair u.H,
      relReadout before = RelState.equal ∧
      relReadout (makeDiffStep u before) = RelState.different ∧
      relReadout before ≠ relReadout (makeDiffStep u before) ∧
      relReadout (exchAct u before) = RelState.equal ∧
      makeDiffStep u (exchAct u before) = makeDiffStep u before ∧
      makeDiffStep u (makeDiffStep u before) = makeDiffStep u before := by
  obtain ⟨a, _⟩ := u.ends.oneOrbit
  refine ⟨embedDiag a, relReadout_diag a, relReadout_after_step u _, ?_, ?_, ?_, ?_⟩
  · rw [relReadout_diag a, relReadout_after_step u _]
    intro h; cases h
  · rw [relReadout_exchAct_invariant u, relReadout_diag a]
  · rw [makeDiffStep_commutes_exchAct u, makeDiffStep_constant u _ (embedDiag a)]
    exact exchAct_fixes_mixed u a
  · exact makeDiffStep_idem u _

/-- Concrete witness carrier configurations on `boolU0`. -/
def boolBefore0 : UnorderedPair Bool := embedDiag false
def boolBefore1 : UnorderedPair Bool := embedDiag true
def boolAfter : UnorderedPair Bool := makeDiffStep boolU0 boolBefore0

/-- Concrete kernel-checked before/after witness on `boolU0` showing twin equality states,
swap-invariant readout flip (`equal -> different`), and persistence (`different -> different`). -/
theorem boolU0_checked_before_after_witness :
    letI : DecidableEq boolU0.H := inferInstanceAs (DecidableEq Bool)
    boolBefore0 ≠ boolBefore1 ∧
    exchAct boolU0 boolBefore0 = boolBefore1 ∧
    relReadout boolBefore0 = RelState.equal ∧
    relReadout boolBefore1 = RelState.equal ∧
    makeDiffStep boolU0 boolBefore0 = boolAfter ∧
    makeDiffStep boolU0 boolBefore1 = boolAfter ∧
    makeDiffStep boolU0 boolAfter = boolAfter ∧
    relReadout boolAfter = RelState.different ∧
    relReadout boolBefore0 ≠ relReadout boolAfter := by
  letI : DecidableEq boolU0.H := inferInstanceAs (DecidableEq Bool)
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact (three_states_pairwise_ne boolU0 false).1
  · exact makeDiffStep_constant boolU0 boolBefore1 boolBefore0
  · exact makeDiffStep_idem boolU0 boolBefore0
  · exact @relReadout_after_step boolU0 inferInstance boolBefore0
  · intro h
    have hb : relReadout boolBefore0 = RelState.equal := rfl
    have ha := @relReadout_after_step boolU0 inferInstance boolBefore0
    change relReadout boolAfter = RelState.different at ha
    rw [hb, ha] at h
    cases h

/-- Explicit bundle of additional terms added on top of bare `U0` to obtain a constructive
witnessed internal transition:
1. Unordered pair configuration space `UnorderedPair u.H` (adds diagonal `[x, x]` copies
   excluded by `PairLabel`'s `a ≠ b` field in `UnorderedOccurrence`).
2. `[DecidableEq u.H]` (exact operational requirement for computable `relReadout : UnorderedPair u.H → RelState`).
3. Directed non-injective update admissibility `makeDiffStep` (static structure does not make an
   update occur by itself).
4. Symmetry-respecting equal-initialized configuration `initialConfig` (`IsEqual initialConfig`,
   without choosing a preferred pole). -/
structure WitnessedTransitionTerms where
  u0 : U0
  decEq : DecidableEq u0.H
  initialConfig : UnorderedPair u0.H
  initial_is_equal : IsEqual initialConfig

theorem witnessedTransitionTerms_soundness (T : WitnessedTransitionTerms) :
    letI := T.decEq
    relReadout T.initialConfig = RelState.equal ∧
    relReadout (makeDiffStep T.u0 T.initialConfig) = RelState.different ∧
    relReadout T.initialConfig ≠ relReadout (makeDiffStep T.u0 T.initialConfig) ∧
    relReadout (exchAct T.u0 T.initialConfig) = RelState.equal ∧
    makeDiffStep T.u0 (makeDiffStep T.u0 T.initialConfig) = makeDiffStep T.u0 T.initialConfig := by
  letI := T.decEq
  have hinit : relReadout T.initialConfig = RelState.equal := by
    refine Quot.inductionOn T.initialConfig (fun ⟨x, y⟩ hxy => ?_) T.initial_is_equal
    exact (relReadout_eq_equal_iff x y).mpr hxy
  refine ⟨hinit, relReadout_after_step T.u0 T.initialConfig, ?_, ?_, makeDiffStep_idem T.u0 T.initialConfig⟩
  · rw [hinit, relReadout_after_step T.u0 T.initialConfig]
    intro h; cases h
  · rw [relReadout_exchAct_invariant T.u0 T.initialConfig, hinit]

/-! ## 7. Axiom Audit Section -/

#print axioms u0_orbit_from_any
#print axioms u0_no_invariant_pole
#print axioms u0_equivariant_endomorphism_is_id_or_swap
#print axioms u0_equivariant_endomorphism_injective
#print axioms u0_invariant_unary_readout_constant
#print axioms native_unordered_occurrence_subsingleton
#print axioms native_unordered_occurrence_inhabited
#print axioms u0_orbit_subsingleton
#print axioms subsingleton_no_witnessed_transition
#print axioms upair_comm
#print axioms upair_eq_iff
#print axioms embedDiag_injective
#print axioms mixed_unique
#print axioms embedNativeOcc_eq_mixed
#print axioms unorderedPair_three_states
#print axioms three_states_pairwise_ne
#print axioms exchAct_invol
#print axioms embedDiag_equivariant
#print axioms exchAct_fixes_mixed
#print axioms makeDiffStep_eq_mixed
#print axioms makeDiffStep_commutes_exchAct
#print axioms makeDiffStep_idem
#print axioms makeDiffStep_constant
#print axioms makeDiffStep_not_injective
#print axioms equivariant_endomorphism_classification
#print axioms unique_equivariant_noninjective_step
#print axioms isEqual_exchAct_iff
#print axioms isDifferent_exchAct_iff
#print axioms isEqual_after_makeDiffStep_false
#print axioms isDifferent_after_makeDiffStep
#print axioms relReadout_eq_equal_iff
#print axioms relReadout_diag
#print axioms relReadout_exchAct_invariant
#print axioms relReadout_after_step
#print axioms data_readout_iff_decidableEq
#print axioms relReadout_factors_latch
#print axioms relLatchStep_not_injective
#print axioms witnessed_internal_transition_on_u0
#print axioms boolU0_checked_before_after_witness
#print axioms witnessedTransitionTerms_soundness

end ZjhcWitnessedTransition


import Init
import ClassicalComputationDefinitive
import WitnessedInternalTransition

/-!
# WitnessedTransitionSupportBridge.lean
AuthorityEffect: None.

Composes `ZjhcWitnessedTransition` with the existing downstream support theorem
`ZjhcClassicalComputation.pushforward_comm_monoid_support_iff_zero_sum_free`
without modifying `ClassicalComputationDefinitive.lean`.
-/

set_option autoImplicit false

namespace ZjhcWitnessedTransitionBridge

open ZjhcClassicalComputation
open ZjhcWitnessedTransition

/-- Symmetry-orbit carrier of the two equal-configured initial twins `[false, false]` and `[true, true]`. -/
def equalFiberBool : List (UnorderedPair Bool) :=
  [boolBefore0, boolBefore1]

/-- Typed specialization of `makeDiffStep boolU0` onto `UnorderedPair Bool`. -/
def boolStep : UnorderedPair Bool → UnorderedPair Bool :=
  makeDiffStep boolU0

/-- Under a zero-sum-free weight monoid (`natAddMonoid`), pushing uniform swap-invariant weights
along `relReadout` commutes with Boolean support across both pre-step (`equal`) and post-step
(`different`) configurations. -/
theorem equalFiber_nat_pushforward_preserves_before_after_witness :
    ∃ supp : Nat → Bool,
      (∀ m, supp m = false ↔ m = 0) ∧
      (supp (pushforward natAddMonoid equalFiberBool relReadout (fun _ => 1) RelState.equal) =
        pushforward boolOrMonoid equalFiberBool relReadout (fun _ => supp 1) RelState.equal) ∧
      (supp (pushforward natAddMonoid
          (equalFiberBool.map boolStep) relReadout (fun _ => 1) RelState.different) =
        pushforward boolOrMonoid
          (equalFiberBool.map boolStep) relReadout (fun _ => supp 1) RelState.different) ∧
      pushforward natAddMonoid equalFiberBool relReadout (fun _ => 1) RelState.equal = 2 ∧
      pushforward natAddMonoid equalFiberBool relReadout (fun _ => 1) RelState.different = 0 ∧
      pushforward natAddMonoid (equalFiberBool.map boolStep) relReadout (fun _ => 1) RelState.equal = 0 ∧
      pushforward natAddMonoid (equalFiberBool.map boolStep) relReadout (fun _ => 1) RelState.different = 2 := by
  obtain ⟨supp, hfalse, hpf⟩ :=
    (pushforward_comm_monoid_support_iff_zero_sum_free natAddMonoid).mpr nat_add_zero_sum_free
  refine ⟨supp, hfalse, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact hpf equalFiberBool relReadout (fun _ => 1) RelState.equal
  · exact hpf (equalFiberBool.map boolStep) relReadout (fun _ => 1) RelState.different

private def pairAntiWeight (p : Bool × Bool) : Int :=
  match p.1, p.2 with
  | false, false => 1
  | true, true => -1
  | _, _ => 0

/-- Antisymmetric nonzero weight (`+1` on `[false, false]`, `-1` on `[true, true]`, `0` on mixed). -/
def antiWeight : UnorderedPair Bool → Int :=
  Quot.lift pairAntiWeight (by
    intro ⟨a, b⟩ ⟨c, d⟩ h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2; subst h1; subst h2; rfl
    · simp only at h1 h2; subst h1; subst h2
      cases a <;> cases b <;> rfl)

/-- Under a cancellative monoid (`intAddMonoid`), nonzero antisymmetric weights over the two
exchange twins cancel to `0` under `relReadout` pushforward, erasing pre-step support. -/
theorem equalFiber_int_antisymmetric_cancels_prestate :
    (∀ c ∈ equalFiberBool, antiWeight c ≠ 0) ∧
    pushforward intAddMonoid equalFiberBool relReadout antiWeight RelState.equal = 0 := by
  constructor
  · intro c hc
    simp only [equalFiberBool, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  · rfl

#print axioms equalFiber_nat_pushforward_preserves_before_after_witness
#print axioms equalFiber_int_antisymmetric_cancels_prestate

/-! ## 2. Gauge-Quotient Check on `1212 → 2121` (`applySwap`, `invCount`, `WordRevSwap`) -/

/-- Exchange of the two alphabet symbols `1 ↔ 2`. -/
def symSwap : Sym → Sym
  | Sym.one => Sym.two
  | Sym.two => Sym.one

/-- Pointwise symbol exchange `σ(w)` on words over `{1, 2}`. -/
def wordSymSwap (w : List Sym) : List Sym :=
  w.map symSwap

/-- Spatially reversed symbol exchange `τ(w) = rev(σ(w))`, which preserves the fixed rule `12 → 21`. -/
def wordRevSwap (w : List Sym) : List Sym :=
  (wordSymSwap w).reverse

private def countOnes : List Sym → Nat
  | [] => 0
  | Sym.one :: rest => countOnes rest + 1
  | Sym.two :: rest => countOnes rest

private theorem wordSymSwap_append (u v : List Sym) :
    wordSymSwap (u ++ v) = wordSymSwap u ++ wordSymSwap v :=
  List.map_append

private theorem wordRevSwap_cons (x : Sym) (xs : List Sym) :
    wordRevSwap (x :: xs) = wordRevSwap xs ++ [symSwap x] := by
  unfold wordRevSwap wordSymSwap
  simp [List.reverse_cons]

private theorem countTwos_append_singleton (w : List Sym) (x : Sym) :
    countTwos (w ++ [x]) = countTwos w + (match x with | Sym.one => 0 | Sym.two => 1) := by
  induction w with
  | nil => cases x <;> rfl
  | cons y ys ih => cases y <;> cases x <;> simp [countTwos, ih] <;> omega

private theorem countOnes_append_singleton (w : List Sym) (x : Sym) :
    countOnes (w ++ [x]) = countOnes w + (match x with | Sym.one => 1 | Sym.two => 0) := by
  induction w with
  | nil => cases x <;> rfl
  | cons y ys ih => cases y <;> cases x <;> simp [countOnes, ih] <;> omega

theorem countOnes_wordRevSwap (w : List Sym) :
    countOnes (wordRevSwap w) = countTwos w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [wordRevSwap_cons, countOnes_append_singleton, ih]
    cases x <;> simp [symSwap, countTwos]

private theorem invCount_append_singleton (w : List Sym) (x : Sym) :
    invCount (w ++ [x]) = invCount w + (match x with | Sym.one => 0 | Sym.two => countOnes w) := by
  induction w with
  | nil => cases x <;> rfl
  | cons y ys ih =>
    cases y with
    | one =>
      simp only [List.cons_append, invCount, countOnes]
      rw [countTwos_append_singleton, ih]
      cases x <;> simp <;> omega
    | two =>
      simp only [List.cons_append, invCount, countOnes]
      rw [ih]

/-- Bare symbol exchange sends `1212` to `2121`. -/
theorem wordSymSwap_1212_eq_2121 :
    wordSymSwap [Sym.one, Sym.two, Sym.one, Sym.two] = [Sym.two, Sym.one, Sym.two, Sym.one] :=
  rfl

/-- Any observable on bare words invariant under bare symbol exchange `σ` gives the same reading on
`1212` and `2121`. -/
theorem wordSymSwap_invariant_cannot_separate_1212_2121 {O : Type} (R : List Sym → O)
    (hinv : ∀ w, R (wordSymSwap w) = R w) :
    R [Sym.one, Sym.two, Sym.one, Sym.two] = R [Sym.two, Sym.one, Sym.two, Sym.one] :=
  (hinv [Sym.one, Sym.two, Sym.one, Sym.two]).symm

/-- Reversed symbol exchange `τ(w) = rev(σ(w))` leaves `invCount` strictly invariant for all words. -/
theorem invCount_wordRevSwap (w : List Sym) :
    invCount (wordRevSwap w) = invCount w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [wordRevSwap_cons, invCount_append_singleton, ih, countOnes_wordRevSwap]
    cases x <;> simp [symSwap, invCount] <;> omega

/-- Concrete `1212 → 2121` diamond witness showing `τ = rev ∘ σ` fixes endpoints, exchanges
intermediate paths (`2112 ↔ 1221`), preserves `applySwap` moves (`0 ↔ 2`), and lets the
`τ`-invariant internal observable `invCount` distinguish source (`3`) from result (`1`). -/
theorem diamond_1212_revSwap_witness :
    wordRevSwap [Sym.one, Sym.two, Sym.one, Sym.two] = [Sym.one, Sym.two, Sym.one, Sym.two] ∧
    wordRevSwap [Sym.two, Sym.one, Sym.two, Sym.one] = [Sym.two, Sym.one, Sym.two, Sym.one] ∧
    wordRevSwap [Sym.two, Sym.one, Sym.one, Sym.two] = [Sym.one, Sym.two, Sym.two, Sym.one] ∧
    applySwap [Sym.one, Sym.two, Sym.one, Sym.two] 0 = some [Sym.two, Sym.one, Sym.one, Sym.two] ∧
    applySwap (wordRevSwap [Sym.one, Sym.two, Sym.one, Sym.two]) 2 =
      some (wordRevSwap [Sym.two, Sym.one, Sym.one, Sym.two]) ∧
    invCount [Sym.one, Sym.two, Sym.one, Sym.two] = 3 ∧
    invCount [Sym.two, Sym.one, Sym.two, Sym.one] = 1 ∧
    invCount [Sym.one, Sym.two, Sym.one, Sym.two] ≠ invCount [Sym.two, Sym.one, Sym.two, Sym.one] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

#print axioms countOnes_wordRevSwap
#print axioms wordSymSwap_1212_eq_2121
#print axioms wordSymSwap_invariant_cannot_separate_1212_2121
#print axioms invCount_wordRevSwap
#print axioms diamond_1212_revSwap_witness

end ZjhcWitnessedTransitionBridge


