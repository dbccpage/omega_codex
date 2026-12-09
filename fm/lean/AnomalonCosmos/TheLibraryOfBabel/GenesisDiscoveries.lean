import TheAleph.aleph
import TheLibraryOfBabel.DistinctionKernel
import TheLibraryOfBabel.CosmosAssemblyGate

/-!
# Experimental Genesis Discoveries (`TheLibraryOfBabel.GenesisDiscoveries`)

AuthorityEffect: None. GenesisEffect: None.

`Init`-only Core Lean `v4.33.0` formalization of the finite experiments,
countermodels, censuses, and stop boundaries recorded in:

* `experiments/0_u0_u1_genesis_results/01_08_genesis_results_condensed.md`
  (Stages `01_mark-and-reader` through `08_frozen-genesis`)
* `experiments/0_u0_u1_genesis_results/reading_path/` (`00_who_is_in_scope.md`
  through `06_what_the_model_supplies.md` and `check_slices.py`)

This module extends `TheLibraryOfBabel` without duplicating theorems already
housed in `TheAleph.aleph`, `TheLibraryOfBabel.DistinctionKernel`,
`TheLibraryOfBabel.CosmosAssemblyGate`, or `TheLibraryOfBabel.aleph_001`
(`PreGenesis`, `CosmosLadder`, `SN`, `CochainGluing`).

## Terms and scope

A result here holds only on the declared `Terms` in its statement: finite Boolean,
`Fin`, `Nat`, `Int`, and `List` encodings matching the finite witnesses and
censuses reported across Stages `01`–`08` and `check_slices.py`. Zero Mathlib,
zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero custom axioms.
Every non-private declaration is audited by `#print axioms` at the end of this
file.
-/

namespace AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries

open AnomalonCosmos.TheAleph

/-! ## §1. Stage 01 & Reading Path Ch. 00 (`01_mark-and-reader`, `00_who_is_in_scope`) -/

/-- Truth-table encoding of a two-place relation on `Bool` ordered
`(rFF, rFT, rTF, rTT)`. -/
structure BoolRel4 where
  rFF : Bool
  rFT : Bool
  rTF : Bool
  rTT : Bool
  deriving DecidableEq, BEq, Repr

/-- Irreflexivity predicate on `BoolRel4`. -/
def BoolRel4.isIrrefl (r : BoolRel4) : Bool :=
  !r.rFF && !r.rTT

/-- Off-diagonal inhabitedness on `BoolRel4`. -/
def BoolRel4.offDiagInhabited (r : BoolRel4) : Bool :=
  r.rFT || r.rTF

/-- Exhaustive list of all `16` two-place `Bool` relations. -/
def allBoolRels16 : List BoolRel4 :=
  [ ⟨false, false, false, false⟩, ⟨false, false, false, true⟩
  , ⟨false, false, true, false⟩,  ⟨false, false, true, true⟩
  , ⟨false, true, false, false⟩,  ⟨false, true, false, true⟩
  , ⟨false, true, true, false⟩,   ⟨false, true, true, true⟩
  , ⟨true, false, false, false⟩,  ⟨true, false, false, true⟩
  , ⟨true, false, true, false⟩,   ⟨true, false, true, true⟩
  , ⟨true, true, false, false⟩,   ⟨true, true, false, true⟩
  , ⟨true, true, true, false⟩,    ⟨true, true, true, true⟩ ]

/-- Forward asymmetric two-point relation `(0, 1, 0, 0)`. -/
def relD2 : BoolRel4 := ⟨false, true, false, false⟩

/-- Reverse asymmetric two-point relation `(0, 0, 1, 0)`. -/
def relD2Rev : BoolRel4 := ⟨false, false, true, false⟩

/-- Symmetric two-point difference relation `(0, 1, 1, 0)`. -/
def relS2Bool : BoolRel4 := ⟨false, true, true, false⟩

/-- Among all `16` two-place `Bool` relations, enforcing irreflexivity and
off-diagonal inhabitedness selects the three relations `relD2`, `relD2Rev`,
and `relS2Bool` (ordered by reverse, forward, symmetric bits). -/
theorem bool_rel_census_exact :
    allBoolRels16.length = 16 ∧
      allBoolRels16.filter (fun r => r.isIrrefl && r.offDiagInhabited) =
        [relD2Rev, relD2, relS2Bool] := by
  decide

/-- A singleton carrier `Unit` cannot simultaneously satisfy irreflexivity and
inhabitedness. -/
theorem singleton_cannot_be_irrefl_and_inhabited :
    ¬ ∃ R : Unit → Unit → Prop, (∀ x, ¬ R x x) ∧ (∃ x y, R x y) := by
  rintro ⟨R, hirr, x, y, hxy⟩
  have hx : x = () := rfl
  have hy : y = () := rfl
  subst hx
  subst hy
  exact hirr () hxy

/-- Finite scope-coverage carrier modeling `{p, q}` vs `{p, q, z}` (`check_slices.py` Test 1). -/
structure ScopedRecord where
  pVal : Bool
  qVal : Bool
  hasZ : Bool
  zVal : Bool
  deriving DecidableEq, BEq, Repr

/-- Indexed readout restricted to `(p, q)`. -/
def indexedObservation (r : ScopedRecord) : Bool × Bool :=
  (r.pVal, r.qVal)

/-- Count of `false` values across the full carried record (`p`, `q`, plus `z` if present). -/
def falseFiberCount (r : ScopedRecord) : Nat :=
  (if r.pVal then 0 else 1) +
    (if r.qVal then 0 else 1) +
    (if r.hasZ && !r.zVal then 1 else 0)

def recordA : ScopedRecord := ⟨false, true, false, false⟩
def recordB : ScopedRecord := ⟨false, true, true, false⟩

/-- `recordA` (`{p:false, q:true}`) and `recordB` (`{p:false, q:true, z:false}`)
share indexed `(p, q)` readout while differing on total `false`-fiber count
(`1 ≠ 2`), obstructing any total decoder from indexed observations alone. -/
theorem indexed_report_collides_on_false_fiber_count :
    Collision indexedObservation falseFiberCount recordA recordB ∧
      falseFiberCount recordA = 1 ∧
      falseFiberCount recordB = 2 ∧
      ¬ ∃ dec : (Bool × Bool) → Nat, ∀ r, dec (indexedObservation r) = falseFiberCount r := by
  have hcol : Collision indexedObservation falseFiberCount recordA recordB := ⟨rfl, by decide⟩
  exact ⟨hcol, rfl, rfl, collision_blocks_decoder hcol⟩

/-- Nine-bit uplift gate checklist from `owe05_woland_run.py`. -/
structure NineBitUplift where
  exhaustionTrace : Bool
  refusalWitness : Bool
  preservation : Bool
  authorityPreservation : Bool
  generatorTraceability : Bool
  conservativity : Bool
  obstructionResolution : Bool
  minimality : Bool
  replayability : Bool
  deriving DecidableEq, BEq, Repr

def NineBitUplift.bits (u : NineBitUplift) : List Bool :=
  [ u.exhaustionTrace, u.refusalWitness, u.preservation, u.authorityPreservation
  , u.generatorTraceability, u.conservativity, u.obstructionResolution
  , u.minimality, u.replayability ]

def NineBitUplift.passCount (u : NineBitUplift) : Nat :=
  (u.bits.filter id).length

def NineBitUplift.failCount (u : NineBitUplift) : Nat :=
  (u.bits.filter not).length

inductive UpliftVerdict where
  | licensed
  | refusedUnlicensedLift
  deriving DecidableEq, BEq, Repr

def evalNineBitUplift (u : NineBitUplift) : UpliftVerdict :=
  if u.failCount == 0 then .licensed else .refusedUnlicensedLift

inductive Owe05DdcLetter where
  | C
  | I
  | R
  | M
  deriving DecidableEq, BEq, Repr

/-- `add-occurrence-row` candidate check profile in `owe05_woland_run.py`. -/
def owe05CandidateUplift : NineBitUplift :=
  ⟨true, true, true, true, false, false, false, false, false⟩

/-- Recorded DDC trace `[C, I, R, I, M]` for `EP_000000`. -/
def owe05DdcWord : List Owe05DdcLetter :=
  [.C, .I, .R, .I, .M]

/-- The `owe05_woland_run` nine-bit uplift gate records `4` passing bits,
`5` failing bits, terminal `refusedUnlicensedLift`, and length-`5` DDC trace. -/
theorem owe05_nine_bit_gate_refuses_lift :
    owe05CandidateUplift.passCount = 4 ∧
      owe05CandidateUplift.failCount = 5 ∧
      evalNineBitUplift owe05CandidateUplift = .refusedUnlicensedLift ∧
      owe05DdcWord.length = 5 := by
  decide

/-- Integer absolute value helper (used for exact scaled `Phi1` residuals). -/
def absInt (x : Int) : Int :=
  if x < 0 then -x else x

/-- `2×`-scaled L1 residual `|1 - h| + |0 - h|` evaluated at `2 * (h / 2) = h`
over demands `(1, 0)`, so `wirResidual2 h = 2` encodes `Phi1 = 1/1`. -/
def wirResidual2 (h : Int) : Int :=
  absInt (2 - h) + absInt (-h)

theorem wir_constant_decoder_lower_bound :
    (∀ h : Int, 2 ≤ wirResidual2 h) ∧
      wirResidual2 0 = 2 ∧ wirResidual2 1 = 2 ∧ wirResidual2 2 = 2 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro h
  dsimp [wirResidual2, absInt]
  split <;> split <;> omega

/-- Scaled dual witness `y = (1, -1)` satisfies `|y_i| ≤ 1`, `d0* y = 0`,
and `y · omega = 1`, certifying zero coboundary drift and unit pairing. -/
theorem wir_dual_witness_sound :
    absInt 1 ≤ 1 ∧ absInt (-1) ≤ 1 ∧
      ((1 : Int) + (-1) = 0) ∧ ((1 : Int) * 1 + (-1) * 0 = 1) := by
  decide

/-! ## §2. Stage 02 (`02_finite-completion`: `DER-08`, `DER-16419`, `TFQ-0385`, `RT-09`) -/

/-- Minimal finite-completion state over `n` elements with pair requirements `reqs`. -/
structure FiniteCompletionState where
  n : Nat
  reqs : List (Nat × Nat)
  collapsed : Nat → Nat → Bool

/-- Pairs `(i, j)` with `i < j < s.n` that are currently collapsed and not in `s.reqs`. -/
def freshCollapsedPairs (s : FiniteCompletionState) : List (Nat × Nat) :=
  let idxs := List.range s.n
  idxs.flatMap fun i =>
    (idxs.filter fun j =>
      decide (i < j) && s.collapsed i j && !s.reqs.contains (i, j)).map fun j => (i, j)

/-- Reading L initial state `<2, [], [], [], [(0, 1)]>`. -/
def r2lInitial : FiniteCompletionState :=
  ⟨2, [(0, 1)], fun i j => decide (i = 0 ∧ j = 1)⟩

/-- `R2L` has zero fresh collapsed pairs outside `reqs` at round 0 while pair
`(0, 1)` remains collapsed, separating fresh-target exhaustion from completion. -/
theorem r2l_fresh_target_exhaustion_is_not_separation :
    freshCollapsedPairs r2lInitial = [] ∧ r2lInitial.collapsed 0 1 = true := by
  decide

/-- `Fin 2 → Bool` profile used for the `TFQ-0385` erasure countermodel. -/
def preRuleProfile (i : Fin 2) : Bool :=
  decide (i.val = 0)

/-- `TFQ-0385` `ruleAll` transformation making all elements uniform (`true`). -/
def applyRuleAll (_ : Fin 2 → Bool) : Fin 2 → Bool :=
  fun _ => true

/-- Applying `TFQ-0385` `ruleAll` collapses `{true, false}` distinctions down to
a single uniform readout, producing an explicit `Collision` on `Fin 2`. -/
theorem tfq0385_rule_all_erases_separation :
    preRuleProfile ⟨0, by decide⟩ ≠ preRuleProfile ⟨1, by decide⟩ ∧
      Collision (fun i : Fin 2 => applyRuleAll preRuleProfile i)
        preRuleProfile ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  ⟨by decide, ⟨rfl, by decide⟩⟩

/-- Distinct-Boolean class count on `Fin 3 → Bool` (`0`, `1`, or `2`). -/
def boolClassCount (f : Fin 3 → Bool) : Nat :=
  let vs := [f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩]
  (if vs.contains false then 1 else 0) + (if vs.contains true then 1 else 0)

/-- `RT-09` state before unrequested append: class count `2`, `(0, 2)` apart. -/
def rt09Before (x : Fin 3) : Bool :=
  decide (x.val = 0)

/-- `RT-09` state after unrequested append: class count stays `2`, `(0, 2)` re-collapses
while `(1, 2)` separates; `n = 3`, `|Q0| + m = 2` still respects pair bound `2 * 2 ≤ 6`. -/
def rt09After (x : Fin 3) : Bool :=
  decide (x.val = 0 ∨ x.val = 2)

theorem rt09_recollapse_witness :
    boolClassCount rt09Before = 2 ∧
      boolClassCount rt09After = 2 ∧
      rt09Before ⟨0, by decide⟩ ≠ rt09Before ⟨2, by decide⟩ ∧
      rt09After ⟨0, by decide⟩ = rt09After ⟨2, by decide⟩ ∧
      rt09Before ⟨1, by decide⟩ = rt09Before ⟨2, by decide⟩ ∧
      rt09After ⟨1, by decide⟩ ≠ rt09After ⟨2, by decide⟩ ∧
      2 * (1 + 1) ≤ 3 * (3 - 1) := by
  decide

/-! ## §3. Stage 03 & Reading Path Ch. 01 (`03_glyph-growth`: `DER-07`, `TFQ-0514`, `RT-01`) -/

/-- Any single-glyph code over a `2`-symbol alphabet `Fin 2` collides on `3` targets. -/
theorem single_glyph_two_types_collide (f : Fin 3 → Fin 2) :
    ∃ a b : Fin 3, a ≠ b ∧ f a = f b := by
  have h0 : f ⟨0, by decide⟩ = ⟨0, by decide⟩ ∨ f ⟨0, by decide⟩ = ⟨1, by decide⟩ := by
    rcases f ⟨0, by decide⟩ with ⟨v, hv⟩
    cases v with
    | zero => exact Or.inl rfl
    | succ v' =>
      have : v' = 0 := by omega
      subst this
      exact Or.inr rfl
  have h1 : f ⟨1, by decide⟩ = ⟨0, by decide⟩ ∨ f ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
    rcases f ⟨1, by decide⟩ with ⟨v, hv⟩
    cases v with
    | zero => exact Or.inl rfl
    | succ v' =>
      have : v' = 0 := by omega
      subst this
      exact Or.inr rfl
  have h2 : f ⟨2, by decide⟩ = ⟨0, by decide⟩ ∨ f ⟨2, by decide⟩ = ⟨1, by decide⟩ := by
    rcases f ⟨2, by decide⟩ with ⟨v, hv⟩
    cases v with
    | zero => exact Or.inl rfl
    | succ v' =>
      have : v' = 0 := by omega
      subst this
      exact Or.inr rfl
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, h0.trans h1.symm⟩
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, h0.trans h1.symm⟩
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, h0.trans h2.symm⟩
  · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, h1.trans h2.symm⟩
  · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, h1.trans h2.symm⟩
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, h0.trans h2.symm⟩
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, h0.trans h1.symm⟩
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, h0.trans h1.symm⟩

/-- With `3` single-glyph symbols (`2` fresh over `{a}`), all `3` targets separate. -/
theorem single_glyph_three_types_separate :
    ∀ a b : Fin 3, (id : Fin 3 → Fin 3) a = id b → a = b :=
  fun _ _ h => h

/-- On the complete-word length-reader comparison class (`Unit` alphabet `= 0` fresh glyphs),
`[a]`, `[a, a]`, and `[a, a, a]` separate cleanly by word length `1, 2, 3`. -/
theorem complete_word_zero_fresh_glyphs :
    let w1 : List Unit := [()]
    let w2 : List Unit := [(), ()]
    let w3 : List Unit := [(), (), ()]
    w1.length = 1 ∧ w2.length = 2 ∧ w3.length = 3 ∧
      w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 := by
  decide

/-- Erasing word boundaries merges `([()], [(), ()])` and `([(), ()], [()])`
into the same three-glyph stream `[(), (), ()]`. -/
theorem erasing_word_boundaries_collides :
    Collision (fun p : List Unit × List Unit => p.1 ++ p.2) Prod.fst
      ([()], [(), ()]) ([(), ()], [()]) :=
  ⟨rfl, by decide⟩

/-- `RT-01` degenerate zero-weight cost (`phi 1 = 0`). -/
def rt01Weight (arity : Nat) : Nat :=
  if arity = 1 then 0 else arity

def rt01Cost (items : List Nat) : Nat :=
  items.foldl (fun acc a => acc + rt01Weight a) 0

/-- Under `rt01Weight`, `3` arity-`1` items accumulate length `3` at total cost `0`. -/
theorem rt01_zero_weight_separates_at_cost_zero :
    rt01Cost [1, 1, 1] = 0 ∧ [1, 1, 1].length = 3 := by
  decide

/-! ## §4. Stage 04 (`04_read-and-update`: `DER-11`, `TFQ-0519` Keep-ID Retention & `NON_DESCENT`) -/

/-- Minimal `TFQ-0519` filing record retaining `nextId` and keep-citation slots. -/
structure FilingCard where
  nextId : Nat
  livId : Option Nat
  tomId : Option Nat
  deriving DecidableEq, BEq, Repr

/-- Stance-bit summary that erases numerical keep citations (`@0` vs `@1`). -/
structure StanceSummary where
  nextId : Nat
  livStands : Bool
  tomStands : Bool
  bothStand : Bool
  deriving DecidableEq, BEq, Repr

def FilingCard.bothStand (c : FilingCard) : Bool :=
  c.livId.isSome && c.tomId.isSome

def toStanceSummary (c : FilingCard) : StanceSummary :=
  ⟨c.nextId, c.livId.isSome, c.tomId.isSome, c.bothStand⟩

def withdrawLivId (target : Nat) (c : FilingCard) : FilingCard :=
  if c.livId == some target then { c with nextId := c.nextId + 1, livId := none } else c

def cardLiv0Tom1 : FilingCard := ⟨2, some 0, some 1⟩
def cardTom0Liv1 : FilingCard := ⟨2, some 1, some 0⟩

/-- `cardLiv0Tom1` and `cardTom0Liv1` agree on `StanceSummary` while `withdrawLivId 0`
produces opposite `bothStand` outcomes (`false` vs `true`), blocking every summary decoder. -/
theorem stance_bits_lose_citation_collision :
    Collision toStanceSummary (fun c => (withdrawLivId 0 c).bothStand)
        cardLiv0Tom1 cardTom0Liv1 ∧
      withdrawLivId 0 cardLiv0Tom1 = ⟨3, none, some 1⟩ ∧
      withdrawLivId 0 cardTom0Liv1 = ⟨2, some 1, some 0⟩ ∧
      ¬ ∃ dec : StanceSummary → Bool,
          ∀ c, dec (toStanceSummary c) = (withdrawLivId 0 c).bothStand := by
  have hcol :
      Collision toStanceSummary (fun c => (withdrawLivId 0 c).bothStand)
        cardLiv0Tom1 cardTom0Liv1 := ⟨rfl, by decide⟩
  exact ⟨hcol, rfl, rfl, collision_blocks_decoder hcol⟩

/-- Embedding `Bool → Fin 3` onto `{0, 1}` leaving index `2` off-image (`NON_DESCENT`). -/
def embedCard : Bool → Fin 3
  | false => ⟨0, by decide⟩
  | true => ⟨1, by decide⟩

def retractCard : Fin 3 → Option Bool
  | ⟨0, _⟩ => some false
  | ⟨1, _⟩ => some true
  | ⟨2, _⟩ => none

def extDefaultFalse : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false

def extDefaultTrue : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => true

/-- On off-image point `z = 2` (`retractCard z = none`), two total extensions agree on
the image of `embedCard` while taking distinct values at `z`. -/
theorem off_image_non_descent_underdetermined :
    (∀ b, retractCard (embedCard b) = some b) ∧
      retractCard ⟨2, by decide⟩ = none ∧
      (∀ b, extDefaultFalse (embedCard b) = b ∧ extDefaultTrue (embedCard b) = b) ∧
      extDefaultFalse ⟨2, by decide⟩ ≠ extDefaultTrue ⟨2, by decide⟩ := by
  decide

/-! ## §5. Stage 05 & Reading Path Ch. 02 (`05_who-answered`, `02_whose_answer_reached_me`) -/

/-- Boolean wiring record for the single-receiver `BypassContact` grip model. -/
structure BypassHistory where
  matchedOriginal : Bool
  selectedLoaded : Bool
  bypassLoaded : Bool
  flagRaised : Bool
  selectedIsNamedHand : Bool
  selectedIsCurrentSample : Bool
  selectedReleasedByChoice : Bool
  deriving DecidableEq, BEq, Repr

/-- Target answer predicate: selected strand loaded by named hand, current sample, and choice release. -/
def BypassAnswered (h : BypassHistory) : Prop :=
  h.selectedLoaded = true ∧
    h.selectedIsNamedHand = true ∧
    h.selectedIsCurrentSample = true ∧
    h.selectedReleasedByChoice = true

def termCovered (h : BypassHistory) : Prop :=
  h.matchedOriginal = true → h.selectedLoaded = true ∨ h.bypassLoaded = true

def termBypassReported (h : BypassHistory) : Prop :=
  h.bypassLoaded = true → h.flagRaised = true

def termNamed (h : BypassHistory) : Prop :=
  h.selectedLoaded = true → h.selectedIsNamedHand = true

def termCurrent (h : BypassHistory) : Prop :=
  h.selectedLoaded = true → h.selectedIsCurrentSample = true

def termReleasedByChoice (h : BypassHistory) : Prop :=
  h.selectedLoaded = true → h.selectedReleasedByChoice = true

def BypassTermsAll (h : BypassHistory) : Prop :=
  termCovered h ∧ termBypassReported h ∧ termNamed h ∧ termCurrent h ∧ termReleasedByChoice h

def LooksLive (h : BypassHistory) : Prop :=
  h.matchedOriginal = true ∧ h.flagRaised = false ∧ ¬ BypassAnswered h

/-- Soundness of a quiet matched bypass under the five `BypassTermsAll` conditions. -/
theorem bypass_quiet_sound (h : BypassHistory)
    (ht : BypassTermsAll h) (hm : h.matchedOriginal = true) (hf : h.flagRaised = false) :
    BypassAnswered h := by
  rcases ht with ⟨hcov, hbyp, hnam, hcur, hrel⟩
  have hsel : h.selectedLoaded = true := by
    cases hcov hm with
    | inl hs => exact hs
    | inr hb =>
      have hflag : h.flagRaised = true := hbyp hb
      exact absurd (hf.symm.trans hflag) Bool.false_ne_true
  exact ⟨hsel, hnam hsel, hcur hsel, hrel hsel⟩

def liveHist : BypassHistory := ⟨true, true, false, false, true, true, true⟩
def servoHist : BypassHistory := ⟨true, false, true, true, true, true, true⟩
def unaccountedPathHist : BypassHistory := ⟨true, false, false, false, true, true, true⟩
def replayHist : BypassHistory := ⟨true, false, true, false, false, false, false⟩
def tappedHist : BypassHistory := ⟨true, true, false, false, false, true, true⟩
def earlierStrokeHist : BypassHistory := ⟨true, true, false, false, true, false, true⟩
def cueStrokeHist : BypassHistory := ⟨true, true, false, false, true, true, false⟩
def idleHist : BypassHistory := ⟨false, false, false, false, true, true, true⟩
def livePlusBypassMotorHist : BypassHistory := ⟨true, true, true, true, true, true, true⟩

/-- `liveHist` and `servoHist` satisfy `BypassTermsAll` and share `matchedOriginal = true`,
while separating on `BypassAnswered` (`true` vs `false`) and `flagRaised` (`false` vs `true`). -/
theorem bypass_live_vs_servo_collision :
    BypassTermsAll liveHist ∧ BypassTermsAll servoHist ∧
      liveHist.matchedOriginal = servoHist.matchedOriginal ∧
      BypassAnswered liveHist ∧ ¬ BypassAnswered servoHist ∧
      liveHist.flagRaised = false ∧ servoHist.flagRaised = true := by
  refine ⟨?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_, rfl, rfl⟩
  · exact ⟨fun _ => Or.inl rfl, fun h => Bool.noConfusion h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  · intro ⟨h, _⟩
    exact Bool.noConfusion h

/-- Independence of all five `BypassTermsAll` fields: removing any one field creates
a `LooksLive` non-answer that still satisfies the remaining four fields. -/
theorem bypass_five_term_independence :
    (LooksLive unaccountedPathHist ∧ ¬ termCovered unaccountedPathHist ∧
      termBypassReported unaccountedPathHist ∧ termNamed unaccountedPathHist ∧
      termCurrent unaccountedPathHist ∧ termReleasedByChoice unaccountedPathHist) ∧
    (LooksLive replayHist ∧ ¬ termBypassReported replayHist ∧
      termCovered replayHist ∧ termNamed replayHist ∧
      termCurrent replayHist ∧ termReleasedByChoice replayHist) ∧
    (LooksLive tappedHist ∧ ¬ termNamed tappedHist ∧
      termCovered tappedHist ∧ termBypassReported tappedHist ∧
      termCurrent tappedHist ∧ termReleasedByChoice tappedHist) ∧
    (LooksLive earlierStrokeHist ∧ ¬ termCurrent earlierStrokeHist ∧
      termCovered earlierStrokeHist ∧ termBypassReported earlierStrokeHist ∧
      termNamed earlierStrokeHist ∧ termReleasedByChoice earlierStrokeHist) ∧
    (LooksLive cueStrokeHist ∧ ¬ termReleasedByChoice cueStrokeHist ∧
      termCovered cueStrokeHist ∧ termBypassReported cueStrokeHist ∧
      termNamed cueStrokeHist ∧ termCurrent cueStrokeHist) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl, fun ⟨h, _⟩ => Bool.noConfusion h⟩, ?_,
      fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    intro hcov
    cases hcov rfl with
    | inl h => exact Bool.noConfusion h
    | inr h => exact Bool.noConfusion h
  · refine ⟨⟨rfl, rfl, fun ⟨h, _⟩ => Bool.noConfusion h⟩, ?_,
      fun _ => Or.inr rfl, fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    intro hbyp
    exact Bool.noConfusion (hbyp rfl)
  · refine ⟨⟨rfl, rfl, fun ⟨_, h, _⟩ => Bool.noConfusion h⟩, ?_,
      fun _ => Or.inl rfl, fun h => Bool.noConfusion h,
      fun _ => rfl, fun _ => rfl⟩
    intro hnam
    exact Bool.noConfusion (hnam rfl)
  · refine ⟨⟨rfl, rfl, fun ⟨_, _, h, _⟩ => Bool.noConfusion h⟩, ?_,
      fun _ => Or.inl rfl, fun h => Bool.noConfusion h,
      fun _ => rfl, fun _ => rfl⟩
    intro hcur
    exact Bool.noConfusion (hcur rfl)
  · refine ⟨⟨rfl, rfl, fun ⟨_, _, _, h⟩ => Bool.noConfusion h⟩, ?_,
      fun _ => Or.inl rfl, fun h => Bool.noConfusion h,
      fun _ => rfl, fun _ => rfl⟩
    intro hrel
    exact Bool.noConfusion (hrel rfl)

/-- A quiet flag without a matched original does not warrant `BypassAnswered` (`idleHist`). -/
theorem bypass_flag_alone_fails :
    BypassTermsAll idleHist ∧ idleHist.flagRaised = false ∧
      idleHist.matchedOriginal = false ∧ ¬ BypassAnswered idleHist := by
  refine ⟨⟨fun hm => Bool.noConfusion hm, fun hb => Bool.noConfusion hb,
    fun hs => Bool.noConfusion hs, fun hs => Bool.noConfusion hs, fun hs => Bool.noConfusion hs⟩,
    rfl, rfl, fun ⟨hs, _⟩ => Bool.noConfusion hs⟩

/-- Both a live stroke plus bypass motor and a pure servo raise the bypass flag,
giving opposite answers at `flagRaised = true`. -/
theorem bypass_raised_flag_is_ambiguous :
    BypassTermsAll livePlusBypassMotorHist ∧ BypassTermsAll servoHist ∧
      livePlusBypassMotorHist.matchedOriginal = true ∧ servoHist.matchedOriginal = true ∧
      livePlusBypassMotorHist.flagRaised = true ∧ servoHist.flagRaised = true ∧
      BypassAnswered livePlusBypassMotorHist ∧ ¬ BypassAnswered servoHist := by
  refine ⟨⟨fun _ => Or.inl rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    ⟨fun _ => Or.inr rfl, fun _ => rfl, fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩,
    rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h, _⟩ => Bool.noConfusion h⟩

/-- Four-occupant `PartnerOrbitCoverage` countermodel `(component, parity) : Bool × Bool`. -/
def partnerStep (p : Bool × Bool) : Bool × Bool :=
  (p.1, !p.2)

def orbitReport (p : Bool × Bool) : Bool :=
  p.2

def orbitIter : Nat → Bool × Bool → Bool × Bool
  | 0, p => p
  | n + 1, p => partnerStep (orbitIter n p)

private theorem orbitIter_fst_false (n : Nat) :
    (orbitIter n (false, false)).1 = false := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

/-- Starting at anchor `(false, false)`, every iterate remains in component `false`
while matching `[false, true]` parity walks, leaving `(true, false)` and `(true, true)` unreachable. -/
theorem partner_orbit_misses_second_component :
    (∀ n, (orbitIter n (false, false)).1 = false) ∧
      orbitReport (orbitIter 0 (false, false)) = false ∧
      orbitReport (orbitIter 1 (false, false)) = true ∧
      (∀ n, orbitIter n (false, false) ≠ (true, false)) ∧
      (∀ n, orbitIter n (false, false) ≠ (true, true)) := by
  refine ⟨orbitIter_fst_false, rfl, rfl, ?_, ?_⟩
  · intro n h
    have hf : (orbitIter n (false, false)).1 = false := orbitIter_fst_false n
    rw [h] at hf
    exact Bool.noConfusion hf
  · intro n h
    have hf : (orbitIter n (false, false)).1 = false := orbitIter_fst_false n
    rw [h] at hf
    exact Bool.noConfusion hf

/-! ## §6. Stage 06 (`06_woland-receipt`: `DER-11`, `DER-370`, 16-History Census & Execution Gates) -/

/-- Exact 16 archived history identifiers from `decision_memory` + `wrong_reference`. -/
inductive WolandHistoryId where
  | current
  | livReendorses
  | concernOnly
  | missingAck
  | livWithdraws
  | bothWithdraw
  | bothThenLiv
  | grantRevoked
  | wrongTarget
  | sharedAllowance
  | badEvidence
  | wrongReference
  | questionRevision
  | candidateChanges
  | sourceChanges
  | policyChanges
  deriving DecidableEq, BEq, Repr

def allWolandHistories : List WolandHistoryId :=
  [ .current, .livReendorses, .concernOnly, .missingAck
  , .livWithdraws, .bothWithdraw, .bothThenLiv, .grantRevoked
  , .wrongTarget, .sharedAllowance, .badEvidence, .wrongReference
  , .questionRevision, .candidateChanges, .sourceChanges, .policyChanges ]

inductive ReplayVerdict where
  | verified
  | invalidateAndRecheck
  deriving DecidableEq, BEq, Repr

inductive ExecutionOutcome where
  | applied
  | withheld
  | revisionRequired
  | invalidated
  deriving DecidableEq, BEq, Repr

def wolandVerdict : WolandHistoryId → ReplayVerdict
  | .candidateChanges | .sourceChanges | .policyChanges => .invalidateAndRecheck
  | _ => .verified

def writesAppliedRecord : WolandHistoryId → Bool
  | .current | .livReendorses | .concernOnly | .missingAck => true
  | _ => false

/-- Across all `16` archived histories, `13` return `verified`, `3` return
`invalidateAndRecheck`, only `4` write `applied-test-record`, and `9` return
`verified` without writing (`4 * 9 = 36` label-equal, effect-opposite pairs). -/
theorem woland_16_history_census :
    allWolandHistories.length = 16 ∧
      (allWolandHistories.filter (fun h => wolandVerdict h == .verified)).length = 13 ∧
      (allWolandHistories.filter (fun h => wolandVerdict h == .invalidateAndRecheck)).length = 3 ∧
      (allWolandHistories.filter writesAppliedRecord).length = 4 ∧
      (allWolandHistories.filter (fun h => wolandVerdict h == .verified && !writesAppliedRecord h)).length = 9 ∧
      ((allWolandHistories.filter (fun h => wolandVerdict h == .verified && writesAppliedRecord h)).length *
        (allWolandHistories.filter (fun h => wolandVerdict h == .verified && !writesAppliedRecord h)).length = 36) := by
  decide

/-- `current` and `wrongReference` collide under `wolandVerdict` vs `writesAppliedRecord`. -/
theorem woland_verified_collides_with_write :
    Collision wolandVerdict writesAppliedRecord .current .wrongReference ∧
      ¬ ∃ dec : ReplayVerdict → Bool, ∀ h, dec (wolandVerdict h) = writesAppliedRecord h := by
  have hcol : Collision wolandVerdict writesAppliedRecord .current .wrongReference := ⟨rfl, by decide⟩
  exact ⟨hcol, collision_blocks_decoder hcol⟩

/-- Execution-gate decision matching Stage 06 ref/grant/keeps/target/revision/budget rules. -/
def evalExecGate (refMatchesBytes grantLive bothEndorse targetMatches revisionGrant : Bool)
    (requests : List Nat) (budgetCap : Nat) : ExecutionOutcome :=
  if !refMatchesBytes || !grantLive || !bothEndorse || !targetMatches then
    .withheld
  else if revisionGrant then
    .revisionRequired
  else if requests.foldl (· + ·) 0 ≤ budgetCap then
    .applied
  else
    .withheld

inductive AckReconcileStatus where
  | reconciled
  | unresolved
  deriving DecidableEq, BEq, Repr

def reconcilePayload (disk expected : List Nat) : AckReconcileStatus :=
  if disk == expected then .reconciled else .unresolved

/-- Stage 06 execution-gate controls: `concern_only` vs `question_revision`,
`wrong_reference`/`bad_evidence`, `grant_revoked`, `[2, 2] > 3`, and `missing_ack`. -/
theorem woland_execution_gate_controls :
    evalExecGate true true true true false [2] 3 = .applied ∧
      evalExecGate true true true true true [2] 3 = .revisionRequired ∧
      evalExecGate false true true true false [2] 3 = .withheld ∧
      evalExecGate true false true true false [2] 3 = .withheld ∧
      evalExecGate true true true true false [2, 2] 3 = .withheld ∧
      reconcilePayload [2] [2] = .reconciled ∧
      reconcilePayload [2] [1] = .unresolved := by
  decide

/-! ## §7. Stage 07 (`07_mub-leaf`: Seed `2312` 16-Leaf Coordinate Projections & Enclosure) -/

/-- Four-bit address `(b1, b2, b3, b4)` in MSB-to-LSB order for seed `2312`. -/
abbrev Bit4 : Type := Bool × Bool × Bool × Bool

def allBit4 : List Bit4 :=
  [ (false, false, false, false), (false, false, false, true)
  , (false, false, true, false),  (false, false, true, true)
  , (false, true, false, false),  (false, true, false, true)
  , (false, true, true, false),   (false, true, true, true)
  , (true, false, false, false),  (true, false, false, true)
  , (true, false, true, false),   (true, false, true, true)
  , (true, true, false, false),   (true, true, false, true)
  , (true, true, true, false),    (true, true, true, true) ]

/-- Exact `CLASSIFIED` leaf counts recorded for seed `2312` (`0` when `b3 = false`;
`[4, 1, 4, 4, 2, 4, 2, 2]` across `b3 = true` leaves in lexicographic order). -/
def b2312ClassifiedCount : Bit4 → Nat
  | (false, false, true, false) => 4
  | (false, false, true, true)  => 1
  | (false, true, true, false)  => 4
  | (false, true, true, true)   => 4
  | (true, false, true, false)  => 2
  | (true, false, true, true)   => 4
  | (true, true, true, false)   => 2
  | (true, true, true, true)    => 2
  | _ => 0

def b2312Verdict (a : Bit4) : Bool :=
  decide (0 < b2312ClassifiedCount a)

def projectBit4 (mask a : Bit4) : Bit4 :=
  (mask.1 && a.1, mask.2.1 && a.2.1, mask.2.2.1 && a.2.2.1, mask.2.2.2 && a.2.2.2)

def maskFiberConstant (mask : Bit4) : Bool :=
  allBit4.all fun a =>
    allBit4.all fun b =>
      !(projectBit4 mask a == projectBit4 mask b) || (b2312Verdict a == b2312Verdict b)

/-- Seed `2312` census totals: `23` `CLASSIFIED`, `28 + 164 = 192` `EXCLUDED`, `215` total,
and exactly `8` of `16` coordinate projection masks are fiber-constant for `b2312Verdict`. -/
theorem b2312_total_classified_and_census :
    allBit4.foldl (fun acc a => acc + b2312ClassifiedCount a) 0 = 23 ∧
      28 + 164 = 192 ∧
      192 + 23 = 215 ∧
      (allBit4.filter maskFiberConstant).length = 8 := by
  decide

/-- A 4-bit coordinate mask recovers `b2312Verdict` iff it retains `b3` (`mask.2.2.1`). -/
theorem b2312_projection_mask_iff_keeps_b3 (mask : Bit4) :
    maskFiberConstant mask = mask.2.2.1 := by
  rcases mask with ⟨m1, m2, m3, m4⟩
  cases m1 <;> cases m2 <;> cases m3 <;> cases m4 <;> decide

/-- Every coordinate mask dropping `b3` merges `0000` (`false`) and `0010` (`true`). -/
theorem b2312_dropping_b3_collides_0000_0010 (mask : Bit4) (hdrop : mask.2.2.1 = false) :
    Collision (projectBit4 mask) b2312Verdict
      (false, false, false, false) (false, false, true, false) := by
  refine ⟨?_, by decide⟩
  rcases mask with ⟨m1, m2, m3, m4⟩
  dsimp at hdrop
  subst hdrop
  rfl

/-- `0010` (`4` `CLASSIFIED`) and `0011` (`1` `CLASSIFIED`) share `b2312Verdict = true`
while differing on `CLASSIFIED` multiplicity (`4 ≠ 1`), blocking count recovery from verdicts. -/
theorem b2312_multiplicity_collision_0010_0011 :
    Collision b2312Verdict b2312ClassifiedCount
      (false, false, true, false) (false, false, true, true) ∧
      b2312ClassifiedCount (false, false, true, false) = 4 ∧
      b2312ClassifiedCount (false, false, true, true) = 1 ∧
      ¬ ∃ dec : Bool → Nat, ∀ a, dec (b2312Verdict a) = b2312ClassifiedCount a := by
  have hcol :
      Collision b2312Verdict b2312ClassifiedCount
        (false, false, true, false) (false, false, true, true) := ⟨rfl, by decide⟩
  exact ⟨hcol, rfl, rfl, collision_blocks_decoder hcol⟩

/-- Closed-cell enclosure control (`h = R - r > 0` and `h^2 > dSq`) against shared leaf address. -/
structure ClosedCellRecord where
  addr : Bit4
  outerR : Nat
  innerR : Nat
  distSq : Nat
  deriving DecidableEq, BEq, Repr

def cellContained (c : ClosedCellRecord) : Bool :=
  decide (c.innerR < c.outerR ∧ c.distSq < (c.outerR - c.innerR) * (c.outerR - c.innerR))

/-- Halving `outerR` or setting `outerR = innerR` defeats `cellContained` while leaving
leaf address `0000` unchanged. -/
theorem b2312_enclosure_control_defeated :
    let cGood : ClosedCellRecord := ⟨(false, false, false, false), 10, 3, 40⟩
    let cHalved : ClosedCellRecord := ⟨(false, false, false, false), 5, 3, 40⟩
    let cEqual : ClosedCellRecord := ⟨(false, false, false, false), 3, 3, 40⟩
    cellContained cGood = true ∧
      cellContained cHalved = false ∧
      cellContained cEqual = false ∧
      Collision ClosedCellRecord.addr cellContained cGood cHalved :=
  ⟨by decide, by decide, by decide, ⟨rfl, by decide⟩⟩

/-! ## §8. Stage 08 (`08_frozen-genesis`: `DER-9304` Concrete Carrier vs Open General Converse) -/

/-- Swap involution on `{false, true}^2` corresponding to `swap01` on `arb = (0, 1)`. -/
def swap01 (p : Bool × Bool) : Bool × Bool :=
  (!p.1, !p.2)

def arbEdge : Bool × Bool :=
  (false, true)

theorem der9304_one_rename_does_not_return :
    swap01 arbEdge ≠ arbEdge := by
  decide

theorem der9304_two_renames_return (p : Bool × Bool) :
    swap01 (swap01 p) = p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem der9304_size_unchanged_under_swap (xs : List (Bool × Bool)) :
    (xs.map swap01).length = xs.length :=
  List.length_map swap01

/-- Concrete carrier size growth under adding `(1, 0)` to `[(0, 1)]` (`+1` element, `0` removed). -/
theorem der9304_concrete_size_gap :
    let base := [arbEdge]
    let grown := [arbEdge, swap01 arbEdge]
    grown.length = base.length + 1 ∧ ∀ x ∈ base, x ∈ grown := by
  decide

/-- Explicit open obligation categories from `DER-9304` (`08_frozen-genesis`). -/
inductive Der9304Obligation where
  | onlyIfCarryingMap
  | generalMergeConverse
  | secondCostHelpers11
  | secondRenameHelpers9
  | h3SeedBaseSecond
  | rustCurrentReceipt
  deriving DecidableEq, BEq, Repr

inductive FrontierObligationStatus where
  | openObligation
  | verifiedExternally
  deriving DecidableEq, BEq, Repr

def der9304ObligationStatus (_ : Der9304Obligation) : FrontierObligationStatus :=
  .openObligation

theorem der9304_open_obligations_stay_open (o : Der9304Obligation) :
    der9304ObligationStatus o = .openObligation :=
  rfl

/-! ## §9. Reading Path Ch. 03–06 Finite Controls (`check_slices.py` Tests 2–6) -/

inductive GluingShape where
  | edge
  | triangle
  | square
  | selfLink
  deriving DecidableEq, BEq, Repr

def gluingVertices : GluingShape → List Nat
  | .edge => [0, 1]
  | .triangle => [0, 1, 2]
  | .square => [0, 1, 2, 3]
  | .selfLink => [0]

def gluingEdges : GluingShape → List (Nat × Nat)
  | .edge => [(0, 1)]
  | .triangle => [(0, 1), (1, 2), (2, 0)]
  | .square => [(0, 1), (1, 2), (2, 3), (3, 0)]
  | .selfLink => [(0, 0)]

def gluingDistinctFilling (s : GluingShape) : Bool :=
  (gluingEdges s).all fun e => decide (e.1 ≠ e.2)

private def allBitAssignments : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let rest := allBitAssignments n
    (rest.map (false :: ·)) ++ (rest.map (true :: ·))

private def colorAt (c : List Bool) (v : Nat) : Bool :=
  (c[v]?).getD false

def gluingTwoColorable (s : GluingShape) : Bool :=
  let vs := gluingVertices s
  let es := gluingEdges s
  (allBitAssignments vs.length).any fun col =>
    es.all fun e => colorAt col e.1 != colorAt col e.2

private def neighborsOf (es : List (Nat × Nat)) (v : Nat) : List Nat :=
  (es.foldl (fun acc e =>
    let acc1 := if e.1 == v && !acc.contains e.2 then acc ++ [e.2] else acc
    if e.2 == v && !acc1.contains e.1 then acc1 ++ [e.1] else acc1) [])

def gluingFreePartner (s : GluingShape) : Bool :=
  let vs := gluingVertices s
  let es := gluingEdges s
  vs.all fun v =>
    let ns := neighborsOf es v
    ns.length == 1 && !ns.contains v

/-- Exact separation of distinct filling, shared 2-coloring, and shared free partner
across `edge`, `triangle`, `square`, and `selfLink` (`check_slices.py` Test 2). -/
theorem gluing_three_axes_separated :
    (gluingDistinctFilling .edge, gluingTwoColorable .edge, gluingFreePartner .edge) = (true, true, true) ∧
      (gluingDistinctFilling .triangle, gluingTwoColorable .triangle, gluingFreePartner .triangle) = (true, false, false) ∧
      (gluingDistinctFilling .square, gluingTwoColorable .square, gluingFreePartner .square) = (true, true, false) ∧
      (gluingDistinctFilling .selfLink, gluingTwoColorable .selfLink, gluingFreePartner .selfLink) = (false, false, false) := by
  decide

/-- Three-vertex `C^0` carrier for Reading Path Ch. 03B anchor transport (`DER-52`). -/
abbrev C0Tri : Type := Int × Int × Int

def unanchoredDiff (c : C0Tri) : C0Tri :=
  (c.2.1 - c.1, c.2.2 - c.2.1, c.1 - c.2.2)

def valueAtZero (c : C0Tri) : Int :=
  c.1

def anchoredReport (c : C0Tri) : Int × C0Tri :=
  (valueAtZero c, unanchoredDiff c)

/-- `[0, 0, 0]` and `[1, 1, 1]` share `[0, 0, 0]` unanchored edge differences while
differing on `valueAtZero` (`0 ≠ 1`), resolved once anchored. -/
theorem unanchored_c1_collides_on_value_at_zero :
    Collision unanchoredDiff valueAtZero (0, 0, 0) (1, 1, 1) ∧
      anchoredReport (0, 0, 0) ≠ anchoredReport (1, 1, 1) ∧
      ¬ ∃ dec : C0Tri → Int, ∀ c, dec (unanchoredDiff c) = valueAtZero c := by
  have hcol : Collision unanchoredDiff valueAtZero (0, 0, 0) (1, 1, 1) := ⟨rfl, by decide⟩
  exact ⟨hcol, by decide, collision_blocks_decoder hcol⟩

/-- Reading Path Ch. 04 (`check_slices.py` Test 3): three pairwise-overlapping team rows
`{0, 1}`, `{1, 2}`, `{0, 2}` with empty triple intersection resolved by 1 tag bit. -/
def teamAllowed (team candidate : Fin 3) : Bool :=
  match team.val, candidate.val with
  | 0, 0 | 0, 1 => true
  | 1, 1 | 1, 2 => true
  | 2, 0 | 2, 2 => true
  | _, _ => false

def tagDecoder (bit : Bool) : Fin 3 :=
  if bit then ⟨0, by decide⟩ else ⟨1, by decide⟩

theorem three_teams_pairwise_nonempty_triple_empty :
    (∃ c, teamAllowed ⟨0, by decide⟩ c = true ∧ teamAllowed ⟨1, by decide⟩ c = true) ∧
      (∃ c, teamAllowed ⟨1, by decide⟩ c = true ∧ teamAllowed ⟨2, by decide⟩ c = true) ∧
      (∃ c, teamAllowed ⟨0, by decide⟩ c = true ∧ teamAllowed ⟨2, by decide⟩ c = true) ∧
      ¬ ∃ c, teamAllowed ⟨0, by decide⟩ c = true ∧
        teamAllowed ⟨1, by decide⟩ c = true ∧ teamAllowed ⟨2, by decide⟩ c = true := by
  refine ⟨⟨⟨1, by decide⟩, rfl, rfl⟩, ⟨⟨2, by decide⟩, rfl, rfl⟩, ⟨⟨0, by decide⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨c, h0, h1, h2⟩
  rcases c with ⟨v, hv⟩
  cases v with
  | zero => exact Bool.noConfusion h1
  | succ v1 =>
    cases v1 with
    | zero => exact Bool.noConfusion h2
    | succ v2 =>
      cases v2 with
      | zero => exact Bool.noConfusion h0
      | succ _ => omega

theorem one_bit_tag_resolves_three_teams :
    teamAllowed ⟨0, by decide⟩ (tagDecoder false) = true ∧
      teamAllowed ⟨1, by decide⟩ (tagDecoder false) = true ∧
      teamAllowed ⟨2, by decide⟩ (tagDecoder true) = true := by
  decide

/-- Sign integer encoding (`false ↦ 1`, `true ↦ -1`) for Ch. 05 gauge/sign holonomy. -/
def sInt (b : Bool) : Int :=
  if b then -1 else 1

/-- Exhaustive `64`-case sign-frame invariance (`check_slices.py` Test 4): every sign frame
`g` preserves the 3-edge loop product `s0 * s1 * s2`, and traversing twice returns to `+1`. -/
theorem sign_frame_change_preserves_loop_holonomy (s0 s1 s2 g0 g1 g2 : Bool) :
    let c0 := sInt g0 * sInt s0 * sInt g1
    let c1 := sInt g1 * sInt s1 * sInt g2
    let c2 := sInt g2 * sInt s2 * sInt g0
    c0 * c1 * c2 = sInt s0 * sInt s1 * sInt s2 ∧
      (c0 * c1 * c2) * (c0 * c1 * c2) = 1 := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases g0 <;> cases g1 <;> cases g2 <;> decide

def allMasks3 : List (Bool × Bool × Bool) :=
  [ (false, false, false), (true, false, false), (false, true, false), (false, false, true)
  , (true, true, false),   (true, false, true),  (false, true, true),  (true, true, true) ]

/-- Product over signs `(1, 1, -1)` under flipping edges marked `true` in `e`. -/
def applyNegTriEdit (e : Bool × Bool × Bool) : Int :=
  (if e.1 then -1 else 1) * (if e.2.1 then -1 else 1) * (if e.2.2 then 1 else -1)

def editCost (p1 p2 p3 : Nat) (e : Bool × Bool × Bool) : Nat :=
  (if e.1 then p1 else 0) + (if e.2.1 then p2 else 0) + (if e.2.2 then p3 else 0)

def successfulNegTriEdits : List (Bool × Bool × Bool) :=
  allMasks3.filter fun e => applyNegTriEdit e == 1

/-- Among all `8` edit subsets on `(+, +, -)`, exact `4` yield holonomy `+1`, and
price tables `(1, 2, 3)` vs `(3, 2, 1)` tie on optimal cost `1` while selecting
disjoint unique optimal repairs (`edge 1` vs `edge 3`, `check_slices.py` Test 5). -/
theorem priced_negative_triangle_repairs :
    allMasks3.length = 8 ∧
      successfulNegTriEdits =
        [(true, false, false), (false, true, false), (false, false, true), (true, true, true)] ∧
      editCost 1 2 3 (true, false, false) = 1 ∧
      (∀ e ∈ successfulNegTriEdits, e ≠ (true, false, false) → 1 < editCost 1 2 3 e) ∧
      editCost 3 2 1 (false, false, true) = 1 ∧
      (∀ e ∈ successfulNegTriEdits, e ≠ (false, false, true) → 1 < editCost 3 2 1 e) := by
  decide

/-- Reading Path Ch. 06 (`check_slices.py` Test 6): `2 * free` and `2 * spring` Hamiltonians. -/
def freeH2 (_q p : Int) : Int :=
  p * p

def springH2 (q p : Int) : Int :=
  q * q + p * p

/-- `4×`-scaled centered velocity difference on `H = H2 / 2` matches exact `(dq/dt, dp/dt) * 4`. -/
def centeredVel4 (H2 : Int → Int → Int) (q p : Int) : Int × Int :=
  (H2 q (p + 1) - H2 q (p - 1), -(H2 (q + 1) p - H2 (q - 1) p))

/-- At shared point `(q, p) = (1, 0)`, `free` has scaled velocity `(0, 0)` while `spring`
has scaled velocity `(0, -4)` (encoding exact `(0, 0)` vs `(0, -1)`). -/
theorem hamiltonian_shared_point_velocity_split :
    centeredVel4 freeH2 1 0 = (0, 0) ∧ centeredVel4 springH2 1 0 = (0, -4) := by
  decide

/-- Unit regular tetrahedron squared face-median altitude `3/4` and inner product `1/4`
yield exact cross-multiplied dihedral cosine `1/3` (`check_slices.py` Test 6). -/
theorem unit_tetrahedron_dihedral_cosine_exact :
    let radSqN : Int := 3
    let radSqD : Int := 4
    let radDotN : Int := 1
    let radDotD : Int := 4
    radDotN * radSqD * 3 = radSqN * radDotD * 1 := by
  decide

/-- Exact integer numerators of `3^n * T_n(1/3)` from the Chebyshev recurrence
`T_{n+1}(x) = 2x T_n(x) - T_{n-1}(x)` multiplied by `3^{n+1}` (`2 * num_n - 9 * num_{n-1}`). -/
def chebThirdNum : Nat → Int
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * chebThirdNum (n + 1) - 9 * chebThirdNum n

theorem unit_tetrahedron_dihedral_multiples_exact :
    chebThirdNum 0 = 1 ∧ chebThirdNum 1 = 1 ∧ chebThirdNum 2 = -7 ∧
      chebThirdNum 3 = -23 ∧ chebThirdNum 4 = 17 ∧ chebThirdNum 5 = 241 := by
  decide

/-- External obligations kept open past Reading Path Ch. 06 (`ANA-005+`). -/
inductive WdpExternalSupplyObligation where
  | continuumCalibration
  | ana005Convergence
  | physicalGripBinding
  deriving DecidableEq, BEq, Repr

def wdpExternalSupplyStatus (_ : WdpExternalSupplyObligation) : FrontierObligationStatus :=
  .openObligation

theorem wdp_stop_boundary_stays_open (o : WdpExternalSupplyObligation) :
    wdpExternalSupplyStatus o = .openObligation :=
  rfl

/-- Master summary uniting the mechanized finite results across Stages `01`–`08`
and Reading Path Chapters `00`–`06`. -/
theorem genesis_discoveries_master_summary :
    (allBoolRels16.length = 16 ∧
      allBoolRels16.filter (fun r => r.isIrrefl && r.offDiagInhabited) =
        [relD2Rev, relD2, relS2Bool]) ∧
    (owe05CandidateUplift.passCount = 4 ∧
      owe05CandidateUplift.failCount = 5 ∧
      evalNineBitUplift owe05CandidateUplift = .refusedUnlicensedLift) ∧
    (freshCollapsedPairs r2lInitial = [] ∧ r2lInitial.collapsed 0 1 = true) ∧
    (rt01Cost [1, 1, 1] = 0 ∧ [1, 1, 1].length = 3) ∧
    (∀ mask : Bit4, maskFiberConstant mask = mask.2.2.1) ∧
    (allWolandHistories.length = 16 ∧
      (allWolandHistories.filter (fun h => wolandVerdict h == .verified)).length = 13 ∧
      (allWolandHistories.filter writesAppliedRecord).length = 4) ∧
    ((gluingDistinctFilling .square, gluingTwoColorable .square, gluingFreePartner .square) =
      (true, true, false)) ∧
    (centeredVel4 freeH2 1 0 = (0, 0) ∧ centeredVel4 springH2 1 0 = (0, -4)) ∧
    (∀ o : Der9304Obligation, der9304ObligationStatus o = .openObligation) ∧
    (∀ o : WdpExternalSupplyObligation, wdpExternalSupplyStatus o = .openObligation) := by
  refine ⟨bool_rel_census_exact, ?_, r2l_fresh_target_exhaustion_is_not_separation,
    rt01_zero_weight_separates_at_cost_zero, b2312_projection_mask_iff_keeps_b3, ?_,
    gluing_three_axes_separated.2.2.1, hamiltonian_shared_point_velocity_split,
    der9304_open_obligations_stay_open, wdp_stop_boundary_stays_open⟩
  · exact ⟨owe05_nine_bit_gate_refuses_lift.1, owe05_nine_bit_gate_refuses_lift.2.1,
      owe05_nine_bit_gate_refuses_lift.2.2.1⟩
  · exact ⟨woland_16_history_census.1, woland_16_history_census.2.1,
      woland_16_history_census.2.2.2.1⟩

end AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries

/-! ## §10. Axiom Report (Exhaustive, One Entry per Non-Private Declaration) -/

#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.BoolRel4
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.BoolRel4.isIrrefl
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.BoolRel4.offDiagInhabited
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.allBoolRels16
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.relD2
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.relD2Rev
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.relS2Bool
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.bool_rel_census_exact
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.singleton_cannot_be_irrefl_and_inhabited
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.ScopedRecord
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.indexedObservation
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.falseFiberCount
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.recordA
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.recordB
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.indexed_report_collides_on_false_fiber_count
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.NineBitUplift
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.NineBitUplift.bits
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.NineBitUplift.passCount
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.NineBitUplift.failCount
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.UpliftVerdict
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.evalNineBitUplift
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.Owe05DdcLetter
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.owe05CandidateUplift
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.owe05DdcWord
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.owe05_nine_bit_gate_refuses_lift
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.absInt
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.wirResidual2
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.wir_constant_decoder_lower_bound
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.wir_dual_witness_sound
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.FiniteCompletionState
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.freshCollapsedPairs
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.r2lInitial
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.r2l_fresh_target_exhaustion_is_not_separation
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.preRuleProfile
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.applyRuleAll
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.tfq0385_rule_all_erases_separation
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.boolClassCount
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.rt09Before
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.rt09After
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.rt09_recollapse_witness
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.single_glyph_two_types_collide
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.single_glyph_three_types_separate
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.complete_word_zero_fresh_glyphs
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.erasing_word_boundaries_collides
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.rt01Weight
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.rt01Cost
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.rt01_zero_weight_separates_at_cost_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.FilingCard
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.StanceSummary
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.FilingCard.bothStand
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.toStanceSummary
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.withdrawLivId
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.cardLiv0Tom1
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.cardTom0Liv1
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.stance_bits_lose_citation_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.embedCard
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.retractCard
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.extDefaultFalse
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.extDefaultTrue
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.off_image_non_descent_underdetermined
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.BypassHistory
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.BypassAnswered
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.termCovered
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.termBypassReported
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.termNamed
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.termCurrent
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.termReleasedByChoice
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.BypassTermsAll
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.LooksLive
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.bypass_quiet_sound
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.liveHist
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.servoHist
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.unaccountedPathHist
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.replayHist
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.tappedHist
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.earlierStrokeHist
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.cueStrokeHist
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.idleHist
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.livePlusBypassMotorHist
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.bypass_live_vs_servo_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.bypass_five_term_independence
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.bypass_flag_alone_fails
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.bypass_raised_flag_is_ambiguous
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.partnerStep
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.orbitReport
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.orbitIter
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.partner_orbit_misses_second_component
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.WolandHistoryId
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.allWolandHistories
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.ReplayVerdict
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.ExecutionOutcome
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.wolandVerdict
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.writesAppliedRecord
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.woland_16_history_census
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.woland_verified_collides_with_write
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.evalExecGate
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.AckReconcileStatus
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.reconcilePayload
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.woland_execution_gate_controls
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.Bit4
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.allBit4
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.b2312ClassifiedCount
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.b2312Verdict
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.projectBit4
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.maskFiberConstant
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.b2312_total_classified_and_census
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.b2312_projection_mask_iff_keeps_b3
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.b2312_dropping_b3_collides_0000_0010
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.b2312_multiplicity_collision_0010_0011
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.ClosedCellRecord
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.cellContained
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.b2312_enclosure_control_defeated
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.swap01
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.arbEdge
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.der9304_one_rename_does_not_return
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.der9304_two_renames_return
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.der9304_size_unchanged_under_swap
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.der9304_concrete_size_gap
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.Der9304Obligation
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.FrontierObligationStatus
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.der9304ObligationStatus
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.der9304_open_obligations_stay_open
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.GluingShape
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.gluingVertices
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.gluingEdges
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.gluingDistinctFilling
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.gluingTwoColorable
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.gluingFreePartner
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.gluing_three_axes_separated
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.C0Tri
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.unanchoredDiff
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.valueAtZero
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.anchoredReport
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.unanchored_c1_collides_on_value_at_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.teamAllowed
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.tagDecoder
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.three_teams_pairwise_nonempty_triple_empty
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.one_bit_tag_resolves_three_teams
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.sInt
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.sign_frame_change_preserves_loop_holonomy
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.allMasks3
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.applyNegTriEdit
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.editCost
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.successfulNegTriEdits
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.priced_negative_triangle_repairs
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.freeH2
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.springH2
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.centeredVel4
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.hamiltonian_shared_point_velocity_split
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.unit_tetrahedron_dihedral_cosine_exact
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.chebThirdNum
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.unit_tetrahedron_dihedral_multiples_exact
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.WdpExternalSupplyObligation
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.wdpExternalSupplyStatus
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.wdp_stop_boundary_stays_open
#print axioms AnomalonCosmos.TheLibraryOfBabel.GenesisDiscoveries.genesis_discoveries_master_summary
