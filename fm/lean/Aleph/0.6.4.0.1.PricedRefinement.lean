/-
  PricedRefinement — Discovery/Cogops piece 2 (gap G3).

  Sources: 030_institutions_that_can_know Prop. 3 (§3.2.2, IK-04/05:
  exact recovery from report + fixed-length b-bit side record iff
  2^b ≥ max over report fibres of the number of distinct answer
  profiles in the fibre; prose proof + 216 supplied exhaustive cases,
  general bound explicitly NOT Lean-formalized there, codebook /
  specification / verification costs excluded), read statement-level
  in piece 1; 221–224 bodies fetched in the piece-2 fetch-repair
  (prices as finite comparisons — see CLAIM_LEDGER); 225–248 price
  statements remain README-summary depth where the ledger fences
  them, and no statement below depends on an unfetched body.

  Canonical owners recovered first (piece 1, OWNER_RECOVERY.md):
    * `Aleph.Refinement.Joint/joint_least` — least *distinguishing*
      (coarsest adequate) refinement; no cost priced, demand consulted
      for free.  Direction checked: least distinguishing ≠ cheapest.
    * `Aleph.Obstruction.O/Factors` — obstruction / decoder existence.
    * Piece 1 `RefineOrCreate.lean` — refine-or-create dichotomy;
      this file prices the refine move, it does not restate the
      dichotomy.
  No costed-refinement owner was recovered (gap G3); `CriterionLE` /
  nonattainment presence on main remains unverified (fence retained),
  so the nonattainment boundary below is stated abstractly, not
  imported.  Restated shapes (`Adequate`, `Refines`) are a fence, not
  a new owner: on promotion replace with imports.

  What is built (the residue):
    1. Side-code separation + the counting lower bound: a fibre
       containing k pairwise-distinct answer profiles forces
       k ≤ 2^b for any exact b-bit side code (030 Prop. 3, necessity,
       general finite form).
    2. Sufficiency as a *conditional* construction only
       (COG-R2-03): a supplied index assignment within fibres +
       shared decoding table recovers exactly. This is necessity
       plus conditional construction, NOT the general finite iff
       `∃ e d, SideCode … ↔ max fibre profiles ≤ 2^b`: constructing
       the index/table from the bound needs finite enumeration of
       realized profiles + decidable equality + decoder totality
       (inhabited demand or default), priced as data here and owed
       as a construction. Ledger/README say so consistently.
    3. Cheapest adequate refinement: existence in a finite candidate
       list with Nat prices, and over any nonempty family with Nat
       prices by well-ordering (COG-R2-04: infinitude alone does
       not defeat a Nat minimum; finite lists add effective
       search, not existence); failure of uniqueness; abstract
       nonattainment for descending Rat prices (non-well-ordered
       scale).
    4. Least distinguishing ≠ cheapest in general (explicit finite
       counterexample with a non-monotone price), and the bridge:
       under a monotone price (refining never gets cheaper) the
       joint/least-distinguishing refinement IS cheapest among
       adequate refinements of the base report.  Monotonicity is the
       priced Term that the naive identification smuggles in.
    5. Budget feasibility is monotone in the budget; a within-budget
       refinement that merely separates one obstructed pair need not
       be adequate (refused near-miss); degenerate boundaries
       (constant demand needs 0 bits; empty carrier vacuous — 030's
       max over fibres is undefined there, fenced, not repaired).

  Cost functionals + comparison classes (explicit, per PR #1275
  review P1c — no quantitative claim without both):
    * §1–2: cost = fixed side-record width `b` (bits); comparison
      class = deterministic encoders into `2^b` codes + shared decoder
      table (table/codebook cost excluded, as in 030).  The bound is
      exact in that class only; variable-length codes are a different
      class and are not priced here.
    * §3–5: cost = an admitted price function on coded reports
      (`Nat` prices, or `Rat` in the nonattainment boundary);
      comparison class = the stated candidate list / adequate
      refinements of the base report.  Cheapest/least claims are
      relative to that admitted price and class; no price function
      is claimed operationally correct.
  Holds on: arbitrary types; Nat prices (exact, well-ordered);
  `DecidableEq` only where stated.  Does not establish: that any
  price function is the operationally correct one, that the shared
  decoding table / codebook is available or affordable, admissibility
  or mandate to refine, or any institutional claim.  Price,
  admissibility, and codebook are per-instance Terms.

  Init-only, Lean 4.35.0 core, no Mathlib, no sorry/admit.
  AuthorityEffect: None.  Every declaration audited at file end.
-/

namespace Aleph.Discovery.Cogops.Priced

/-- Fibre form of adequacy (owner: `Aleph.Obstruction` realized-fibre
    iff / `QuotientDescent`; restated, see header). -/
def Adequate {S R Q : Type} (report : S → R) (demand : S → Q) : Prop :=
  ∀ x y, report x = report y → demand x = demand y

/-- `r'` refines `r`: `r'` separates at least everything `r` separates.
    The joint report `(r x, demand x)` is the least distinguishing
    adequate refinement of `r` (owner `Aleph.Refinement.joint_least`);
    "least" here is separation order, not price. -/
def Refines {S R R' : Type} (r' : S → R') (r : S → R) : Prop :=
  ∀ x y, r' x = r' y → r x = r y

/-- An exact side code: encoder `e` into `b`-bit codes (`e x < 2^b`)
    and shared decoder `d` recovering the demand from report + code.
    The shared table `d` is a priced Term (030 excludes its cost). -/
def SideCode {S R Q : Type} (report : S → R) (demand : S → Q)
    (b : Nat) (e : S → Nat) (d : R → Nat → Q) : Prop :=
  (∀ x, e x < 2 ^ b) ∧ ∀ x, d (report x) (e x) = demand x

/-! ## 1. Necessity: distinct profiles in a fibre need distinct codes -/

/-- A side code separates any two points in one report fibre whose
    demands differ.  This is the mechanism of 030 Prop. 3's counting
    lower bound; no finiteness needed. -/
theorem side_code_separates {S R Q : Type} {report : S → R} {demand : S → Q}
    {b : Nat} {e : S → Nat} {d : R → Nat → Q}
    (h : SideCode report demand b e d) {x y : S}
    (hr : report x = report y) (hq : demand x ≠ demand y) : e x ≠ e y := by
  intro he
  apply hq
  rw [← h.2 x, ← h.2 y, hr, he]

/-- The report paired with its side code is adequate. -/
theorem side_code_adequate {S R Q : Type} {report : S → R} {demand : S → Q}
    {b : Nat} {e : S → Nat} {d : R → Nat → Q}
    (h : SideCode report demand b e d) :
    Adequate (fun x => (report x, e x)) demand := by
  intro x y hxy
  have hr : report x = report y := congrArg Prod.fst hxy
  have he : e x = e y := congrArg Prod.snd hxy
  rw [← h.2 x, ← h.2 y, hr, he]

/-- Shared finite-profile counting bound (counting consolidation,
    PR #1275 review): a `Nat`-valued code bounded by `m` that
    separates every pair in a list with pairwise-distinct profiles
    forces `l.length ≤ m`. Single owner for both the side-code
    bound below and `HandoffRetention` §1 state/width bounds
    (which imports this module); the pigeonhole step itself is
    core `List.Nodup.length_le_of_subset` (owner shape:
    `Aleph.ReportCapacity.fin_pigeonhole`, not reproved). -/
theorem profile_counting_bound {S P : Type} {code : S → Nat}
    {profile : S → P} {m : Nat} (hm : ∀ s, code s < m)
    (l : List S) (hdistinct : (l.map profile).Nodup)
    (hsep : ∀ x ∈ l, ∀ z ∈ l, profile x ≠ profile z →
      code x ≠ code z) :
    l.length ≤ m := by
  have hd : l.Pairwise (fun x z => profile x ≠ profile z) :=
    List.pairwise_map.mp hdistinct
  have hcodes : (l.map code).Nodup :=
    List.pairwise_map.mpr (hd.imp_of_mem fun {x z} hx hz hne =>
      hsep x hx z hz hne)
  have hsub : ∀ v ∈ l.map code, v ∈ List.range m := by
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨x, _, rfl⟩ := hv
    exact List.mem_range.mpr (hm x)
  have := hcodes.length_le_of_subset hsub
  rwa [List.length_map, List.length_range] at this

/-- **030 Prop. 3, necessity (general finite form).**  If one report
    fibre contains a list of `k` points with pairwise-distinct demands
    (distinct answer profiles), any exact `b`-bit side code satisfies
    `k ≤ 2^b`.  Holds on: any types, any list; the list is the finite
    certificate of "at least k profiles in this fibre", so no
    cardinality machinery or choice is imported.  Does not establish
    the converse (see §2) or any bound when no such list is supplied. -/
theorem side_bits_lower_bound {S R Q : Type} {report : S → R} {demand : S → Q}
    {b : Nat} {e : S → Nat} {d : R → Nat → Q}
    (h : SideCode report demand b e d)
    (l : List S) (y : R)
    (hfiber : ∀ x ∈ l, report x = y)
    (hdistinct : (l.map demand).Nodup) :
    l.length ≤ 2 ^ b :=
  profile_counting_bound h.1 l hdistinct
    (fun x hx z hz hne =>
      side_code_separates h (by rw [hfiber x hx, hfiber z hz]) hne)

/-- Boundary: constant demand needs no side bits — the 0-bit code
    (`2^0 = 1` code value, always 0) recovers it, given one demand
    value to decode to.  The inhabitedness of the demand value is the
    priced Term; on an empty carrier 030's `max` over fibres is
    undefined and this file does not repair that (see
    `empty_carrier_vacuous`). -/
theorem constant_demand_zero_bits {S R Q : Type} {report : S → R}
    {q₀ : Q} :
    SideCode report (fun _ => q₀) 0 (fun _ => 0) (fun _ _ => q₀) :=
  ⟨fun _ => by show (0:Nat) < 2^0; decide, fun _ => rfl⟩

/-- Degenerate boundary: on an empty carrier every side code is exact
    vacuously, at every `b` — so "minimum bits" has no content there
    and 030's formula (max over an empty image) must not be cited for
    it.  Refused near-miss for the formula, recorded deliberately. -/
theorem empty_carrier_vacuous {R Q : Type} {report : Empty → R}
    {demand : Empty → Q} (_b : Nat) (e : Empty → Nat) (d : R → Nat → Q) :
    (∀ x, d (report x) (e x) = demand x) :=
  fun x => x.elim

/-! ## 2. Sufficiency: enumeration within fibres is the construction -/

/-- **030 Prop. 3, sufficiency (construction form).**  Given an index
    assignment `idx` that is injective on each fibre's demand profiles
    in the sense stated (equal report + equal index ⇒ equal demand),
    bounded by `2^b`, and a shared decoding table `d` agreeing with
    the demand at every realized (report, index) pair, the side code
    is exact.  The hypotheses are exactly 030's priced Terms:
    unrestricted deterministic encoder, shared decoding table,
    codebook/specification/verification costs excluded.  This does
    not construct `idx`/`d` from the bound `2^b ≥ max m_y` — that
    enumeration step needs finite fibres + choice of enumerations,
    priced here as data, not smuggled. Classification
    (COG-R2-03): necessity (`side_bits_lower_bound`) plus this
    conditional construction; the general finite iff from the
    bound alone is owed, not claimed. -/
theorem side_code_of_index_table {S R Q : Type} {report : S → R}
    {demand : S → Q} {b : Nat} {idx : S → Nat} {d : R → Nat → Q}
    (hbound : ∀ x, idx x < 2 ^ b)
    (htable : ∀ x, d (report x) (idx x) = demand x) :
    SideCode report demand b idx d :=
  ⟨hbound, htable⟩

/-- Necessity direction packaged: existence of an exact side code
    implies every fibre list bound. The converse from the bound
    alone (general finite iff) is the owed enumeration
    construction above, not this theorem. -/
theorem side_code_exists_imp_bound {S R Q : Type} {report : S → R}
    {demand : S → Q} {b : Nat}
    (h : ∃ e d, SideCode report demand b e d)
    (l : List S) (y : R)
    (hfiber : ∀ x ∈ l, report x = y)
    (hdistinct : (l.map demand).Nodup) :
    l.length ≤ 2 ^ b := by
  obtain ⟨e, d, hcode⟩ := h
  exact side_bits_lower_bound hcode l y hfiber hdistinct

/-- The joint report is an adequate refinement of any base report
    (owner shape `Aleph.Refinement.joint_adequate`, restated for the
    price comparison in §4). -/
theorem joint_adequate {S R Q : Type} (report : S → R) (demand : S → Q) :
    Adequate (fun x => (report x, demand x)) demand := by
  intro x y hxy
  exact congrArg Prod.snd hxy

/-- The joint report refines the base report, and every adequate
    refinement of the base report refines the joint report: joint is
    least distinguishing (owner `joint_least`, direction checked —
    coarsest adequate, separation order only, no price content). -/
theorem joint_least_distinguishing {S R Q R' : Type}
    {report : S → R} {demand : S → Q} {r' : S → R'}
    (href : Refines r' report) (hadeq : Adequate r' demand) :
    Refines r' (fun x => (report x, demand x)) := by
  intro x y hxy
  exact Prod.ext (href x y hxy) (hadeq x y hxy)

/-! ## 3. Cheapest adequate: finite existence, non-uniqueness,
       nonattainment outside well-ordered prices -/

/-- A candidate report (coded as `S → Nat` so candidates share a type
    and a price function `price : (S → Nat) → Nat` applies to all;
    Nat prices are exact and well-ordered) is cheapest adequate in a
    candidate list when it is in the list, adequate, and no adequate
    candidate in the list is strictly cheaper. -/
def CheapestAdequate {S Q : Type} (demand : S → Q)
    (price : (S → Nat) → Nat) (cands : List (S → Nat)) (r : S → Nat) : Prop :=
  r ∈ cands ∧ Adequate r demand ∧
    ∀ r' ∈ cands, Adequate r' demand → price r ≤ price r'

/-- **Finite cheapest exists.**  A nonempty finite list of adequate
    candidates has a cheapest member.  Holds on: Nat prices, finite
    list, candidates already known adequate — filtering a mixed list
    down to its adequate members needs decidability of adequacy,
    priced as a Term and not assumed here (finite carriers supply
    it).  Does not establish uniqueness (refuted below). Existence
    over infinite families is *not* refuted for Nat prices — see
    `nat_price_minimum_exists`; what finiteness adds is effective
    search. Nonattainment below needs a non-well-ordered (Rat)
    price scale. -/
theorem cheapest_adequate_exists {S Q : Type} {demand : S → Q}
    {price : (S → Nat) → Nat} :
    ∀ cands : List (S → Nat), cands ≠ [] →
      (∀ r ∈ cands, Adequate r demand) →
      ∃ r, CheapestAdequate demand price cands r := by
  intro cands
  induction cands with
  | nil => intro h; exact absurd rfl h
  | cons c cs ih =>
    intro _ hall
    have hc : Adequate c demand := hall c List.mem_cons_self
    cases cs with
    | nil =>
      refine ⟨c, List.mem_cons_self, hc, ?_⟩
      intro r' hr' _
      cases hr' with
      | head => exact Nat.le_refl _
      | tail _ ht => cases ht
    | cons c' cs' =>
      obtain ⟨m, hmcs, hmadeq, hmmin⟩ :=
        ih (by simp) (fun r hr => hall r (List.mem_cons_of_mem c hr))
      by_cases hle : price c ≤ price m
      · exact ⟨c, List.mem_cons_self, hc, by
          intro r' hr' hr'adeq
          cases hr' with
          | head => exact Nat.le_refl _
          | tail _ ht => exact Nat.le_trans hle (hmmin r' ht hr'adeq)⟩
      · exact ⟨m, List.mem_cons_of_mem c hmcs, hmadeq, by
          intro r' hr' hr'adeq
          cases hr' with
          | head => exact Nat.le_of_lt (Nat.lt_of_not_le hle)
          | tail _ ht => exact hmmin r' ht hr'adeq⟩

/-- **Nat-price minimum exists over any nonempty family**
    (COG-R2-04). Infinitude of the candidate family does not
    defeat existence when prices are natural numbers: realized
    prices are a nonempty subset of `Nat`, well-ordered. The
    finite-list theorem above adds effective search; this is
    existence only, and selecting the minimizer effectively from
    an infinite family is a further Term. Rat/Real prices differ:
    descending sequences may have no minimum (next-but-one). -/
theorem nat_price_minimum_exists {S Q ι : Type} {demand : S → Q}
    {price : (S → Nat) → Nat} {cand : ι → (S → Nat)}
    (i₀ : ι) (hadeq : ∀ i, Adequate (cand i) demand) :
    ∃ i, Adequate (cand i) demand ∧
      ∀ j, price (cand i) ≤ price (cand j) := by
  have key : ∀ n i, price (cand i) ≤ n →
      ∃ i, Adequate (cand i) demand ∧
        ∀ j, price (cand i) ≤ price (cand j) := by
    intro n
    induction n with
    | zero =>
        intro i hi
        exact ⟨i, hadeq i, fun j => by omega⟩
    | succ n ih =>
        intro i hi
        cases Classical.em (∃ j, price (cand j) < price (cand i)) with
        | inl hex =>
            obtain ⟨j, hj⟩ := hex
            exact ih j (by omega)
        | inr hno =>
            exact ⟨i, hadeq i, fun j =>
              Nat.le_of_not_gt (fun hj => hno ⟨j, hj⟩)⟩
  exact key (price (cand i₀)) i₀ (Nat.le_refl _)

/-- Cheapest need not be unique: two distinct adequate candidates at
    the same minimal price.  Concrete refused strengthening of
    `cheapest_adequate_exists`. -/
theorem cheapest_not_unique :
    ∃ (demand : Bool → Bool) (price : (Bool → Nat) → Nat)
      (cands : List (Bool → Nat)) (r₁ r₂ : Bool → Nat),
      r₁ ≠ r₂ ∧ CheapestAdequate demand price cands r₁ ∧
      CheapestAdequate demand price cands r₂ := by
  refine ⟨fun b => b, fun _ => 1,
    [fun b => if b then 1 else 0, fun b => if b then 3 else 2],
    fun b => if b then 1 else 0, fun b => if b then 3 else 2, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h false
    simp at this
  · refine ⟨by simp, ?_, fun r' _ _ => Nat.le_refl 1⟩
    intro x y hxy
    cases x <;> cases y <;> simp_all
  · refine ⟨by simp, ?_, fun r' _ _ => Nat.le_refl 1⟩
    intro x y hxy
    cases x <;> cases y <;> simp_all

/-- **Nonattainment boundary.**  With prices in a non-well-ordered
    scale, a strictly descending sequence of adequate candidates has
    no cheapest member: every adequate candidate in the sequence is
    undercut by the next.  Stated abstractly over `Rat` prices
    (exact rationals; no floats) so it does not import the
    unverified-on-main criterion estate.  Nat prices exclude this
    at any family size (`nat_price_minimum_exists`); finite lists
    exclude it at any price scale. -/
theorem descending_prices_no_cheapest {S Q : Type} {demand : S → Q}
    {price : (S → Nat) → Rat} {cand : Nat → (S → Nat)}
    (_hadeq : ∀ n, Adequate (cand n) demand)
    (hdesc : ∀ n, price (cand (n + 1)) < price (cand n)) :
    ¬ ∃ n, ∀ m, price (cand n) ≤ price (cand m) := by
  rintro ⟨n, hn⟩
  exact Rat.not_lt.mpr (hn (n + 1)) (hdesc n)

/-! ## 4. Least distinguishing vs cheapest: divergence and bridge -/

/-- A price is monotone when refining never gets cheaper: if `r'`
    refines `r` (both coded `S → Nat`) then `price r ≤ price r'`.
    This is a priced Term about the price function, not a theorem
    about reports — §4's counterexample shows it can fail. -/
def MonotonePrice {S : Type} (price : (S → Nat) → Nat) : Prop :=
  ∀ r r' : S → Nat, Refines r' r → price r ≤ price r'

/-- **Bridge under monotonicity.**  If the price is monotone, the
    joint (least distinguishing) refinement, coded injectively into
    `Nat` by any coding that preserves its fibres, is cheapest among
    adequate refinements of the base report.  Holds on:
    `MonotonePrice` (the Term the naive "least = cheapest"
    identification smuggles in) + fibre-preserving coding hypotheses
    stated explicitly.  Without monotonicity this is false — next
    theorem. -/
theorem joint_cheapest_of_monotone {S R Q : Type}
    {report : S → R} {demand : S → Q}
    {price : (S → Nat) → Nat} (hmono : MonotonePrice price)
    {jointCode : S → Nat}
    (hjoint : ∀ x y, jointCode x = jointCode y ↔
      (report x = report y ∧ demand x = demand y))
    {r' : S → Nat} (href : Refines r' report) (hadeq : Adequate r' demand) :
    price jointCode ≤ price r' := by
  apply hmono
  intro x y hxy
  exact (hjoint x y).mpr ⟨href x y hxy, hadeq x y hxy⟩

/-- **Least distinguishing ≠ cheapest (counterexample).**  Carrier
    `Bool × Bool × Bool`, base report = first bit, demand = second
    bit.  The joint code (least distinguishing adequate refinement,
    ignores the third bit) is priced 6 by the point-evaluation price
    `price f = f (true, true, true)`; the identity code (strictly
    finer, also adequate) is priced 1.  So the cheapest adequate
    refinement is strictly finer than the least distinguishing one
    when the price is not monotone.  The price here is deliberately
    arbitrary — that is the point: price is a Term, and no theorem
    identifies the two orders without pricing monotonicity. -/
theorem least_distinguishing_not_cheapest :
    ∃ (report : Bool × Bool × Bool → Bool)
      (demand : Bool × Bool × Bool → Bool)
      (price : (Bool × Bool × Bool → Nat) → Nat)
      (jointCode idCode : Bool × Bool × Bool → Nat),
      (∀ x y, jointCode x = jointCode y ↔
        (report x = report y ∧ demand x = demand y)) ∧
      Adequate jointCode demand ∧ Adequate idCode demand ∧
      Refines idCode jointCode ∧ ¬ Refines jointCode idCode ∧
      price idCode < price jointCode ∧ ¬ MonotonePrice price := by
  refine ⟨Prod.fst, fun p => p.2.1,
    fun f => f (true, true, true),
    fun p => (if p.1 then 4 else 0) + (if p.2.1 then 2 else 0),
    fun p => (if p.1 then 0 else 4) + (if p.2.1 then 0 else 2) +
      (if p.2.2 then 0 else 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩
    cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
      simp <;> omega
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
      simp at h ⊢ <;> omega
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
      simp at h ⊢ <;> omega
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
      simp at h ⊢ <;> omega
  · intro h
    have := h (true, true, false) (true, true, true) (by decide)
    simp at this
  · decide
  · intro hmono
    have hle := hmono _ _
      (show Refines
        (fun p : Bool × Bool × Bool =>
          (if p.1 then 0 else 4) + (if p.2.1 then 0 else 2) +
            (if p.2.2 then 0 else 1))
        (fun p : Bool × Bool × Bool =>
          (if p.1 then 4 else 0) + (if p.2.1 then 2 else 0)) by
        rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
        cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;>
          cases c' <;> simp at h ⊢ <;> omega)
    simp at hle

/-! ## 5. Budget feasibility and refused near-misses -/

/-- Budget feasibility is monotone in the budget: an adequate
    candidate within budget `B` is within any larger budget.
    (Direction checked: larger budget, weaker constraint.) -/
theorem budget_monotone {S Q : Type} {demand : S → Q}
    {price : (S → Nat) → Nat} {B B' : Nat} (hB : B ≤ B')
    (h : ∃ r, Adequate r demand ∧ price r ≤ B) :
    ∃ r, Adequate r demand ∧ price r ≤ B' := by
  obtain ⟨r, hadeq, hprice⟩ := h
  exact ⟨r, hadeq, Nat.le_trans hprice hB⟩

/-- Refused near-miss: within budget + separates one obstructed pair
    does not imply adequate.  Carrier `Fin 3`-shaped via `Nat`
    points 0,1,2 with demand = identity on them: the cheap report
    separating 0 from 1 but identifying 1 with 2 leaves an obstruction
    standing.  Priced form of piece 1's separation ≠ adequacy. -/
theorem within_budget_separating_not_adequate :
    ∃ (demand : Nat → Nat) (price : (Nat → Nat) → Nat)
      (r : Nat → Nat) (B : Nat),
      price r ≤ B ∧ r 0 ≠ r 1 ∧ demand 0 ≠ demand 1 ∧
      ¬ Adequate r demand := by
  refine ⟨fun n => n, fun _ => 1, fun n => if n = 0 then 0 else 1, 1,
    Nat.le_refl 1, by decide, by decide, ?_⟩
  intro hadeq
  have := hadeq 1 2 (by decide)
  simp at this

/-- 030's worked example, necessity half: compressing an ordered
    three-bit record to the sum of its bits, the fibre over sum 1
    contains three distinct records, so no 1-bit side code recovers
    the record (`3 ≤ 2^1` is false).  Positive detection for
    `side_bits_lower_bound`: the checker fires. -/
theorem three_bit_sum_needs_two_bits
    {e : Bool × Bool × Bool → Nat}
    {d : Nat → Nat → Bool × Bool × Bool}
    (h : SideCode
      (fun p => (if p.1 then 1 else 0) + (if p.2.1 then 1 else 0) +
        (if p.2.2 then 1 else 0))
      (fun p => p) 1 e d) : False := by
  have hbound := side_bits_lower_bound h
    [(true, false, false), (false, true, false), (false, false, true)] 1
    (by decide) (by decide)
  simp at hbound

/-- 030's worked example, sufficiency half: a 2-bit side code does
    recover the ordered three-bit record from its bit-sum
    (explicit encoder/decoder; the shared table is the priced Term). -/
theorem three_bit_sum_two_bits_suffice :
    ∃ (e : Bool × Bool × Bool → Nat)
      (d : Nat → Nat → Bool × Bool × Bool),
      SideCode
        (fun p => (if p.1 then 1 else 0) + (if p.2.1 then 1 else 0) +
          (if p.2.2 then 1 else 0))
        (fun p => p) 2 e d := by
  refine ⟨fun p => (if p.2.1 then 1 else 0) + (if p.2.2 then 2 else 0),
    fun s code =>
      if s = 0 then (false, false, false)
      else if s = 1 ∧ code = 0 then (true, false, false)
      else if s = 1 ∧ code = 1 then (false, true, false)
      else if s = 1 then (false, false, true)
      else if s = 2 ∧ code = 1 then (true, true, false)
      else if s = 2 ∧ code = 2 then (true, false, true)
      else if s = 2 then (false, true, true)
      else (true, true, true), ?_, ?_⟩
  · rintro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> decide
  · rintro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> decide

/-- Both reports are constant, so each has one value. Storage prices
are 1 and 9. The operation price 4 is neither storage price. Class
count does not determine storage cost or operation price. -/
private def constReport (c : Nat) : Fin 2 → Nat := fun _ => c

private def storagePrice (r : Fin 2 → Nat) : Nat :=
  if r 0 = 0 ∧ r 1 = 0 then 1 else 9

private def operationPrice : Nat := 4

private theorem class_count_not_storage_or_operation_price :
    (∃ v, ∀ x : Fin 2, constReport 0 x = v) ∧
    (∃ v, ∀ x : Fin 2, constReport 1 x = v) ∧
    storagePrice (constReport 0) = 1 ∧
    storagePrice (constReport 1) = 9 ∧
    storagePrice (constReport 0) ≠ storagePrice (constReport 1) ∧
    operationPrice ≠ storagePrice (constReport 0) ∧
    operationPrice ≠ storagePrice (constReport 1) := by
  refine ⟨⟨0, fun _ => rfl⟩, ⟨1, fun _ => rfl⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms class_count_not_storage_or_operation_price

end Aleph.Discovery.Cogops.Priced

#print axioms Aleph.Discovery.Cogops.Priced.profile_counting_bound
#print axioms Aleph.Discovery.Cogops.Priced.side_code_separates
#print axioms Aleph.Discovery.Cogops.Priced.side_code_adequate
#print axioms Aleph.Discovery.Cogops.Priced.side_bits_lower_bound
#print axioms Aleph.Discovery.Cogops.Priced.constant_demand_zero_bits
#print axioms Aleph.Discovery.Cogops.Priced.empty_carrier_vacuous
#print axioms Aleph.Discovery.Cogops.Priced.side_code_of_index_table
#print axioms Aleph.Discovery.Cogops.Priced.joint_adequate
#print axioms Aleph.Discovery.Cogops.Priced.joint_least_distinguishing
#print axioms Aleph.Discovery.Cogops.Priced.side_code_exists_imp_bound
#print axioms Aleph.Discovery.Cogops.Priced.cheapest_adequate_exists
#print axioms Aleph.Discovery.Cogops.Priced.nat_price_minimum_exists
#print axioms Aleph.Discovery.Cogops.Priced.cheapest_not_unique
#print axioms Aleph.Discovery.Cogops.Priced.descending_prices_no_cheapest
#print axioms Aleph.Discovery.Cogops.Priced.joint_cheapest_of_monotone
#print axioms Aleph.Discovery.Cogops.Priced.least_distinguishing_not_cheapest
#print axioms Aleph.Discovery.Cogops.Priced.budget_monotone
#print axioms Aleph.Discovery.Cogops.Priced.within_budget_separating_not_adequate
#print axioms Aleph.Discovery.Cogops.Priced.three_bit_sum_needs_two_bits
#print axioms Aleph.Discovery.Cogops.Priced.three_bit_sum_two_bits_suffice
