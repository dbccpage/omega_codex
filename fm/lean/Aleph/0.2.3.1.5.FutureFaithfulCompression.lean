/-!
# Future-faithful compression (Discovery/Pfp, piece 3)

Source: `atlas/papers/008_proposal_fidelity_protocol/pfp/
016_pfp_future_faithful_compression_and_cost/paper.md` at
`cf80c893245e0de65906f4d519d406d766444569` (§§1–5 and the
bounded-context extension).  AuthorityEffect: None.

The paper's model: a finite deterministic table — states `X`,
actions `A`, a partial deterministic transition and a positive
rational cost per action, terminal labels carried in the initial
report `q0`.  A quotient `q : X → Z` is exact when fibre-mates
share terminal labels and, per action, enablement, enabled cost,
and successor fibre.

Owner recovery (statement-read, piece 3): the static part is
already owned and is NOT restated here.
`0.4.4.0.17.Compression` owns signature agreement, fibre-constant
factorization on a represented domain, the signature quotient
`pQ` with its coarsest-adequate universal property, and
class-count/split bounds.  `1.2.0.0.46.SummarySufficiency` owns
constructive descent iff fibre-constancy on a finite carrier and
summary closure under a total step.  `Discovery/
TransformationDescent` + `Discovery/ObservationalAdequacy` own
adequacy/coarsest refinement for *total* transitions on one
carrier with report values only (`Adequate`, `BehavioralEquiv`,
`piN`, `finite_stabilization_bound`).  None of those owners state
partial-action enablement, per-action rational cost, word legality
with accumulated cost, or best-resolution-cost preservation.
That residue is this file.

Relationship verdict (the ledger's GENERALIZATION row, settled
piece 3): 016 exactness is adequacy for the family of totalised
actions *plus* fibre-constancy of the extra observables
(label, enablement, cost); it is strictly stronger than
Discovery adequacy, which can hold while enabled costs differ
(`adequacy_not_stable_cost`).  So: a genuine generalization of
the adequacy pattern, not an instance of it, and not owned.

Terms priced, not formalized: finiteness of `X`/`A` (needed for
the splitting algorithm's termination and the `|X|-1` split
bound — counting owned by `Compression.chain_bounded` /
`ObservationalAdequacy.finite_stabilization_bound`, cited not
reproved; here stabilization is a supplied hypothesis),
representative construction on a finite carrier (quotient
operations are built from a supplied section, the 01A3 lesson;
uniqueness on the image is unconditional), positivity of costs
(needed only for cycle erasure / simple-path optima; the
self-loop lemma states it), stochastic/adversarial outcome
relations (paper Appendix S), and any physical observer,
adapter, or model behaviour.  Faithfulness is always relative
to the declared table and word class, never absolute.
-/

set_option autoImplicit false

namespace Aleph.Discovery.Pfp

/-! ## 1. The declared table and exact (stable) quotients -/

/-- A deterministic transition table: terminal/protected label,
partial transition per action, rational cost per action (the
cost value at a disabled action is inert data; only enabled
costs are ever constrained). -/
structure FutureTable (X A L : Type) where
  label : X → L
  step : A → X → Option X
  cost : A → X → Rat

/-- `q` is stable (the paper's exact-quotient conditions):
fibre-mates share the label and, per action, the successor
fibre — which includes enablement, since `Option.map` preserves
`none`/`some` — and the enabled cost. -/
def Stable {X A L Z : Type} (T : FutureTable X A L) (q : X → Z) : Prop :=
  ∀ x y, q x = q y → T.label x = T.label y ∧
    ∀ a, (T.step a x).map q = (T.step a y).map q ∧
      ((T.step a x).isSome → T.cost a x = T.cost a y)

/-- `q` refines the initial report `q0` (kernel inclusion). -/
def Refines {X Z W : Type} (q : X → Z) (q0 : X → W) : Prop :=
  ∀ x y, q x = q y → q0 x = q0 y

theorem stable_label {X A L Z : Type} (T : FutureTable X A L) (q : X → Z)
    (h : Stable T q) {x y : X} (hxy : q x = q y) : T.label x = T.label y :=
  (h x y hxy).1

theorem stable_successor {X A L Z : Type} (T : FutureTable X A L) (q : X → Z)
    (h : Stable T q) {x y : X} (hxy : q x = q y) (a : A) :
    (T.step a x).map q = (T.step a y).map q :=
  ((h x y hxy).2 a).1

/-- Enablement descends: fibre-mates enable the same actions. -/
theorem stable_enablement {X A L Z : Type} (T : FutureTable X A L) (q : X → Z)
    (h : Stable T q) {x y : X} (hxy : q x = q y) (a : A) :
    (T.step a x).isSome = (T.step a y).isSome := by
  have hs := stable_successor T q h hxy a
  cases hx : T.step a x with
  | none =>
    cases hy : T.step a y with
    | none => rfl
    | some y' => simp [hx, hy] at hs
  | some x' =>
    cases hy : T.step a y with
    | none => simp [hx, hy] at hs
    | some y' => rfl

theorem stable_cost {X A L Z : Type} (T : FutureTable X A L) (q : X → Z)
    (h : Stable T q) {x y : X} (hxy : q x = q y) (a : A)
    (hx : (T.step a x).isSome) : T.cost a x = T.cost a y :=
  ((h x y hxy).2 a).2 hx

/-- Boundary: an injective report is stable for every table
(no two distinct states are merged, so nothing must agree). -/
theorem stable_of_injective {X A L Z : Type} (T : FutureTable X A L)
    (q : X → Z) (hq : ∀ x y, q x = q y → x = y) : Stable T q := by
  intro x y hxy
  have hxy' := hq x y hxy
  subst hxy'
  exact ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩

/-- Boundary: with no actions, stability is exactly label
constancy on fibres.  (Empty action alphabet degenerate case.) -/
theorem stable_of_no_actions {X A L Z : Type} (T : FutureTable X A L)
    (q : X → Z) (hA : ∀ a : A, False)
    (hlab : ∀ x y, q x = q y → T.label x = T.label y) : Stable T q :=
  fun x y hxy => ⟨hlab x y hxy, fun a => (hA a).elim⟩

/-! ## 2. Quotient operations: necessity, sufficiency with a
supplied section, uniqueness on the image

Constructing quotient operations on all of `Z` needs a choice of
representative per fibre.  Following the 01A3 split, that choice
is a supplied section here; on a finite represented carrier it
is constructible (`Compression.pick` / `pQ`, and
`ObservationalAdequacy.induced_transition_exists_on_image` for a
single total transition), but that construction is the owners',
not restated.  Necessity and on-image uniqueness need no choice. -/

/-- Quotient operations descend along `q`: label, transition,
and enabled cost on `Z` compute the concrete ones. -/
def Descends {X A L Z : Type} (T : FutureTable X A L) (q : X → Z) : Prop :=
  ∃ (labelZ : Z → L) (stepZ : A → Z → Option Z) (costZ : A → Z → Rat),
    ∀ x, labelZ (q x) = T.label x ∧
      ∀ a, stepZ a (q x) = (T.step a x).map q ∧
        ((T.step a x).isSome → costZ a (q x) = T.cost a x)

/-- Necessity: if quotient operations descend and reflect, the
fibre conditions hold.  No representative is chosen. -/
theorem stable_of_descends {X A L Z : Type} (T : FutureTable X A L)
    (q : X → Z) (h : Descends T q) : Stable T q := by
  obtain ⟨labelZ, stepZ, costZ, hdesc⟩ := h
  intro x y hxy
  constructor
  · rw [← (hdesc x).1, ← (hdesc y).1, hxy]
  · intro a
    constructor
    · rw [← ((hdesc x).2 a).1, ← ((hdesc y).2 a).1, hxy]
    · intro hx
      have hy : (T.step a y).isSome := by
        have hs : (T.step a x).map q = (T.step a y).map q := by
          rw [← ((hdesc x).2 a).1, ← ((hdesc y).2 a).1, hxy]
        cases hxx : T.step a x with
        | none => simp [hxx] at hx
        | some x' =>
          cases hyy : T.step a y with
          | none => simp [hxx, hyy] at hs
          | some y' => rfl
      rw [← ((hdesc x).2 a).2 hx, ← ((hdesc y).2 a).2 hy, hxy]

/-- Sufficiency, conditional on a supplied section `rep` with
`q (rep (q x)) = q x`: stable fibres make the representative
definitions independent of the representative. -/
theorem descends_of_stable_with_section {X A L Z : Type}
    (T : FutureTable X A L) (q : X → Z) (h : Stable T q)
    (rep : Z → X) (hrep : ∀ x, q (rep (q x)) = q x) : Descends T q := by
  refine ⟨fun z => T.label (rep z),
    fun a z => (T.step a (rep z)).map q,
    fun a z => T.cost a (rep z), fun x => ?_⟩
  have hxy : q (rep (q x)) = q x := hrep x
  refine ⟨stable_label T q h hxy, fun a => ⟨?_, ?_⟩⟩
  · exact stable_successor T q h hxy a
  · intro hx
    have hrep_some : (T.step a (rep (q x))).isSome := by
      rw [stable_enablement T q h hxy a]; exact hx
    exact stable_cost T q h hxy a hrep_some

/-- Quotient operations are unique on the image of `q`
(label and transition everywhere on the image; cost wherever
the action is enabled).  Off-image values are unconstrained —
the `Compression.factor_not_unique_off_image` boundary. -/
theorem descends_unique_on_image {X A L Z : Type} (T : FutureTable X A L)
    (q : X → Z)
    {labelZ labelZ' : Z → L} {stepZ stepZ' : A → Z → Option Z}
    {costZ costZ' : A → Z → Rat}
    (h : ∀ x, labelZ (q x) = T.label x ∧
      ∀ a, stepZ a (q x) = (T.step a x).map q ∧
        ((T.step a x).isSome → costZ a (q x) = T.cost a x))
    (h' : ∀ x, labelZ' (q x) = T.label x ∧
      ∀ a, stepZ' a (q x) = (T.step a x).map q ∧
        ((T.step a x).isSome → costZ' a (q x) = T.cost a x))
    (x : X) :
    labelZ (q x) = labelZ' (q x) ∧
      ∀ a, stepZ a (q x) = stepZ' a (q x) ∧
        ((T.step a x).isSome → costZ a (q x) = costZ' a (q x)) := by
  refine ⟨(h x).1.trans (h' x).1.symm, fun a => ⟨?_, ?_⟩⟩
  · exact ((h x).2 a).1.trans ((h' x).2 a).1.symm
  · intro hx
    exact (((h x).2 a).2 hx).trans (((h' x).2 a).2 hx).symm

/-! ## 3. Words: legality, accumulated cost, resolution costs -/

/-- Run a word of actions; `none` = some action was disabled. -/
def runWord {X A L : Type} (T : FutureTable X A L) : List A → X → Option X
  | [], x => some x
  | a :: w, x => match T.step a x with
    | none => none
    | some y => runWord T w y

/-- Accumulated exact rational cost of a word, `none` if illegal. -/
def wordCost {X A L : Type} (T : FutureTable X A L) : List A → X → Option Rat
  | [], _ => some 0
  | a :: w, x => match T.step a x with
    | none => none
    | some y => (wordCost T w y).map (fun c => T.cost a x + c)

theorem runWord_nil {X A L : Type} (T : FutureTable X A L) (x : X) :
    runWord T [] x = some x := rfl

theorem wordCost_nil {X A L : Type} (T : FutureTable X A L) (x : X) :
    wordCost T [] x = some 0 := rfl

/-- Stable fibre-mates have identical legal words, successor
fibres, and accumulated costs, by induction on the word.
This is the paper §2 induction, stated for the quotient map
itself rather than for chosen quotient operations. -/
theorem stable_word {X A L Z : Type} (T : FutureTable X A L) (q : X → Z)
    (h : Stable T q) :
    ∀ (w : List A) (x y : X), q x = q y →
      (runWord T w x).map q = (runWord T w y).map q ∧
        wordCost T w x = wordCost T w y := by
  intro w
  induction w with
  | nil => intro x y hxy; exact ⟨by simp [runWord, hxy], rfl⟩
  | cons a w ih =>
    intro x y hxy
    have hs := stable_successor T q h hxy a
    cases hx : T.step a x with
    | none =>
      cases hy : T.step a y with
      | none => exact ⟨by simp [runWord, hx, hy], by simp [wordCost, hx, hy]⟩
      | some y' => simp [hx, hy] at hs
    | some x' =>
      cases hy : T.step a y with
      | none => simp [hx, hy] at hs
      | some y' =>
        have hq' : q x' = q y' := by
          have : (some x').map q = (some y').map q := by
            rw [← hx, ← hy]; exact hs
          simpa using this
        obtain ⟨hmap, hcost⟩ := ih x' y' hq'
        have hca : T.cost a x = T.cost a y :=
          stable_cost T q h hxy a (by rw [hx]; rfl)
        constructor
        · simp only [runWord, hx, hy]; exact hmap
        · simp only [wordCost, hx, hy, hcost, hca]

/-- Endpoint labels agree along any word legal from both
fibre-mates (legality itself already agrees by `stable_word`). -/
theorem stable_endpoint_label {X A L Z : Type} (T : FutureTable X A L)
    (q : X → Z) (h : Stable T q) (w : List A) {x y x' y' : X}
    (hxy : q x = q y) (hx : runWord T w x = some x')
    (hy : runWord T w y = some y') : T.label x' = T.label y' := by
  have hmap := (stable_word T q h w x y hxy).1
  rw [hx, hy] at hmap
  have hq' : q x' = q y' := by simpa using hmap
  exact stable_label T q h hq'

/-- The set of achievable resolution costs (words ending at a
state with label `t`) is identical for fibre-mates — hence the
best finite resolution cost, and the absence of any legal
resolving word, are preserved.  Stated as cost-set equality;
no infimum over `Rat` is constructed. -/
theorem stable_resolution_costs {X A L Z : Type} (T : FutureTable X A L)
    (q : X → Z) (h : Stable T q) {x y : X} (hxy : q x = q y) (t : L) :
    ∀ c : Rat,
      (∃ w x', runWord T w x = some x' ∧ T.label x' = t ∧
          wordCost T w x = some c) ↔
        (∃ w y', runWord T w y = some y' ∧ T.label y' = t ∧
          wordCost T w y = some c) := by
  intro c
  constructor
  · rintro ⟨w, x', hx, hlab, hcost⟩
    have hmap := (stable_word T q h w x y hxy).1
    rw [hx] at hmap
    cases hy : runWord T w y with
    | none => simp [hy] at hmap
    | some y' =>
      refine ⟨w, y', hy, ?_, ?_⟩
      · rw [← hlab]; exact (stable_endpoint_label T q h w hxy hx hy).symm
      · rw [← hcost]; exact (stable_word T q h w x y hxy).2.symm
  · rintro ⟨w, y', hy, hlab, hcost⟩
    have hmap := (stable_word T q h w x y hxy).1
    rw [hy] at hmap
    cases hx : runWord T w x with
    | none => simp [hx] at hmap
    | some x' =>
      refine ⟨w, x', hx, ?_, ?_⟩
      · rw [← hlab]; exact stable_endpoint_label T q h w hxy hx hy
      · rw [← hcost]; exact (stable_word T q h w x y hxy).2

/-! ## 4. Future-faithfulness relative to a declared class

Faithfulness is relative to the initial report `q0` and the
declared table (equivalently, the class of all finite words).
`FutureEq` is future-indistinguishability at `q0` resolution:
every word has the same legality, endpoint report, and cost. -/

/-- A future-faithful compression of `q0`: refines `q0` and is
stable.  Relative to `T` and `q0` by construction. -/
def Faithful {X A L Z W : Type} (T : FutureTable X A L)
    (q0 : X → W) (q : X → Z) : Prop :=
  Refines q q0 ∧ Stable T q

/-- Future-indistinguishability at report `q0`. -/
def FutureEq {X A L W : Type} (T : FutureTable X A L) (q0 : X → W)
    (x y : X) : Prop :=
  ∀ w : List A, (runWord T w x).map q0 = (runWord T w y).map q0 ∧
    wordCost T w x = wordCost T w y

/-- Soundness direction of the characterization: the kernel of
a faithful compression is contained in future-indistinguishability. -/
theorem faithful_kernel_futureEq {X A L Z W : Type} (T : FutureTable X A L)
    (q0 : X → W) (q : X → Z) (h : Faithful T q0 q) {x y : X}
    (hxy : q x = q y) : FutureEq T q0 x y := by
  intro w
  obtain ⟨hmap, hcost⟩ := stable_word T q h.2 w x y hxy
  refine ⟨?_, hcost⟩
  cases hx : runWord T w x with
  | none =>
    cases hy : runWord T w y with
    | none => rfl
    | some y' => simp [hx, hy] at hmap
  | some x' =>
    cases hy : runWord T w y with
    | none => simp [hx, hy] at hmap
    | some y' =>
      have hq' : q x' = q y' := by
        rw [hx, hy] at hmap; simpa using hmap
      simp [hx, hy, h.1 x' y' hq']

/-- The future profile: every word's endpoint report and cost.
Its kernel is exactly future-indistinguishability — the
completeness direction, at the price of a profile codomain
(`List A → Option W × Option Rat`) that is a Term, not a finite
quotient.  Finiteness is what the splitting algorithm buys. -/
def futureProfile {X A L W : Type} (T : FutureTable X A L) (q0 : X → W)
    (x : X) : List A → Option W × Option Rat :=
  fun w => ((runWord T w x).map q0, wordCost T w x)

theorem profile_kernel_iff_futureEq {X A L W : Type} (T : FutureTable X A L)
    (q0 : X → W) (x y : X) :
    futureProfile T q0 x = futureProfile T q0 y ↔ FutureEq T q0 x y := by
  constructor
  · intro h w
    have hw := congrFun h w
    exact ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩
  · intro h
    funext w
    exact Prod.ext (h w).1 (h w).2

theorem profile_refines {X A L W : Type} (T : FutureTable X A L)
    (q0 : X → W) : Refines (futureProfile T q0) q0 := by
  intro x y hxy
  have h0 := (profile_kernel_iff_futureEq T q0 x y).mp hxy []
  simpa [runWord] using h0.1

/-- The profile is stable, provided the initial report already
carries the terminal labels (paper §1: "Terminal task labels
are included in the protected report"; §3 starts from `q0`'s
partition "including terminal labels").  Without that
hypothesis the label clause can fail — see the ledger. -/
theorem profile_stable {X A L W : Type} (T : FutureTable X A L)
    (q0 : X → W)
    (hlab : ∀ x y, q0 x = q0 y → T.label x = T.label y) :
    Stable T (futureProfile T q0) := by
  intro x y hxy
  have hfuture := (profile_kernel_iff_futureEq T q0 x y).mp hxy
  have hq0 : q0 x = q0 y := profile_refines T q0 x y hxy
  refine ⟨hlab x y hq0, fun a => ⟨?_, ?_⟩⟩
  · cases hx : T.step a x with
    | none =>
      cases hy : T.step a y with
      | none => rfl
      | some y' =>
        have h1 := (hfuture [a]).1
        simp [runWord, hx, hy] at h1
    | some x' =>
      cases hy : T.step a y with
      | none =>
        have h1 := (hfuture [a]).1
        simp [runWord, hx, hy] at h1
      | some y' =>
        have hcost : T.cost a x = T.cost a y := by
          have hc := (hfuture [a]).2
          simp [wordCost, hx, hy] at hc
          rwa [Rat.add_zero, Rat.add_zero] at hc
        have hprof : futureProfile T q0 x' = futureProfile T q0 y' := by
          funext w
          have hw := hfuture (a :: w)
          simp only [runWord, hx, hy] at hw
          refine Prod.ext hw.1 ?_
          simp only [wordCost, hx, hy] at hw
          cases hcx : wordCost T w x' with
          | none =>
            cases hcy : wordCost T w y' with
            | none => simp [futureProfile, hcx, hcy]
            | some c => simp [hcx, hcy] at hw
          | some c =>
            cases hcy : wordCost T w y' with
            | none => simp [hcx, hcy] at hw
            | some d =>
              simp only [hcx, hcy, Option.map_some, Option.some.injEq] at hw
              rw [hcost] at hw
              simp [futureProfile, hcx, hcy, Rat.add_left_cancel _ hw.2]
        simp [hx, hy, hprof]
  · intro hx
    have h1 := (hfuture [a]).2
    cases hxx : T.step a x with
    | none => simp [hxx] at hx
    | some x' =>
      cases hyy : T.step a y with
      | none =>
        have hm := (hfuture [a]).1
        simp [runWord, hxx, hyy] at hm
      | some y' =>
        simp [wordCost, hxx, hyy] at h1
        rwa [Rat.add_zero, Rat.add_zero] at h1

/-- The profile is a faithful compression (under the same
label-in-report hypothesis). -/
theorem profile_faithful {X A L W : Type} (T : FutureTable X A L)
    (q0 : X → W)
    (hlab : ∀ x y, q0 x = q0 y → T.label x = T.label y) :
    Faithful T q0 (futureProfile T q0) :=
  ⟨profile_refines T q0, profile_stable T q0 hlab⟩

/-- Coarsest: every faithful compression refines the profile
(kernel inclusion).  With `profile_faithful` this is existence
of a coarsest faithful compression without any finiteness —
the finite content is computing it by splitting (§5). -/
theorem profile_coarsest {X A L Z W : Type} (T : FutureTable X A L)
    (q0 : X → W) (q : X → Z) (h : Faithful T q0 q) {x y : X}
    (hxy : q x = q y) : futureProfile T q0 x = futureProfile T q0 y :=
  (profile_kernel_iff_futureEq T q0 x y).mpr
    (faithful_kernel_futureEq T q0 q h hxy)

/-- Characterization, both directions in one statement: a
report `q` refining `q0` is faithful iff its kernel is
contained in future-indistinguishability *and* it is stable —
kernel containment alone does not give successor-fibre
stability at `q`'s own resolution (it gives it at `q0`'s).
The exact iff is: faithful ⟺ kernel ⊆ FutureEq ∧ stable. -/
theorem faithful_iff_kernel_and_stable {X A L Z W : Type}
    (T : FutureTable X A L) (q0 : X → W) (q : X → Z)
    (href : Refines q q0) :
    Faithful T q0 q ↔
      (∀ x y, q x = q y → FutureEq T q0 x y) ∧ Stable T q :=
  ⟨fun h => ⟨fun x y hxy => faithful_kernel_futureEq T q0 q h hxy, h.2⟩,
   fun h => ⟨href, h.2⟩⟩

/-- Uniqueness up to kernel equality: two coarsest faithful
compressions have the same kernel.  An isomorphism between the
quotient carriers additionally needs representative/section
data (priced Term), so kernel equality is the exact statement. -/
theorem coarsest_kernel_unique {X A L Z₁ Z₂ W : Type}
    (T : FutureTable X A L) (q0 : X → W) (q₁ : X → Z₁) (q₂ : X → Z₂)
    (h₁ : Faithful T q0 q₁) (h₂ : Faithful T q0 q₂)
    (hc₁ : ∀ (Z : Type) (q : X → Z), Faithful T q0 q →
      ∀ x y, q x = q y → q₁ x = q₁ y)
    (hc₂ : ∀ (Z : Type) (q : X → Z), Faithful T q0 q →
      ∀ x y, q x = q y → q₂ x = q₂ y) :
    ∀ x y, q₁ x = q₁ y ↔ q₂ x = q₂ y :=
  fun x y => ⟨fun h => hc₂ Z₁ q₁ h₁ x y h, fun h => hc₁ Z₂ q₂ h₂ x y h⟩

/-! ## 5. Signature splitting (paper §3), stabilization conditional

One split step refines a report by label, current block, and
per-action signature (successor block, enabled cost).  Iterates
refine `q0`; every faithful compression refines every iterate;
a stabilized iterate is faithful and coarsest.  That a
stabilized iterate exists on a finite carrier, with at most
`|X|-1` proper splits, is the counting argument owned by
`Compression.chain_bounded` / `ObservationalAdequacy.
finite_stabilization_bound` — cited as a priced Term, not
reproved; stabilization is a hypothesis here. -/

/-- One signature-splitting step. -/
def refineStep {X A L Z : Type} (T : FutureTable X A L) (q : X → Z)
    (x : X) : L × Z × (A → Option Z × Option Rat) :=
  (T.label x, q x, fun a =>
    ((T.step a x).map q,
     if (T.step a x).isSome then some (T.cost a x) else none))

/-- Iterated splitting from the initial report. -/
def refineIter {X A L W : Type} (T : FutureTable X A L) (q0 : X → W) :
    Nat → Type
  | 0 => W
  | n + 1 => L × refineIter T q0 n ×
      (A → Option (refineIter T q0 n) × Option Rat)

/-- The `n`-th splitting iterate as a report. -/
def refineReport {X A L W : Type} (T : FutureTable X A L) (q0 : X → W) :
    ∀ n, X → refineIter T q0 n
  | 0 => q0
  | n + 1 => refineStep T (refineReport T q0 n)

theorem refineStep_refines {X A L Z : Type} (T : FutureTable X A L)
    (q : X → Z) : Refines (refineStep T q) q :=
  fun x y hxy => congrArg (fun p => p.2.1) hxy

theorem refineReport_refines_initial {X A L W : Type}
    (T : FutureTable X A L) (q0 : X → W) :
    ∀ n, Refines (refineReport T q0 n) q0
  | 0 => fun _ _ h => h
  | n + 1 => fun x y hxy =>
      refineReport_refines_initial T q0 n x y
        (refineStep_refines T (refineReport T q0 n) x y hxy)

/-- Kernel monotonicity: each iterate refines the previous. -/
theorem refineReport_monotone {X A L W : Type} (T : FutureTable X A L)
    (q0 : X → W) (n : Nat) {x y : X}
    (h : refineReport T q0 (n + 1) x = refineReport T q0 (n + 1) y) :
    refineReport T q0 n x = refineReport T q0 n y :=
  refineStep_refines T (refineReport T q0 n) x y h

/-- Every faithful compression refines every splitting iterate
(paper §3: "any stable refinement of `q0` refines every
iteration", by induction). -/
theorem faithful_refines_refineReport {X A L Z W : Type}
    (T : FutureTable X A L) (q0 : X → W) (q : X → Z)
    (h : Faithful T q0 q) :
    ∀ n x y, q x = q y → refineReport T q0 n x = refineReport T q0 n y
  | 0, x, y, hxy => h.1 x y hxy
  | n + 1, x, y, hxy => by
    have ih := faithful_refines_refineReport T q0 q h n
    apply Prod.ext (stable_label T q h.2 hxy)
    apply Prod.ext (ih x y hxy)
    funext a
    show (refineStep T (refineReport T q0 n) x).2.2 a =
      (refineStep T (refineReport T q0 n) y).2.2 a
    have hs := stable_successor T q h.2 hxy a
    have hen := stable_enablement T q h.2 hxy a
    simp only [refineStep]
    apply Prod.ext
    · cases hx : T.step a x with
      | none =>
        cases hy : T.step a y with
        | none => rfl
        | some y' => simp [hx, hy] at hs
      | some x' =>
        cases hy : T.step a y with
        | none => simp [hx, hy] at hs
        | some y' =>
          have hq' : q x' = q y' := by
            rw [hx, hy] at hs; simpa using hs
          simp [refineStep, hx, hy, ih x' y' hq']
    · simp only [refineStep]
      rw [hen]
      cases hsome : (T.step a y).isSome with
      | false => simp [hsome]
      | true =>
        have hx : (T.step a x).isSome := by rw [hen, hsome]
        simp [hsome, stable_cost T q h.2 hxy a hx]

/-- A stabilized iterate (kernel unchanged by one more split)
is stable: its signature equality is exactly the fibre
conditions at its own resolution. -/
theorem stabilized_refineReport_stable {X A L W : Type}
    (T : FutureTable X A L) (q0 : X → W) (n : Nat)
    (hstab : ∀ x y, refineReport T q0 n x = refineReport T q0 n y →
      refineReport T q0 (n + 1) x = refineReport T q0 (n + 1) y) :
    Stable T (refineReport T q0 n) := by
  intro x y hxy
  have hnext := hstab x y hxy
  have hlabel : T.label x = T.label y := congrArg Prod.fst hnext
  have hsig := congrArg (fun p => p.2.2) hnext
  refine ⟨hlabel, fun a => ⟨?_, ?_⟩⟩
  · have ha := congrFun hsig a
    exact congrArg Prod.fst ha
  · intro hx
    have ha := congrFun hsig a
    have hcost := congrArg Prod.snd ha
    cases hxx : T.step a x with
    | none => simp [hxx] at hx
    | some x' =>
      cases hyy : T.step a y with
      | none =>
        have hm := congrArg Prod.fst ha
        simp [refineReport, refineStep, hxx, hyy] at hm
      | some y' =>
        simp only [refineReport, refineStep, hxx, hyy, Option.isSome_some, ↓reduceIte] at hcost
        exact Option.some.inj hcost

/-- A stabilized iterate is the coarsest faithful compression:
faithful, and refined by every faithful compression.  Existence
of a stabilized iterate on a finite carrier is the priced
counting Term (owners cited in the section header). -/
theorem stabilized_refineReport_coarsest {X A L W : Type}
    (T : FutureTable X A L) (q0 : X → W) (n : Nat)
    (hstab : ∀ x y, refineReport T q0 n x = refineReport T q0 n y →
      refineReport T q0 (n + 1) x = refineReport T q0 (n + 1) y) :
    Faithful T q0 (refineReport T q0 n) ∧
      ∀ (Z : Type) (q : X → Z), Faithful T q0 q →
        ∀ x y, q x = q y → refineReport T q0 n x = refineReport T q0 n y :=
  ⟨⟨refineReport_refines_initial T q0 n,
    stabilized_refineReport_stable T q0 n hstab⟩,
   fun _ q h x y hxy => faithful_refines_refineReport T q0 q h n x y hxy⟩

/-! ## 6. Bounded horizon and word-class relativity

Faithfulness for words of length `≤ h` (a fuel bound, in
piece-2 terms) is strictly weaker than faithfulness, for every
`h`.  Enlarging the declared word class can only destroy
faithfulness, never create it. -/

/-- Indistinguishability by words of length at most `h`. -/
def HorizonEq {X A L W : Type} (T : FutureTable X A L) (q0 : X → W)
    (h : Nat) (x y : X) : Prop :=
  ∀ w : List A, w.length ≤ h →
    (runWord T w x).map q0 = (runWord T w y).map q0 ∧
      wordCost T w x = wordCost T w y

/-- Horizon 0 sees only the current report. -/
theorem horizonEq_zero_iff {X A L W : Type} (T : FutureTable X A L)
    (q0 : X → W) (x y : X) : HorizonEq T q0 0 x y ↔ q0 x = q0 y := by
  constructor
  · intro h
    have h0 := (h [] (Nat.le_refl 0)).1
    simpa [runWord] using h0
  · intro h w hw
    have : w = [] := by cases w with | nil => rfl | cons a t => simp at hw
    subst this
    exact ⟨by simp [runWord, h], rfl⟩

theorem horizonEq_mono {X A L W : Type} (T : FutureTable X A L)
    (q0 : X → W) {h : Nat} {x y : X}
    (hxy : HorizonEq T q0 (h + 1) x y) : HorizonEq T q0 h x y :=
  fun w hw => hxy w (Nat.le_succ_of_le hw)

theorem futureEq_iff_all_horizons {X A L W : Type} (T : FutureTable X A L)
    (q0 : X → W) (x y : X) :
    FutureEq T q0 x y ↔ ∀ h, HorizonEq T q0 h x y :=
  ⟨fun h _ w _ => h w, fun h w => h w.length w (Nat.le_refl _)⟩

/-- Faithful implies indistinguishable at every horizon
(fuel-bounded futures included). -/
theorem faithful_horizonEq {X A L Z W : Type} (T : FutureTable X A L)
    (q0 : X → W) (q : X → Z) (h : Faithful T q0 q) (n : Nat)
    {x y : X} (hxy : q x = q y) : HorizonEq T q0 n x y :=
  fun w _ => faithful_kernel_futureEq T q0 q h hxy w

/-- Faithfulness relative to a declared word class `W`. -/
def FaithfulFor {X A L Z W : Type} (T : FutureTable X A L)
    (q0 : X → W) (words : List A → Prop) (q : X → Z) : Prop :=
  Refines q q0 ∧ ∀ x y, q x = q y → ∀ w, words w →
    (runWord T w x).map q0 = (runWord T w y).map q0 ∧
      wordCost T w x = wordCost T w y

/-- Class monotonicity, correct direction: faithfulness for a
larger word class implies faithfulness for a smaller one.
The converse fails (`class_enlargement_countermodel`). -/
theorem faithfulFor_mono {X A L Z W : Type} (T : FutureTable X A L)
    (q0 : X → W) {words words' : List A → Prop} (q : X → Z)
    (hsub : ∀ w, words w → words' w)
    (h : FaithfulFor T q0 words' q) : FaithfulFor T q0 words q :=
  ⟨h.1, fun x y hxy w hw => h.2 x y hxy w (hsub w hw)⟩

/-! ## 7. Countermodels (paper §4 and horizon/class failures)

Concrete tables on `Fin 3` (states `a=0, b=1, t=2`), one action
`finish` unless stated.  Current report identifies `a` and `b`. -/

/-- Paper §4 cost table: `a,b` report `0`, both finish to `t`,
costs `1` vs `3`. -/
def costTable : FutureTable (Fin 3) Unit Nat where
  label := fun x => if x = 2 then 1 else 0
  step := fun _ x => if x = 2 then none else some 2
  cost := fun _ x => if x = 0 then 1 else 3

/-- The current-output report of §4: `a,b ↦ 0`, `t ↦ 1`. -/
def currentReport : Fin 3 → Nat := fun x => if x = 2 then 1 else 0

/-- Output-only compression is not future-faithful: the current
report merges `a` and `b`, whose enabled costs differ.  The
accidental task value (current answer `0`) is nevertheless
preserved — task-value preservation is strictly weaker. -/
theorem output_only_not_faithful :
    currentReport 0 = currentReport 1 ∧
      ¬ Stable costTable currentReport ∧
      ¬ FutureEq costTable currentReport 0 1 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have hc := stable_cost costTable currentReport h (x := (0 : Fin 3))
      (y := (1 : Fin 3)) rfl () (by decide)
    simp [costTable] at hc
  · intro h
    have hc := (h [()]).2
    simp [wordCost, costTable] at hc
    rw [Rat.add_zero, Rat.add_zero] at hc
    exact absurd hc (by decide)

/-- Enablement variant (§4): disabling `finish` at `b` destroys
future capability while the current report still merges `a,b`. -/
def enableTable : FutureTable (Fin 3) Unit Nat where
  label := fun x => if x = 2 then 1 else 0
  step := fun _ x => if x = 0 then some 2 else none
  cost := fun _ _ => 1

theorem enablement_not_faithful :
    currentReport 0 = currentReport 1 ∧
      ¬ Stable enableTable currentReport := by
  refine ⟨rfl, ?_⟩
  intro h
  have hen := stable_enablement enableTable currentReport h (x := (0 : Fin 3)) (y := (1 : Fin 3)) rfl ()
  simp [enableTable] at hen

/-- Class enlargement destroys faithfulness: the current report
is faithful for the empty word class (current answers only)
but not for all words.  Converse of `faithfulFor_mono` fails. -/
theorem class_enlargement_countermodel :
    FaithfulFor costTable currentReport (fun w => w = []) currentReport ∧
      ¬ FaithfulFor costTable currentReport (fun _ => True) currentReport := by
  constructor
  · refine ⟨fun _ _ h => h, fun x y hxy w hw => ?_⟩
    subst hw
    exact ⟨by simp [runWord, hxy], rfl⟩
  · intro h
    have hc := (h.2 0 1 rfl [()] trivial).2
    simp [wordCost, costTable] at hc
    rw [Rat.add_zero, Rat.add_zero] at hc
    exact absurd hc (by decide)

/-- Horizon countermodel family: for every `h`, states `0,1` of
the successor chain are indistinguishable by words of length
`≤ h` but distinguished at length `h+1` (the report fires only
at state `h+2`).  Bounded-horizon (fuel-bounded) faithfulness
never implies faithfulness. -/
def chainTable : FutureTable Nat Unit Nat where
  label := fun _ => 0
  step := fun _ x => some (x + 1)
  cost := fun _ _ => 1

theorem chain_runWord (w : List Unit) (x : Nat) :
    runWord chainTable w x = some (x + w.length) := by
  induction w generalizing x with
  | nil => simp [runWord]
  | cons a w ih =>
    have hstep : chainTable.step a x = some (x + 1) := rfl
    simp only [runWord, hstep, List.length_cons]
    rw [ih]
    congr 1
    omega

theorem chain_wordCost (w : List Unit) (x : Nat) :
    wordCost chainTable w x = some (w.length : Rat) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have hstep : chainTable.step a x = some (x + 1) := rfl
    have hcost : chainTable.cost a x = 1 := rfl
    simp only [wordCost, hstep, hcost, ih, List.length_cons,
      Option.map_some]
    rw [Rat.natCast_add]
    exact congrArg some (Rat.add_comm 1 _)

theorem horizon_not_succ (h : Nat) :
    HorizonEq chainTable (fun z => if z = h + 2 then 1 else 0) h 0 1 ∧
      ¬ HorizonEq chainTable (fun z => if z = h + 2 then 1 else 0)
        (h + 1) 0 1 := by
  constructor
  · intro w hw
    rw [chain_runWord, chain_runWord, chain_wordCost, chain_wordCost]
    constructor
    · simp only [Option.map_some]
      have h1 : ¬ (w.length = h + 2) := by omega
      have h2 : ¬ (1 + w.length = h + 2) := by omega
      simp [h1, h2]
    · rfl
  · intro hcon
    have hw := (hcon (List.replicate (h + 1) ()) (by simp)).1
    rw [chain_runWord, chain_runWord] at hw
    simp at hw
    omega

/-! ## 8. Cost optima: fewest operations ≠ cheapest; positive
loops cannot improve (paper §§4–5)

General cycle-segment erasure and the simple-path optimum
(`≤ |X|-1` transitions) are finite-enumeration claims: the
controls verify them exhaustively on small tables against a
Dijkstra oracle, and the source replay enumerates simple paths.
Here: the concrete §4/§5 table and the self-loop lemma. -/

/-- A positive-cost self-loop strictly increases word cost:
prepending it to any legal word gives a legal word of strictly
greater cost, so it cannot improve a resolution.  Positivity is
essential and explicit. -/
theorem positive_self_loop_increases {X A L : Type}
    (T : FutureTable X A L) (a : A) (x : X) (w : List A)
    (hloop : T.step a x = some x) (hpos : 0 < T.cost a x)
    {c : Rat} (hc : wordCost T w x = some c) :
    wordCost T (a :: w) x = some (T.cost a x + c) ∧
      c < T.cost a x + c := by
  constructor
  · simp [wordCost, hloop, hc]
  · have h2 : 0 + c < T.cost a x + c := Rat.add_lt_add_right.mpr hpos
    rwa [Rat.zero_add] at h2

/-- Paper §5 route table: `r=0, s=1, t=2`; actions
`direct=0` (r→t, 5), `next=1` (r→s, 1), `finish=2` (s→t, 1),
`loop=3` (r→r, 1). -/
def routeTable : FutureTable (Fin 3) (Fin 4) Nat where
  label := fun x => if x = 2 then 1 else 0
  step := fun a x =>
    if a = 0 ∧ x = 0 then some 2
    else if a = 1 ∧ x = 0 then some 1
    else if a = 2 ∧ x = 1 then some 2
    else if a = 3 ∧ x = 0 then some 0
    else none
  cost := fun a _ => if a = 0 then 5 else 1

/-- The two-operation route (cost 2) beats the one-operation
route (cost 5): fewest operations is not cheapest.  The loop
route costs 3, worse than 2, as the lemma predicts. -/
theorem fewest_operations_not_cheapest :
    wordCost routeTable [0] 0 = some 5 ∧
      wordCost routeTable [1, 2] 0 = some 2 ∧
      wordCost routeTable [3, 1, 2] 0 = some 3 ∧
      runWord routeTable [1, 2] 0 = some 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [wordCost, runWord, routeTable, Rat.add_zero] <;>
    first
      | rfl
      | (show ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat)
         rw [← Rat.natCast_add])
      | (show ((1 : Nat) : Rat) + (((1 : Nat) : Rat) + ((1 : Nat) : Rat)) =
           ((3 : Nat) : Rat)
         rw [← Rat.natCast_add, ← Rat.natCast_add])

/-! ## 9. The adequacy bridge (GENERALIZATION verdict)

Discovery adequacy (`TransformationDescent.Adequate p t`:
`∀ x y, p x = p y → p (t x) = p (t y)` for a total `t`) is the
successor-fibre clause alone.  016 stability is that clause for
every totalised action, plus fibre-constancy of label,
enablement, and enabled cost.  Hence generalization, strictly:
adequacy can hold while stability fails on cost alone. -/

/-- Stability implies adequacy for every totalised action, plus
fibre-constant label/enablement/cost. -/
theorem stable_implies_adequate_and_observables {X A L Z : Type}
    (T : FutureTable X A L) (q : X → Z) (h : Stable T q) :
    (∀ (a : A) (t : X → X), (∀ x, T.step a x = some (t x)) →
      ∀ x y, q x = q y → q (t x) = q (t y)) ∧
    (∀ x y, q x = q y → T.label x = T.label y) ∧
    (∀ a x y, q x = q y → (T.step a x).isSome = (T.step a y).isSome) ∧
    (∀ a x y, q x = q y → (T.step a x).isSome →
      T.cost a x = T.cost a y) := by
  refine ⟨?_, fun x y hxy => stable_label T q h hxy,
    fun a x y hxy => stable_enablement T q h hxy a,
    fun a x y hxy hx => stable_cost T q h hxy a hx⟩
  intro a t ht x y hxy
  have hs := stable_successor T q h hxy a
  rw [ht x, ht y] at hs
  simpa using hs

/-- Converse, with the extra observables supplied: adequacy for
every totalised action plus fibre-constant label, enablement,
and enabled cost is exactly stability.  (Enablement is needed
separately only because totalisation is unavailable at disabled
states; successor-fibre equality then forces the rest.) -/
theorem stable_of_adequate_and_observables {X A L Z : Type}
    (T : FutureTable X A L) (q : X → Z)
    (hlab : ∀ x y, q x = q y → T.label x = T.label y)
    (hen : ∀ a x y, q x = q y → (T.step a x).isSome = (T.step a y).isSome)
    (hcost : ∀ a x y, q x = q y → (T.step a x).isSome →
      T.cost a x = T.cost a y)
    (had : ∀ a x x' y y', q x = q y → T.step a x = some x' →
      T.step a y = some y' → q x' = q y') :
    Stable T q := by
  intro x y hxy
  refine ⟨hlab x y hxy, fun a => ⟨?_, fun hx => hcost a x y hxy hx⟩⟩
  cases hx : T.step a x with
  | none =>
    cases hy : T.step a y with
    | none => rfl
    | some y' =>
      have h1 := hen a x y hxy
      simp [hx, hy] at h1
  | some x' =>
    cases hy : T.step a y with
    | none =>
      have h1 := hen a x y hxy
      simp [hx, hy] at h1
    | some y' =>
      simp [hx, hy, had a x x' y y' hxy hx hy]

/-- Strictness: Discovery adequacy for the (total) finish
transition holds for the current report, label and enablement
are fibre-constant, yet stability fails on cost alone.  So 016
is not an instance of adequacy; the cost observable is real
residue. -/
theorem adequacy_not_stable_cost :
    (∀ x y, currentReport x = currentReport y →
      currentReport (if x = 2 then 2 else 2) =
        currentReport (if y = 2 then 2 else 2)) ∧
    ¬ Stable costTable currentReport :=
  ⟨fun x y _ => by by_cases hx : x = 2 <;> by_cases hy : y = 2 <;> simp [hx, hy],
   output_only_not_faithful.2.1⟩

#print axioms stable_of_descends
#print axioms descends_of_stable_with_section
#print axioms stable_word
#print axioms stable_resolution_costs
#print axioms profile_stable
#print axioms profile_coarsest
#print axioms stabilized_refineReport_coarsest
#print axioms horizon_not_succ
#print axioms output_only_not_faithful
#print axioms fewest_operations_not_cheapest
#print axioms adequacy_not_stable_cost

/-- On `costTable`, states `0` and `1` share the endpoint label and
enablement of `finish`, and their enabled costs differ. Erasing the
cost leaves a different claim from `Stable`. -/
private theorem label_and_enablement_agree_cost_separates :
    costTable.label 0 = costTable.label 1 ∧
      (costTable.step () 0).isSome = (costTable.step () 1).isSome ∧
      costTable.cost () 0 ≠ costTable.cost () 1 ∧
      ¬ Stable costTable currentReport := by
  refine ⟨rfl, ?_, ?_, output_only_not_faithful.2.1⟩
  · decide
  · decide

#print axioms label_and_enablement_agree_cost_separates

end Aleph.Discovery.Pfp

/-! ## Public theorem axiom census -/

#print axioms Aleph.Discovery.Pfp.chain_runWord
#print axioms Aleph.Discovery.Pfp.chain_wordCost
#print axioms Aleph.Discovery.Pfp.class_enlargement_countermodel
#print axioms Aleph.Discovery.Pfp.coarsest_kernel_unique
#print axioms Aleph.Discovery.Pfp.descends_unique_on_image
#print axioms Aleph.Discovery.Pfp.enablement_not_faithful
#print axioms Aleph.Discovery.Pfp.faithfulFor_mono
#print axioms Aleph.Discovery.Pfp.faithful_horizonEq
#print axioms Aleph.Discovery.Pfp.faithful_iff_kernel_and_stable
#print axioms Aleph.Discovery.Pfp.faithful_kernel_futureEq
#print axioms Aleph.Discovery.Pfp.faithful_refines_refineReport
#print axioms Aleph.Discovery.Pfp.futureEq_iff_all_horizons
#print axioms Aleph.Discovery.Pfp.horizonEq_mono
#print axioms Aleph.Discovery.Pfp.horizonEq_zero_iff
#print axioms Aleph.Discovery.Pfp.positive_self_loop_increases
#print axioms Aleph.Discovery.Pfp.profile_faithful
#print axioms Aleph.Discovery.Pfp.profile_kernel_iff_futureEq
#print axioms Aleph.Discovery.Pfp.profile_refines
#print axioms Aleph.Discovery.Pfp.refineReport_monotone
#print axioms Aleph.Discovery.Pfp.refineReport_refines_initial
#print axioms Aleph.Discovery.Pfp.refineStep_refines
#print axioms Aleph.Discovery.Pfp.runWord_nil
#print axioms Aleph.Discovery.Pfp.stabilized_refineReport_stable
#print axioms Aleph.Discovery.Pfp.stable_cost
#print axioms Aleph.Discovery.Pfp.stable_enablement
#print axioms Aleph.Discovery.Pfp.stable_endpoint_label
#print axioms Aleph.Discovery.Pfp.stable_implies_adequate_and_observables
#print axioms Aleph.Discovery.Pfp.stable_label
#print axioms Aleph.Discovery.Pfp.stable_of_adequate_and_observables
#print axioms Aleph.Discovery.Pfp.stable_of_injective
#print axioms Aleph.Discovery.Pfp.stable_of_no_actions
#print axioms Aleph.Discovery.Pfp.stable_successor
#print axioms Aleph.Discovery.Pfp.wordCost_nil
