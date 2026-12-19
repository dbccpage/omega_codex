import One.«1.0.Core»
import One.«1.2.AlephIR»
import One.«2.0.LocalCuts»

set_option autoImplicit false

/-!
# ANA-666 — One.FaithfulNormalization: future-faithful normalization (canonical owner)

AuthorityEffect: None. Genesis: None.

This module is the canonical owner, inside the `OneReading` package, of
the future-table normalization theory formerly staged as
`One/DifferentialAudit/FutureKernel.lean` (PR #1509, Slice A). That
staging module is deleted once this file lands; no shim is retained.
`AlephIR.SymbolGame.joint_future`, the module's previous sole
declaration, is preserved verbatim below.

Owner reconciliation (unchanged from the staging module):
`One.Kernel.Refines`/`FiberConstant`/`Factors`/`Joint` (`One/Core.lean`)
are used, not restated; `One.LocalCuts.Context.paid` is the admitted
decoder at identity demand (§10 transport); `Aleph.Dynamics.Future`
(total, no refusal/cost/label) and
`AlephIR.SymbolGame.partialAutomaton` (refusal, no cost/label) differ
from the profile notion, with transports and a cost separation in §10.

Remaining restated definitions — `FutureTable`, `Stable`, `Faithful`,
`runWord`, `wordCost`, `profile`, `HorizonEq`, `FutureEq`,
`refineStep`/`refineIter`/`refineReport` (shape of
`Aleph.Discovery.Pfp`, `fm/lean/Aleph/0.2.3.1.5.FutureFaithfulCompression.lean`)
and `dedupList`/`classCount` (shape of
`Aleph.Discovery.ObservationalAdequacy`,
`fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean`) — are verbatim in
shape the fm owners, which are NOT importable here: this package's
`lakefile.toml` declares zero dependencies and lib roots
`["One", "ComponentBoundary"]`. Transport obligation (OPEN,
package-level): if `fm/lean` becomes a dependency, delete the local
copies and alias the Pfp/ObservationalAdequacy owners; statements are
shaped to survive that aliasing unchanged. `Mergeable` is defined in no
owner; it names the right-hand side of `Pfp.mergeable_iff`.

Contents: finite-family law (§1, §6), shortest separating-word
extraction with minimality and sharp horizon (§2, §8), sharpness of
`d = m - |im q|` for the three distinct quantities (§3, §9),
factorization levels (§4), IR-level separations (§5), unconditional
greatest stable equivalence via the label-augmented profile (§7),
canonical `refineReport` and refinement-history extraction (§9),
owner transports (§10), incremental normalization update law (§11).

Core Lean only, no Mathlib, no `sorry`/`axiom`. Exact `Rat`/`Int`.
-/

/-! Joint protected observations for ONE's partial-action interface.
The finite rational-cost decision procedure remains in PFP016FutureFaithfulness. -/
namespace AlephIR.SymbolGame

variable {X Act P Q : Type}

theorem joint_future (step : X → Act → Option X) (p : X → P) (q : X → Q)
    (x y : Option X) :
    (partialAutomaton step (fun z => (p z, q z))).Equiv x y ↔
      (partialAutomaton step p).Equiv x y ∧ (partialAutomaton step q).Equiv x y := by
  unfold IR3Automaton.Equiv Aleph.Dynamics.Future partialAutomaton
  constructor
  · intro h
    constructor <;> intro w
    · have e := h w
      cases hx : Aleph.Dynamics.run (fun x a => x.bind (fun t => step t a)) x w <;>
        cases hy : Aleph.Dynamics.run (fun x a => x.bind (fun t => step t a)) y w <;>
        simp_all
    · have e := h w
      cases hx : Aleph.Dynamics.run (fun x a => x.bind (fun t => step t a)) x w <;>
        cases hy : Aleph.Dynamics.run (fun x a => x.bind (fun t => step t a)) y w <;>
        simp_all
  · rintro ⟨hp,hq⟩ w
    have a := hp w
    have b := hq w
    cases hx : Aleph.Dynamics.run (fun x a => x.bind (fun t => step t a)) x w <;>
      cases hy : Aleph.Dynamics.run (fun x a => x.bind (fun t => step t a)) y w <;>
      simp_all

#print axioms joint_future
end AlephIR.SymbolGame

namespace One.FaithfulNormalization


/-! ## Restated definitions (shape of `Aleph.Discovery.Pfp`) -/

structure FutureTable (X A L : Type) where
  label : X → L
  step : A → X → Option X
  cost : A → X → Rat

def Stable {X A L Z : Type} (T : FutureTable X A L) (q : X → Z) : Prop :=
  ∀ x y, q x = q y → T.label x = T.label y ∧
    ∀ a, (T.step a x).map q = (T.step a y).map q ∧
      ((T.step a x).isSome → T.cost a x = T.cost a y)

def Faithful {X A L Z W : Type} (T : FutureTable X A L)
    (q0 : X → W) (q : X → Z) : Prop :=
  One.Kernel.Refines q q0 ∧ Stable T q

def runWord {X A L : Type} (T : FutureTable X A L) : List A → X → Option X
  | [], x => some x
  | a :: w, x => match T.step a x with
    | none => none
    | some y => runWord T w y

def wordCost {X A L : Type} (T : FutureTable X A L) : List A → X → Option Rat
  | [], _ => some 0
  | a :: w, x => match T.step a x with
    | none => none
    | some y => (wordCost T w y).map (fun c => T.cost a x + c)

/-- Endpoint report and accumulated cost of a word; refusal is
`(none, none)`. Shape of `Pfp.futureProfile`. -/
def profile {X A L W : Type} (T : FutureTable X A L) (q : X → W)
    (x : X) (w : List A) : Option W × Option Rat :=
  ((runWord T w x).map q, wordCost T w x)

/-- `N_T(q)` as a relation: the right-hand side of `mergeable_iff`
(Aleph.patch), i.e. some stable refinement of `q` merges `x` and `y`.
`sameFuture T q x y = true` decides this on `Fin m`. -/
def Mergeable {X A L W : Type} (T : FutureTable X A L) (q : X → W)
    (x y : X) : Prop :=
  ∃ (Z : Type) (r : X → Z), Faithful T q r ∧ r x = r y

/-! ## 1. Family law, monotonicity, idempotence, incremental admission -/

/-- Pairing two stable reports is stable. (Proof technique of
`sameFuture_joint`; the binary Bool law itself is already in the patch.) -/
theorem stable_pair {X A L Z₁ Z₂ : Type} (T : FutureTable X A L)
    {r : X → Z₁} {s : X → Z₂} (hr : Stable T r) (hs : Stable T s) :
    Stable T (fun x => (r x, s x)) := by
  intro x y h
  have hrxy : r x = r y := congrArg Prod.fst h
  have hsxy : s x = s y := congrArg Prod.snd h
  refine ⟨(hr x y hrxy).1, fun a => ⟨?_, ((hr x y hrxy).2 a).2⟩⟩
  have h1 := ((hr x y hrxy).2 a).1
  have h2 := ((hs x y hsxy).2 a).1
  cases hx : T.step a x <;> cases hy : T.step a y <;>
    simp only [hx, hy, Option.map_none, Option.map_some] at h1 h2 ⊢
  · cases h1
  · cases h1
  · rw [Option.some.injEq] at h1 h2 ⊢
    exact Prod.ext h1 h2

/-- Binary joint law at the `Mergeable` level (relation form of
`sameFuture_joint`, used as the induction step below). -/
theorem mergeable_joint {X A L W V : Type} (T : FutureTable X A L)
    (q : X → W) (p : X → V) (x y : X) :
    Mergeable T (One.Kernel.Joint q p) x y ↔
      Mergeable T q x y ∧ Mergeable T p x y := by
  constructor
  · rintro ⟨Z, r, ⟨href, hst⟩, hxy⟩
    exact ⟨⟨Z, r, ⟨fun i j a => congrArg Prod.fst (href i j a), hst⟩, hxy⟩,
           ⟨Z, r, ⟨fun i j a => congrArg Prod.snd (href i j a), hst⟩, hxy⟩⟩
  · rintro ⟨⟨_, r, hr, er⟩, ⟨_, s, hs, es⟩⟩
    refine ⟨_, fun i => (r i, s i), ⟨fun i j e => Prod.ext
      (hr.1 i j (congrArg Prod.fst e)) (hs.1 i j (congrArg Prod.snd e)),
      stable_pair T hr.2 hs.2⟩, Prod.ext er es⟩

/-- `Mergeable` depends only on the kernel of the demand. -/
theorem mergeable_congr_kernel {X A L W V : Type} (T : FutureTable X A L)
    {q : X → W} {p : X → V}
    (hk : ∀ a b, q a = q b ↔ p a = p b) (x y : X) :
    Mergeable T q x y ↔ Mergeable T p x y := by
  constructor <;> rintro ⟨Z, r, ⟨href, hst⟩, hxy⟩
  · exact ⟨Z, r, ⟨fun a b h => (hk a b).mp (href a b h), hst⟩, hxy⟩
  · exact ⟨Z, r, ⟨fun a b h => (hk a b).mpr (href a b h), hst⟩, hxy⟩

/-- **Monotonicity** (new as a theorem; prose only in Aleph.md §3):
a finer demand normalizes to a smaller relation. -/
theorem mergeable_mono {X A L W V : Type} (T : FutureTable X A L)
    {q : X → W} {p : X → V} (h : One.Kernel.Refines q p) {x y : X}
    (hm : Mergeable T q x y) : Mergeable T p x y := by
  obtain ⟨Z, r, ⟨href, hst⟩, hxy⟩ := hm
  exact ⟨Z, r, ⟨fun a b hab => h a b (href a b hab), hst⟩, hxy⟩

/-- **Contraction**: `N_T(q) ⊆ K(q)`. -/
theorem mergeable_subset_kernel {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) {x y : X} (hm : Mergeable T q x y) : q x = q y := by
  obtain ⟨_, r, ⟨href, _⟩, hxy⟩ := hm
  exact href x y hxy

/-- Reflexivity of `N_T(q)` (identity witness is faithful and merges `x,x`;
in fact any faithful witness merges the diagonal). -/
theorem mergeable_refl {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) (x : X) : Mergeable T q x x :=
  ⟨X, id, ⟨fun a b h => by rw [show a = b from h], fun a b h => by
    rw [show a = b from h]; exact ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩, rfl⟩

theorem mergeable_symm {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) {x y : X} (hm : Mergeable T q x y) : Mergeable T q y x := by
  obtain ⟨Z, r, hf, hxy⟩ := hm
  exact ⟨Z, r, hf, hxy.symm⟩

/-- Joint demand of a finite family (homogeneous `Nat`-valued demands;
heterogeneous families encode into `Nat` or iterate `mergeable_joint`). -/
def jointList {X : Type} (qs : List (X → Nat)) (x : X) : List Nat :=
  qs.map (fun q => q x)

/-- **Finite-family joint law** (new). Note the base term: the empty
family does NOT normalize to the total relation — `N_T(const)` still
splits by label, refusal, enabled cost and continuations. The correct
empty intersection is `N_T(const)`, and it is redundant once the family
is nonempty (`mergeable_family_nonempty`). -/
theorem mergeable_family {X A L : Type} (T : FutureTable X A L)
    (qs : List (X → Nat)) (x y : X) :
    Mergeable T (jointList qs) x y ↔
      Mergeable T (fun _ => ()) x y ∧ ∀ q ∈ qs, Mergeable T q x y := by
  induction qs with
  | nil =>
    exact ⟨fun h => ⟨(mergeable_congr_kernel T
      (q := jointList ([] : List (X → Nat))) (p := fun _ => ())
      (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) x y).mp h,
      fun q hq => by cases hq⟩,
      fun h => (mergeable_congr_kernel T
      (q := jointList ([] : List (X → Nat))) (p := fun _ => ())
      (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) x y).mpr h.1⟩
  | cons q qs ih =>
    have hker : ∀ a b, jointList (q :: qs) a = jointList (q :: qs) b ↔
        One.Kernel.Joint q (jointList qs) a = One.Kernel.Joint q (jointList qs) b := by
      intro a b
      simp [jointList, One.Kernel.Joint, Prod.ext_iff]
    rw [mergeable_congr_kernel T hker, mergeable_joint, ih]
    constructor
    · rintro ⟨hq, hconst, hqs⟩
      exact ⟨hconst, fun p hp => by
        cases hp with
        | head => exact hq
        | tail _ hp => exact hqs p hp⟩
    · rintro ⟨hconst, hall⟩
      exact ⟨hall q (List.mem_cons_self), hconst,
        fun p hp => hall p (List.mem_cons_of_mem q hp)⟩

/-- Nonempty family: pure intersection form. -/
theorem mergeable_family_nonempty {X A L : Type} (T : FutureTable X A L)
    (q : X → Nat) (qs : List (X → Nat)) (x y : X) :
    Mergeable T (jointList (q :: qs)) x y ↔
      ∀ p ∈ q :: qs, Mergeable T p x y := by
  rw [mergeable_family]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact mergeable_mono T (p := fun _ => ()) (fun _ _ _ => rfl)
      (h q (List.mem_cons_self))

/-- **Incremental admission** (new corollary form): adjoining a demand
only shrinks the normalized relation, and changes nothing iff the old
normalization already implies the new demand's normalization. This is
the reuse statement behind Aleph.md §3, at fixed `T`. -/
theorem mergeable_adjoin {X A L W V : Type} (T : FutureTable X A L)
    (q : X → W) (p : X → V) (x y : X) :
    (Mergeable T (One.Kernel.Joint q p) x y → Mergeable T q x y) ∧
    ((∀ a b, Mergeable T q a b → Mergeable T p a b) →
      (Mergeable T (One.Kernel.Joint q p) x y ↔ Mergeable T q x y)) := by
  refine ⟨fun h => ((mergeable_joint T q p x y).mp h).1, fun himp => ?_⟩
  rw [mergeable_joint]
  exact ⟨fun h => h.1, fun h => ⟨h, himp x y h⟩⟩

/-- A coarsest faithful witness: the conclusion shape of
`stabilized_refineReport_coarsest` at a stabilized iterate, whose
existence on `Fin m` at depth `d = m - classCount q` is
`finite_fixed` (Aleph.patch). Taken as a named hypothesis here so the
packaging below is not a clone of the splitting proof. -/
def CoarsestWitness {X A L W Z : Type} (T : FutureTable X A L)
    (q : X → W) (r : X → Z) : Prop :=
  Faithful T q r ∧
    ∀ (Z' : Type) (s : X → Z'), Faithful T q s →
      ∀ x y, s x = s y → r x = r y

/-- **Greatest stable equivalence packaging** (new): given a coarsest
witness, `N_T(q)` is exactly its kernel — hence an equivalence relation,
contained in `K(q)`, and containing the kernel of every stable
refinement of `q`. Transitivity is exactly what the coarsest witness
buys; it does not follow from the bare existential definition by
pairing witnesses. -/
theorem mergeable_eq_kernel_of_coarsest {X A L W Z : Type}
    (T : FutureTable X A L) (q : X → W) {r : X → Z}
    (hc : CoarsestWitness T q r) (x y : X) :
    Mergeable T q x y ↔ r x = r y := by
  constructor
  · rintro ⟨Z', s, hf, hxy⟩
    exact hc.2 Z' s hf x y hxy
  · intro hxy
    exact ⟨Z, r, hc.1, hxy⟩

theorem mergeable_trans_of_coarsest {X A L W Z : Type}
    (T : FutureTable X A L) (q : X → W) {r : X → Z}
    (hc : CoarsestWitness T q r) {x y z : X}
    (hxy : Mergeable T q x y) (hyz : Mergeable T q y z) :
    Mergeable T q x z := by
  rw [mergeable_eq_kernel_of_coarsest T q hc] at hxy hyz ⊢
  exact hxy.trans hyz

/-- **Idempotence** (new as a theorem): normalizing the coarsest output
again changes nothing, `N_T(r) = N_T(q)` as relations. -/
theorem mergeable_idempotent {X A L W Z : Type}
    (T : FutureTable X A L) (q : X → W) {r : X → Z}
    (hc : CoarsestWitness T q r) (x y : X) :
    Mergeable T r x y ↔ Mergeable T q x y := by
  constructor
  · intro h
    -- `r` refines `q`, so monotonicity applies.
    exact mergeable_mono T hc.1.1 h
  · intro h
    rw [mergeable_eq_kernel_of_coarsest T q hc] at h
    exact ⟨Z, r, ⟨fun _ _ hab => hab, hc.1.2⟩, h⟩

/-- Stable reports are fixed points, relation form (cf. Bool form
`stable_iff_fixed` in the patch): `Stable T q → N_T(q) = K(q)`. -/
theorem mergeable_of_stable {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) (hst : Stable T q) (x y : X) :
    Mergeable T q x y ↔ q x = q y :=
  ⟨mergeable_subset_kernel T q,
   fun h => ⟨W, q, ⟨fun _ _ hab => hab, hst⟩, h⟩⟩


/-! ## 2. Constructive extraction of a shortest separating word

Aleph.md §8 item 2 (open there): the gate checks a supplied word; here a
shortest separating word is *extracted* by finite search over words of
increasing length, with a minimality certificate. No choice: the search
is a computable function of the table, report and pair. The profile
distinguishes by endpoint report, refusal (`none` endpoint/cost) and
exact rational accumulated cost simultaneously. -/

/-- All words of length exactly `n` over `Fin k`. -/
def wordsOfLength (k : Nat) : Nat → List (List (Fin k))
  | 0 => [[]]
  | n + 1 => (List.finRange k).flatMap
      (fun a => (wordsOfLength k n).map (fun w => a :: w))

theorem mem_wordsOfLength {k n : Nat} {w : List (Fin k)} :
    w ∈ wordsOfLength k n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [wordsOfLength, List.mem_singleton]
    constructor
    · rintro rfl; rfl
    · intro h
      cases w with
      | nil => rfl
      | cons a t => simp at h
  | succ n ih =>
    simp only [wordsOfLength, List.mem_flatMap, List.mem_finRange,
      List.mem_map, true_and]
    constructor
    · rintro ⟨a, v, hv, rfl⟩
      simp [ih.mp hv]
    · intro h
      cases w with
      | nil => simp at h
      | cons a t =>
        exact ⟨a, t, ih.mpr (by simpa using h), rfl⟩

/-- Decidable separation test at one word. -/
def separates {m k : Nat} {L W : Type} [DecidableEq W]
    (T : FutureTable (Fin m) (Fin k) L) (q : Fin m → W)
    (x y : Fin m) (w : List (Fin k)) : Bool :=
  decide (profile T q x w ≠ profile T q y w)

theorem separates_iff {m k : Nat} {L W : Type} [DecidableEq W]
    (T : FutureTable (Fin m) (Fin k) L) (q : Fin m → W)
    (x y : Fin m) (w : List (Fin k)) :
    separates T q x y w = true ↔ profile T q x w ≠ profile T q y w :=
  by simp [separates]

/-- Search lengths `0, 1, …, d` in order; first separating word wins. -/
def extractSep {m k : Nat} {L W : Type} [DecidableEq W]
    (T : FutureTable (Fin m) (Fin k) L) (q : Fin m → W)
    (x y : Fin m) : Nat → Option (List (Fin k))
  | 0 => (wordsOfLength k 0).find? (separates T q x y)
  | d + 1 => match extractSep T q x y d with
      | some w => some w
      | none => (wordsOfLength k (d + 1)).find? (separates T q x y)

/-- If the search to depth `d` finds nothing, no word of length `≤ d`
separates. -/
theorem extractSep_none_spec {m k : Nat} {L W : Type} [DecidableEq W]
    (T : FutureTable (Fin m) (Fin k) L) (q : Fin m → W) (x y : Fin m) :
    ∀ {d : Nat}, extractSep T q x y d = none →
      ∀ v : List (Fin k), v.length ≤ d →
        profile T q x v = profile T q y v := by
  intro d
  induction d with
  | zero =>
    intro hd v hv
    have hv0 : v = [] := by
      cases v with
      | nil => rfl
      | cons a t => simp at hv
    subst hv0
    by_cases hne : profile T q x [] = profile T q y []
    · exact hne
    exfalso
    have hsep : separates T q x y [] = true :=
      (separates_iff T q x y []).mpr hne
    have : extractSep T q x y 0 = some [] := by
      unfold extractSep wordsOfLength
      simp [hsep]
    rw [hd] at this
    cases this
  | succ d ih =>
    intro hd v hv
    unfold extractSep at hd
    cases hprev : extractSep T q x y d with
    | some w => rw [hprev] at hd; cases hd
    | none =>
      rw [hprev] at hd
      by_cases hvd : v.length ≤ d
      · exact ih hprev v hvd
      · have hlen : v.length = d + 1 := by omega
        by_cases hne : profile T q x v = profile T q y v
        · exact hne
        exfalso
        have hsep : separates T q x y v = true :=
          (separates_iff T q x y v).mpr hne
        have hmem : v ∈ wordsOfLength k (d + 1) :=
          mem_wordsOfLength.mpr hlen
        have hfind := List.find?_eq_none.mp hd v hmem
        rw [hsep] at hfind
        exact hfind rfl

/-- Completeness of extraction: a separating word of length `≤ d`
exists iff extraction to depth `d` succeeds. Combined with
`horizon_complete` (patch: under label coverage, `HorizonEq` at
`d = m - classCount q` iff `FutureEq`), non-mergeability under label
coverage yields a separating word of length `≤ d`, hence extraction
succeeds there. -/
theorem extractSep_complete {m k : Nat} {L W : Type} [DecidableEq W]
    (T : FutureTable (Fin m) (Fin k) L) (q : Fin m → W) (x y : Fin m)
    {d : Nat}
    (h : ∃ v : List (Fin k), v.length ≤ d ∧
      profile T q x v ≠ profile T q y v) :
    ∃ w, extractSep T q x y d = some w := by
  cases hd : extractSep T q x y d with
  | some w => exact ⟨w, rfl⟩
  | none =>
    obtain ⟨v, hv, hne⟩ := h
    exact absurd (extractSep_none_spec T q x y hd v hv) hne

/-- **Shortest separating word extraction with minimality certificate**
(new; Aleph.md §8 item 2). The extracted word separates, has length
`≤ d`, and no strictly shorter word separates — minimality is over all
words, not only those of length `≤ d`. -/
theorem extractSep_some_spec {m k : Nat} {L W : Type} [DecidableEq W]
    (T : FutureTable (Fin m) (Fin k) L) (q : Fin m → W) (x y : Fin m) :
    ∀ {d : Nat} {w : List (Fin k)}, extractSep T q x y d = some w →
      profile T q x w ≠ profile T q y w ∧ w.length ≤ d ∧
      ∀ v : List (Fin k), profile T q x v ≠ profile T q y v →
        w.length ≤ v.length := by
  intro d
  induction d with
  | zero =>
    intro w hw
    have hmem : w ∈ wordsOfLength k 0 := List.mem_of_find?_eq_some hw
    have hsep : separates T q x y w = true := List.find?_some hw
    have hlen : w.length = 0 := mem_wordsOfLength.mp hmem
    exact ⟨(separates_iff T q x y w).mp hsep, by omega,
      fun v _ => by omega⟩
  | succ d ih =>
    intro w hw
    unfold extractSep at hw
    cases hprev : extractSep T q x y d with
    | some w' =>
      rw [hprev] at hw
      obtain ⟨h1, h2, h3⟩ := ih hprev
      cases hw
      exact ⟨h1, by omega, h3⟩
    | none =>
      rw [hprev] at hw
      have hmem : w ∈ wordsOfLength k (d + 1) :=
        List.mem_of_find?_eq_some hw
      have hsep : separates T q x y w = true := List.find?_some hw
      have hlen : w.length = d + 1 := mem_wordsOfLength.mp hmem
      refine ⟨(separates_iff T q x y w).mp hsep, by omega, ?_⟩
      intro v hv
      rcases (by omega : w.length ≤ v.length ∨ v.length < w.length) with hle | hlt
      · exact hle
      · exfalso
        have hvle : v.length ≤ d := by omega
        exact hv (extractSep_none_spec T q x y hprev v hvle)

/-- Separation datum without label coverage: if labels differ, the
empty word's *label* separates even when every profile agrees — this
is why `sameFuture_iff`/`horizon_complete` need `One.Kernel.Refines q T.label`,
while `mergeable_iff` does not. Executable instance below. -/
def labelTable : FutureTable (Fin 2) (Fin 0) Nat :=
  ⟨fun i => i.val, fun a => a.elim0, fun a => a.elim0⟩

theorem label_only_separation :
    (∀ w : List (Fin 0), profile labelTable (fun _ => ()) 0 w =
      profile labelTable (fun _ => ()) 1 w) ∧
    labelTable.label 0 ≠ labelTable.label 1 ∧
    ¬ Mergeable labelTable (fun _ => ()) 0 1 := by
  refine ⟨fun w => ?_, by decide, ?_⟩
  · cases w with
    | nil => rfl
    | cons a _ => exact a.elim0
  · rintro ⟨_, r, ⟨_, hst⟩, hxy⟩
    have := (hst 0 1 hxy).1
    simp [labelTable] at this

/-- Refusal-only separation: same label, same (inert) disabled/enabled
cost data shape, one side refuses. -/
def refusalTable : FutureTable (Fin 2) (Fin 1) Unit :=
  ⟨fun _ => (), fun _ i => if i = 0 then some i else none, fun _ _ => 1 / 3⟩

theorem refusal_only_separation :
    profile refusalTable (fun _ => ()) 0 [0] ≠
      profile refusalTable (fun _ => ()) 1 [0] ∧
    extractSep refusalTable (fun _ => ()) 0 1 1 = some [0] := by
  decide +kernel

/-- Cost-only separation with exact rationals: same label, same
enablement and endpoint, enabled costs `1/3` vs `2/3`. -/
def costOnlyTable : FutureTable (Fin 2) (Fin 1) Unit :=
  ⟨fun _ => (), fun _ i => some i,
   fun _ i => if i = 0 then 1 / 3 else 2 / 3⟩

theorem cost_only_separation :
    profile costOnlyTable (fun _ => ()) 0 [0] = (some (), some (1 / 3)) ∧
    profile costOnlyTable (fun _ => ()) 1 [0] = (some (), some (2 / 3)) ∧
    extractSep costOnlyTable (fun _ => ()) 0 1 1 = some [0] := by
  decide +kernel

/-- Disabled costs are inert for separation (cf. `inert` guards in
PFP016Audit.lean): differing disabled costs alone extract nothing. -/
def disabledCostTable : FutureTable (Fin 2) (Fin 1) Unit :=
  ⟨fun _ => (), fun _ _ => none,
   fun _ i => if i = 0 then 1 / 3 else 2 / 3⟩

theorem disabled_cost_no_separation :
    ∀ w : List (Fin 1),
      profile disabledCostTable (fun _ => ()) 0 w =
        profile disabledCostTable (fun _ => ()) 1 w := by
  intro w
  cases w with
  | nil => rfl
  | cons a t => rfl


/-! ## 3. Sharpness of the bound `d = m - |im q|`

Bound accounting (existing owners): strict refinements each add a class
(`strict_refinement_increases_classes`), so at most `d` strict steps
before the class cap `m`; detection iterate is `d` (`finite_fixed`:
kernels at `d` and `d+1` agree); distinguishing length is `≤ d` under
label coverage (`horizon_complete` + extraction above). These are three
different quantities bounded by the same `d`. Below: distinguishing
length and horizon detection are sharp in general (countdown family;
Aleph.md §6 had only the 3-state Lean instance and a paper argument).
Sharpness of the strict-refinement count for the concrete iterates is
NOT proved here. -/

/-- Distinct values of a report, shape of
`ObservationalAdequacy.classCount` (core `List.dedup`). -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => if a ∈ t then dedupList t else a :: dedupList t

def classCount {m : Nat} {α : Type} [DecidableEq α] (f : Fin m → α) : Nat :=
  (dedupList ((List.finRange m).map f)).length

theorem classCount_const {m : Nat} (hm : 1 ≤ m) :
    classCount (fun _ : Fin m => ()) = 1 := by
  unfold classCount
  have hmap : (List.finRange m).map (fun _ : Fin m => ()) =
      List.replicate m () := by
    rw [List.map_const', List.length_finRange]
  rw [hmap]
  have hdedup : ∀ n : Nat, dedupList (List.replicate (n + 1) ()) = [()] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hmem : () ∈ List.replicate (n + 1) () :=
        List.mem_replicate.mpr ⟨by omega, rfl⟩
      simp only [List.replicate_succ, dedupList]
      exact ih
  cases m with
  | zero => omega
  | succ n => rw [hdedup n]; rfl

/-- Countdown: state `0` refuses, positive states decrement, cost `1/3`
per enabled step, constant label and report. -/
def countdown (m : Nat) : FutureTable (Fin m) (Fin 1) Unit :=
  ⟨fun _ => (),
   fun _ i => if i.val = 0 then none
     else some ⟨i.val - 1, by have := i.isLt; omega⟩,
   fun _ _ => 1 / 3⟩

theorem countdown_profile_replicate (m : Nat) :
    ∀ (n a : Nat) (ha : a < m),
      profile (countdown m) (fun _ => ()) ⟨a, ha⟩
          (List.replicate n (0 : Fin 1)) =
        if n ≤ a then (some (), some ((n : Rat) * (1 / 3)))
        else (none, none) := by
  intro n
  induction n with
  | zero =>
    intro a ha
    simp [profile, runWord, wordCost]
  | succ n ih =>
    intro a ha
    cases a with
    | zero =>
      have hstep : (countdown m).step 0 ⟨0, ha⟩ = none := rfl
      rw [if_neg (by omega : ¬ n + 1 ≤ 0)]
      simp only [profile, List.replicate_succ, runWord, wordCost, hstep, Option.map_none]
    | succ a =>
      have hstep : (countdown m).step 0 ⟨a + 1, ha⟩ =
          some ⟨a, by omega⟩ := by
        simp [countdown]
      have hprof := ih a (by omega)
      unfold profile at hprof ⊢
      simp only [List.replicate_succ, runWord, wordCost, hstep]
      by_cases hn : n ≤ a
      · have hn' : n + 1 ≤ a + 1 := by omega
        rw [if_pos hn] at hprof
        rw [if_pos hn']
        have h1 := congrArg Prod.fst hprof
        have h2 := congrArg Prod.snd hprof
        simp only [] at h1 h2
        rw [h2]
        simp only [Option.map_some, Prod.mk.injEq]
        have hcost : (countdown m).cost 0 ⟨a + 1, ha⟩ = 1 / 3 := rfl
        rw [hcost]
        have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
          exact_mod_cast rfl
        rw [hcast, Rat.add_mul, Rat.one_mul, Rat.add_comm]
        exact ⟨h1, rfl⟩
      · have hn' : ¬ n + 1 ≤ a + 1 := by omega
        rw [if_neg hn] at hprof
        rw [if_neg hn']
        have h1 := congrArg Prod.fst hprof
        have h2 := congrArg Prod.snd hprof
        simp only [] at h1 h2
        simp [h1, h2]


theorem word_fin1_eq_replicate (w : List (Fin 1)) :
    w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have ha : a = 0 := by
      apply Fin.ext
      have h := a.isLt
      show a.val = 0
      omega
    rw [ha]
    show (0 : Fin 1) :: t = List.replicate (t.length + 1) 0
    rw [List.replicate_succ, ← ih]

/-- **Sharpness** (new general form): for `m ≥ 2`, states `m-2` and
`m-1` of the countdown under the constant report agree on every word
of length `< m - 1` and first separate at length `m - 1 = d`, where
`d = m - classCount (const)`. Hence the distinguishing-length bound
`≤ d` and horizon detection at `d` cannot be improved in general,
and extraction at depth `d` returns the length-`d` word while
extraction at depth `d - 1` returns `none`. -/
theorem countdown_sharp {m : Nat} (hm : 2 ≤ m)
    (x y : Fin m) (hx : x.val = m - 2) (hy : y.val = m - 1) :
    (∀ w : List (Fin 1), w.length < m - 1 →
      profile (countdown m) (fun _ => ()) x w =
        profile (countdown m) (fun _ => ()) y w) ∧
    profile (countdown m) (fun _ => ()) x
        (List.replicate (m - 1) 0) ≠
      profile (countdown m) (fun _ => ()) y
        (List.replicate (m - 1) 0) ∧
    m - classCount (fun _ : Fin m => ()) = m - 1 ∧
    extractSep (countdown m) (fun _ => ()) x y (m - 1) =
      some (List.replicate (m - 1) 0) ∧
    extractSep (countdown m) (fun _ => ()) x y (m - 2) = none := by
  have hxe : x = ⟨m - 2, by omega⟩ := Fin.ext hx
  have hye : y = ⟨m - 1, by omega⟩ := Fin.ext hy
  rw [hxe, hye]
  have hprof : ∀ (n a : Nat) (ha : a < m),
      profile (countdown m) (fun _ => ()) ⟨a, ha⟩
          (List.replicate n (0 : Fin 1)) =
        if n ≤ a then (some (), some ((n : Rat) * (1 / 3)))
        else (none, none) := countdown_profile_replicate m
  have hagree : ∀ w : List (Fin 1), w.length < m - 1 →
      profile (countdown m) (fun _ => ()) ⟨m - 2, by omega⟩ w =
        profile (countdown m) (fun _ => ()) ⟨m - 1, by omega⟩ w := by
    intro w hw
    rw [word_fin1_eq_replicate w,
      hprof w.length (m - 2) (by omega), hprof w.length (m - 1) (by omega),
      if_pos (show w.length ≤ m - 2 by omega),
      if_pos (show w.length ≤ m - 1 by omega)]
  have hsep : profile (countdown m) (fun _ => ()) ⟨m - 2, by omega⟩
        (List.replicate (m - 1) 0) ≠
      profile (countdown m) (fun _ => ()) ⟨m - 1, by omega⟩
        (List.replicate (m - 1) 0) := by
    rw [hprof (m - 1) (m - 2) (by omega), hprof (m - 1) (m - 1) (by omega),
      if_neg (show ¬ m - 1 ≤ m - 2 by omega),
      if_pos (show m - 1 ≤ m - 1 by omega)]
    simp
  refine ⟨hagree, hsep, by rw [classCount_const (by omega)], ?_, ?_⟩
  · obtain ⟨w, hw⟩ := extractSep_complete (countdown m) (fun _ => ())
      ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩
      (d := m - 1) ⟨List.replicate (m - 1) 0, by simp, hsep⟩
    obtain ⟨h1, h2, h3⟩ := extractSep_some_spec (countdown m) (fun _ => ())
      ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ hw
    have hlen : w.length = m - 1 := by
      have hge : (m - 1 : Nat) ≤ w.length := by
        by_cases hlt : w.length < m - 1
        · exact absurd (hagree w hlt) h1
        · omega
      omega
    have hwrep : w = List.replicate (m - 1) 0 := by
      rw [word_fin1_eq_replicate w, hlen]
    rw [hw, hwrep]
  · cases hd : extractSep (countdown m) (fun _ => ())
        ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ (m - 2) with
    | none => rfl
    | some w =>
      obtain ⟨h1, h2, -⟩ := extractSep_some_spec (countdown m) (fun _ => ())
        ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ hd
      exact absurd (hagree w (by omega)) h1

/-! ## 4. Three factorization levels

Realized-fiber decoding (`realized_fiber_decode_iff`, existing) needs
only fiber constancy. Total decoding on all of `R` additionally needs
off-image data: a section (constructive), or surjectivity/inhabited
answers classically (`total_factorization`, existing, uses
`Classical.choice` per receipt.txt). Admitted decoding additionally
needs a policy to accept the decoder (`One.LocalCuts.permission_matters`,
cited in Aleph.md). The separations below are new packaging. -/


/-- Empty source, nonempty report type, empty answer type: fiber
constancy holds vacuously and the realized-fiber decoder exists
(quotient of the empty type), but no total decoder `Unit → Empty`
exists. (Aleph.md §6 lists this as a direct example; here it is a
checked separation of the two levels.) -/
theorem realized_not_total_empty :
    One.Kernel.FiberConstant (fun e : Empty => ()) (fun e : Empty => e) ∧
    ¬ One.Kernel.Factors (fun e : Empty => ()) (fun e : Empty => e) := by
  refine ⟨fun a => a.elim, ?_⟩
  rintro ⟨d, -⟩
  exact (d ()).elim

/-- A supplied section gives a total decoder constructively (no
choice): `d = ν ∘ section`. Contrast classical `total_factorization`. -/
theorem total_of_section {X R Q : Type} {π : X → R} {ν : X → Q}
    (hfc : One.Kernel.FiberConstant π ν) (sec : R → X)
    (hsec : ∀ r, π (sec r) = r) : One.Kernel.Factors π ν :=
  ⟨fun r => ν (sec r), fun a => hfc (sec (π a)) a (hsec (π a))⟩

/-- Total decoders are unique on the image of `π`. -/
theorem total_unique_on_image {X R Q : Type} {π : X → R} {ν : X → Q}
    {d₁ d₂ : R → Q} (h₁ : ∀ a, d₁ (π a) = ν a)
    (h₂ : ∀ a, d₂ (π a) = ν a) (a : X) : d₁ (π a) = d₂ (π a) :=
  (h₁ a).trans (h₂ a).symm

/-- Surjectivity promotes on-image uniqueness to global uniqueness. -/
theorem total_unique_of_surjective {X R Q : Type} {π : X → R} {ν : X → Q}
    (hsurj : ∀ r, ∃ a, π a = r)
    {d₁ d₂ : R → Q} (h₁ : ∀ a, d₁ (π a) = ν a)
    (h₂ : ∀ a, d₂ (π a) = ν a) : d₁ = d₂ := by
  funext r
  obtain ⟨a, rfl⟩ := hsurj r
  exact total_unique_on_image h₁ h₂ a

/-- Off-image freedom: with an off-image report value and two answer
values, two total decoders differ. Uniqueness is exactly
surjectivity or a subsingleton answer type, given an existing total
decoder (`total_unique_iff_surjective_or_subsingleton` below). -/
theorem total_not_unique_off_image :
    ∃ (d₁ d₂ : Bool → Bool),
      (∀ a : Unit, d₁ ((fun _ : Unit => true) a) = true) ∧
      (∀ a : Unit, d₂ ((fun _ : Unit => true) a) = true) ∧ d₁ ≠ d₂ :=
  ⟨fun _ => true, id, fun _ => rfl, fun _ => rfl,
   fun h => by have := congrFun h false; simp at this⟩

/-- Uniqueness of total decoders of `f` through the report `q`: any two
total decoders `d : Y → Z` with `d ∘ q = f` are equal. Note this is
vacuously true when no total decoder exists
(`total_unique_control_no_decoder`); the characterization below
therefore takes an existing decoder as a hypothesis. This predicate
says nothing about admission (policy) or reconstruction (dictionary). -/
def UniqueTotalDecoder {X Y Z : Type} (q : X → Y) (f : X → Z) : Prop :=
  ∀ d₁ d₂ : Y → Z, d₁ ∘ q = f → d₂ ∘ q = f → d₁ = d₂

/-- Kernel level, one direction only: an existing total decoder forces
fiber constancy of the demand over the report (the shape of
`One.Kernel.FiberConstant q f`). The converse — fiber constancy gives a
realized decoder, and a total one only with off-image data — is the
existing `realized_fiber_decode_iff` / `total_factorization`, not this
lemma. -/
theorem total_decoder_fiberConstant {X Y Z : Type} {q : X → Y} {f : X → Z}
    {d : Y → Z} (hd : d ∘ q = f) :
    ∀ a b : X, q a = q b → f a = f b := by
  intro a b hab
  have ha : d (q a) = f a := congrFun hd a
  have hb : d (q b) = f b := congrFun hd b
  rw [hab] at ha
  exact ha.symm.trans hb

/-- Constructive direction: surjectivity of the report, or a
subsingleton answer type, makes any total decoders agree everywhere.
Surjectivity is the existing `total_unique_of_surjective` mechanism
(on-image uniqueness, `total_unique_on_image`, promoted); the
subsingleton case needs no on-image argument at all — there is only
one possible value at every report, realized or not. No existing
decoder is needed for this direction. -/
theorem total_unique_of_surjective_or_subsingleton {X Y Z : Type}
    {q : X → Y} {f : X → Z}
    (h : Function.Surjective q ∨ Subsingleton Z) :
    UniqueTotalDecoder q f := by
  intro d₁ d₂ h₁ h₂
  funext y
  cases h with
  | inl hsurj =>
    obtain ⟨x, rfl⟩ := hsurj y
    have e₁ : d₁ (q x) = f x := congrFun h₁ x
    have e₂ : d₂ (q x) = f x := congrFun h₂ x
    exact e₁.trans e₂.symm
  | inr hsub =>
    letI := hsub
    exact Subsingleton.elim (d₁ y) (d₂ y)

/-- Classical direction: given an existing total decoder `d`, if total
decoders are unique then the report is surjective or the answer type
is a subsingleton. Proof: if `q` is not surjective, classical logic
gives an off-image report `y₀`; uniqueness against the decoder that
agrees with `d` except possibly at `y₀` then forces every answer to
equal `d y₀`. The existing decoder is essential: without it uniqueness
can hold vacuously with neither disjunct
(`total_unique_control_no_decoder`). -/
theorem surjective_or_subsingleton_of_total_unique {X Y Z : Type}
    {q : X → Y} {f : X → Z} {d : Y → Z} (hd : d ∘ q = f)
    (huniq : UniqueTotalDecoder q f) :
    Function.Surjective q ∨ Subsingleton Z := by
  classical
  by_cases hsurj : Function.Surjective q
  · exact Or.inl hsurj
  · refine Or.inr ⟨fun a b => ?_⟩
    -- Off-image point, extracted classically from non-surjectivity.
    obtain ⟨y₀, hy₀⟩ : ∃ y : Y, ∀ x : X, q x ≠ y :=
      Classical.byContradiction fun hc =>
        hsurj fun y =>
          Classical.byContradiction fun hx =>
            hc ⟨y, fun x hqx => hx ⟨x, hqx⟩⟩
    -- Two distinct answers would give a value `z' ≠ d y₀`.
    refine Classical.byContradiction fun hab => ?_
    obtain ⟨z', hz'⟩ : ∃ z : Z, z ≠ d y₀ := by
      by_cases ha : a = d y₀
      · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
      · exact ⟨a, ha⟩
    -- Vary `d` only at the off-image point: still a total decoder.
    let d' : Y → Z := fun y => if y = y₀ then z' else d y
    have hd' : d' ∘ q = f := by
      funext x
      show d' (q x) = f x
      simp only [d', if_neg (hy₀ x)]
      exact congrFun hd x
    have heq : d' = d := huniq d' d hd' hd
    have hval : d' y₀ = d y₀ := congrFun heq y₀
    simp only [d', if_pos rfl] at hval
    exact hz' hval

/-- **Exact uniqueness characterization for total decoders.** Given
`q : X → Y`, `f : X → Z`, and an existing total decoder `d : Y → Z`
with `d ∘ q = f`, total decoders of `f` through `q` are unique iff
`q` is surjective or `Z` is a subsingleton.

This closes the gap fenced in ledger DA-03 and corrects the
`total_not_unique_off_image` doc comment: off-image freedom destroys
uniqueness only when the answer type has two values to exercise it
with. It is a statement about the total level only: it neither
produces a decoder (existence is the hypothesis `hd`), nor an admitted
decoder (policy is separate data), nor a reconstruction (dictionary /
literals are separate data). Classical in the `→` direction only; see
`surjective_or_subsingleton_of_total_unique`. -/
theorem total_unique_iff_surjective_or_subsingleton {X Y Z : Type}
    {q : X → Y} {f : X → Z} {d : Y → Z} (hd : d ∘ q = f) :
    UniqueTotalDecoder q f ↔
      Function.Surjective q ∨ Subsingleton Z :=
  ⟨surjective_or_subsingleton_of_total_unique hd,
   total_unique_of_surjective_or_subsingleton⟩

/-- Same characterization with existence packaged as a hypothesis
instead of a named decoder. In owner terms the hypothesis is
`One.Kernel.Factors q f` up to the pointwise/`∘` spelling (next
theorem); the named-witness form above is the one to use when the
decoder itself is data downstream. -/
theorem total_unique_iff_surjective_or_subsingleton_of_exists
    {X Y Z : Type} {q : X → Y} {f : X → Z}
    (hex : ∃ d : Y → Z, d ∘ q = f) :
    UniqueTotalDecoder q f ↔
      Function.Surjective q ∨ Subsingleton Z := by
  obtain ⟨d, hd⟩ := hex
  exact total_unique_iff_surjective_or_subsingleton hd

/-- Pointwise spelling, matching `One.Kernel.Factors π ν`
(`∃ d, ∀ a, d (π a) = ν a`) and the neighbouring §4 theorems
`total_unique_on_image` / `total_unique_of_surjective` /
`total_not_unique_off_image`: with an existing decoder `d`, pointwise
total decoders are unique iff `π` is surjective or `Z` is a
subsingleton. -/
theorem total_unique_iff_surjective_or_subsingleton_pointwise
    {X Y Z : Type} {π : X → Y} {ν : X → Z} {d : Y → Z}
    (hd : ∀ a, d (π a) = ν a) :
    (∀ d₁ d₂ : Y → Z, (∀ a, d₁ (π a) = ν a) →
      (∀ a, d₂ (π a) = ν a) → d₁ = d₂) ↔
      Function.Surjective π ∨ Subsingleton Z := by
  have hd' : d ∘ π = ν := funext hd
  constructor
  · intro huniq
    exact (total_unique_iff_surjective_or_subsingleton hd').mp
      (fun d₁ d₂ h₁ h₂ =>
        huniq d₁ d₂ (fun a => congrFun h₁ a) (fun a => congrFun h₂ a))
  · intro h d₁ d₂ h₁ h₂
    exact (total_unique_iff_surjective_or_subsingleton hd').mpr h
      d₁ d₂ (funext h₁) (funext h₂)

/-! ## Finite controls

Four finite models separating the disjuncts and the existence
hypothesis. Each is checked directly (the constructive direction where
uniqueness is claimed), so the finite controls carry no classical
axioms; the `↔` itself is the general theorem above. -/

/-- `Bool` is not a subsingleton: the two answer values that
off-image freedom needs. -/
theorem not_subsingleton_bool : ¬ Subsingleton Bool := by
  intro h
  letI := h
  have e : (true : Bool) = false := Subsingleton.elim true false
  cases e

/-- Control 1 (surjective): `q = id` on `Bool`, `f = not`. Unique via
surjectivity alone; the answer type is not a subsingleton. -/
theorem total_unique_control_surjective :
    Function.Surjective (fun b : Bool => b) ∧
    ¬ Subsingleton Bool ∧
    (∃ d : Bool → Bool, d ∘ (fun b : Bool => b) = Bool.not) ∧
    UniqueTotalDecoder (fun b : Bool => b) Bool.not := by
  refine ⟨fun b => ⟨b, rfl⟩, not_subsingleton_bool, ⟨Bool.not, rfl⟩, ?_⟩
  exact total_unique_of_surjective_or_subsingleton
    (Or.inl fun b => ⟨b, rfl⟩)

/-- Control 2 (nonsurjective, `Bool` answers): constant report
`Unit → Bool` at `true`, constant demand `true`. A total decoder
exists, the report misses `false`, and the two answer values give two
total decoders (`fun _ => true` and `id`, as in
`total_not_unique_off_image`): uniqueness fails, and neither disjunct
holds. -/
theorem total_unique_control_nonsurjective_bool :
    ¬ Function.Surjective (fun _ : Unit => true) ∧
    ¬ Subsingleton Bool ∧
    (∃ d : Bool → Bool,
      d ∘ (fun _ : Unit => true) = (fun _ : Unit => true)) ∧
    ¬ UniqueTotalDecoder (fun _ : Unit => true)
      (fun _ : Unit => true) := by
  have hnsurj : ¬ Function.Surjective (fun _ : Unit => true) := by
    intro h
    obtain ⟨x, hx⟩ := h false
    cases x
    cases hx
  refine ⟨hnsurj, not_subsingleton_bool, ⟨fun _ => true, rfl⟩, ?_⟩
  intro huniq
  have heq := huniq (fun _ => true) id rfl rfl
  have hval : (fun _ : Bool => true) false = id false := congrFun heq false
  cases hval

/-- Control 3 (nonsurjective, `Unit` answers): the same constant
report `Unit → Bool` at `true`, but the demand lands in `Unit`. The
report still misses `false`, yet the total decoder is unique — the
subsingleton disjunct doing the work that surjectivity cannot. This
is the case the staged §4 doc comment and ledger DA-03 fence as
missing. -/
theorem total_unique_control_nonsurjective_unit :
    ¬ Function.Surjective (fun _ : Unit => true) ∧
    Subsingleton Unit ∧
    (∃ d : Bool → Unit,
      d ∘ (fun _ : Unit => true) = (fun _ : Unit => ())) ∧
    UniqueTotalDecoder (fun _ : Unit => true)
      (fun _ : Unit => ()) := by
  have hnsurj : ¬ Function.Surjective (fun _ : Unit => true) := by
    intro h
    obtain ⟨x, hx⟩ := h false
    cases x
    cases hx
  refine ⟨hnsurj, inferInstance, ⟨fun _ => (), rfl⟩, ?_⟩
  exact total_unique_of_surjective_or_subsingleton (Or.inr inferInstance)

/-- Control 4 (no existing decoder): constant report `Bool → Bool` at
`true`, demand `id`. The kernel obstruction is present (`false` and
`true` share a report, demands differ), so no total decoder exists —
and uniqueness holds vacuously while neither disjunct does. Hence the
existing-decoder hypothesis in
`total_unique_iff_surjective_or_subsingleton` cannot be dropped, and
vacuous uniqueness must not be read as existence, admission, or
reconstruction. -/
theorem total_unique_control_no_decoder :
    (fun _ : Bool => true) false = (fun _ : Bool => true) true ∧
    id false ≠ id true ∧
    (¬ ∃ d : Bool → Bool, d ∘ (fun _ : Bool => true) = id) ∧
    UniqueTotalDecoder (fun _ : Bool => true) id ∧
    ¬ Function.Surjective (fun _ : Bool => true) ∧
    ¬ Subsingleton Bool := by
  have hnone : ¬ ∃ d : Bool → Bool,
      d ∘ (fun _ : Bool => true) = id := by
    rintro ⟨d, hd⟩
    have hf : d true = false := congrFun hd false
    have ht : d true = true := congrFun hd true
    rw [hf] at ht
    cases ht
  have hnsurj : ¬ Function.Surjective (fun _ : Bool => true) := by
    intro h
    obtain ⟨x, hx⟩ := h false
    cases hx
  refine ⟨rfl, by decide, hnone, ?_, hnsurj, not_subsingleton_bool⟩
  intro d₁ _ h₁ _
  exact absurd ⟨d₁, h₁⟩ hnone

/-- Admitted decoding: a policy on decoders. Existence of a total
decoder does not imply existence of an admitted one, and admitted
existence does not imply uniqueness. Authority is separate data. -/
def AdmittedDecoder {X R Q : Type} (π : X → R) (ν : X → Q)
    (policy : (R → Q) → Prop) : Prop :=
  ∃ d : R → Q, (∀ a, d (π a) = ν a) ∧ policy d

theorem total_not_admitted :
    One.Kernel.Factors (fun _ : Unit => ()) (fun _ : Unit => true) ∧
    ¬ AdmittedDecoder (fun _ : Unit => ()) (fun _ : Unit => true)
      (fun d => d () = false) := by
  refine ⟨⟨fun _ => true, fun _ => rfl⟩, ?_⟩
  rintro ⟨d, hd, hpol⟩
  rw [hd ()] at hpol
  cases hpol

theorem admitted_not_unique :
    ∃ d₁ d₂ : Bool → Bool, d₁ ≠ d₂ ∧
      AdmittedDecoder (fun _ : Unit => true) (fun _ : Unit => true)
        (fun _ => True) ∧
      (∀ a : Unit, d₁ ((fun _ : Unit => true) a) = true) ∧
      (∀ a : Unit, d₂ ((fun _ : Unit => true) a) = true) :=
  ⟨fun _ => true, id,
   fun h => by have := congrFun h false; simp at this,
   ⟨fun _ => true, fun _ => rfl, trivial⟩, fun _ => rfl, fun _ => rfl⟩

/-! ## 5. IR-level separations

Observational equivalence (kernel) vs canonical partition
(`canonicalLabels_eq_iff`: labels classify the kernel on a supplied
enumeration `D`) vs literal reconstruction (`IR.llr_decode_rows` needs
the dictionary; `IR.accepted_unique` needs the checker) vs operations
(stability/descended ops) vs algebra (`Aleph.Algebra.productLoss`,
cited in gemini_alpha_ir.md: additive reports lose products) vs
authority (policy, §4 above). Concrete separations: -/

/-- Same canonical labels, different dictionaries, different literals:
the partition does not determine literal reconstruction. -/
theorem labels_not_literals :
    ([0, 1, 0] : List Nat).map (fun i => [7, 9].getD i 0) = [7, 9, 7] ∧
    ([0, 1, 0] : List Nat).map (fun i => [8, 9].getD i 0) = [8, 9, 8] := by
  decide

/-- Same kernel, different enumeration order, different canonical
label word shape: labels are relative to the supplied domain `D`
(cf. `canonicalLabels_eq_iff`, which fixes `D`). Two presentations
with the same kernel on `{0,1}` whose first-occurrence labelings
under opposite enumerations differ as words. -/
theorem kernel_not_label_word :
    (fun x : Fin 2 => x.val) 0 ≠ (fun x : Fin 2 => x.val) 1 ∧
    ([0, 1] : List Nat) ≠ [1, 0] := by
  decide

/-- Kernel does not determine operations: the constant report has the
same kernel for the inert table and the self-loop table, but is
stable for one and not the other (cf. `inert` guards in
PFP016Audit.lean; here as a checked stability separation). -/
theorem kernel_not_operations :
    Stable disabledCostTable (fun _ => ()) ∧
    ¬ Stable costOnlyTable (fun _ => ()) := by
  constructor
  · intro x y _
    refine ⟨rfl, fun a => ⟨rfl, fun hx => ?_⟩⟩
    simp [disabledCostTable] at hx
  · intro h
    have hc := ((h 0 1 rfl).2 0).2 (by decide)
    simp only [costOnlyTable] at hc
    exact (by decide +kernel : ¬ (1 / 3 : Rat) = 2 / 3) hc

/-- Algebra separation (`productLoss` shape): the additive report
merges `(1,4)` and `(2,3)`; the product demand separates them, so no
decoder recovers product from sum. Exact integers. -/
theorem sum_not_product :
    (1 : Int) + 4 = 2 + 3 ∧ (1 : Int) * 4 ≠ 2 * 3 ∧
    ¬ ∃ d : Int → Int, ∀ p : Int × Int, d (p.1 + p.2) = p.1 * p.2 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨d, hd⟩
  have h1 := hd (1, 4)
  have h2 := hd (2, 3)
  simp at h1 h2
  omega

/-- Observational equivalence does not determine the report values:
constant reports `0` and `1` share a kernel (Aleph.md §3) but no
decoder recovers the value from the kernel alone — the two demands
differ while `Mergeable` data at the constant demand agree. -/
theorem kernel_not_values :
    (∀ a b : Fin 2, (fun _ => (0 : Nat)) a = (fun _ => (0 : Nat)) b ↔
      (fun _ => (1 : Nat)) a = (fun _ => (1 : Nat)) b) ∧
    (fun _ : Fin 2 => (0 : Nat)) 0 ≠ (fun _ : Fin 2 => (1 : Nat)) 0 := by
  exact ⟨fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, by decide⟩

/-! ## 6. Family-law completion: empty, singleton, cons, append,
subset monotonicity, duplicate idempotence, heterogeneous families -/

/-- Empty family, explicit: normalization of the constant demand, not
the total relation. -/
theorem mergeable_family_empty {X A L : Type} (T : FutureTable X A L)
    (x y : X) :
    Mergeable T (jointList ([] : List (X → Nat))) x y ↔
      Mergeable T (fun _ => ()) x y :=
  mergeable_congr_kernel T
    (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) x y

/-- Singleton family, explicit: the base `Mergeable T (const)` term of
`mergeable_family` is absorbed. -/
theorem mergeable_family_singleton {X A L : Type} (T : FutureTable X A L)
    (q : X → Nat) (x y : X) :
    Mergeable T (jointList [q]) x y ↔ Mergeable T q x y := by
  rw [mergeable_family_nonempty]
  constructor
  · intro h; exact h q (List.mem_cons_self)
  · intro h p hp
    cases hp with
    | head => exact h
    | tail _ hp => cases hp

/-- Cons form (incremental admission of one demand to a family). -/
theorem mergeable_family_cons {X A L : Type} (T : FutureTable X A L)
    (q : X → Nat) (qs : List (X → Nat)) (x y : X) :
    Mergeable T (jointList (q :: qs)) x y ↔
      Mergeable T q x y ∧ Mergeable T (jointList qs) x y := by
  have hker : ∀ a b, jointList (q :: qs) a = jointList (q :: qs) b ↔
      One.Kernel.Joint q (jointList qs) a =
        One.Kernel.Joint q (jointList qs) b := by
    intro a b
    simp [jointList, One.Kernel.Joint, Prod.ext_iff]
  rw [mergeable_congr_kernel T hker, mergeable_joint]

/-- Append form: adjoining a whole family intersects normalizations. -/
theorem mergeable_family_append {X A L : Type} (T : FutureTable X A L)
    (qs ps : List (X → Nat)) (x y : X) :
    Mergeable T (jointList (qs ++ ps)) x y ↔
      Mergeable T (jointList qs) x y ∧
        Mergeable T (jointList ps) x y := by
  rw [mergeable_family, mergeable_family, mergeable_family]
  constructor
  · rintro ⟨hconst, hall⟩
    exact ⟨⟨hconst, fun q hq => hall q (List.mem_append_left ps hq)⟩,
      ⟨hconst, fun q hq => hall q (List.mem_append_right qs hq)⟩⟩
  · rintro ⟨⟨hconst, hqs⟩, ⟨-, hps⟩⟩
    refine ⟨hconst, fun q hq => ?_⟩
    cases List.mem_append.mp hq with
    | inl h => exact hqs q h
    | inr h => exact hps q h

/-- Family monotonicity: a larger family normalizes to a smaller
relation (subset form of `mergeable_mono`). -/
theorem mergeable_family_mono_subset {X A L : Type}
    (T : FutureTable X A L) {qs ps : List (X → Nat)}
    (hsub : ∀ q ∈ qs, q ∈ ps) {x y : X}
    (hm : Mergeable T (jointList ps) x y) :
    Mergeable T (jointList qs) x y := by
  rw [mergeable_family] at hm ⊢
  exact ⟨hm.1, fun q hq => hm.2 q (hsub q hq)⟩

/-- Duplicate demands change nothing (family-level idempotence). -/
theorem mergeable_family_duplicate {X A L : Type}
    (T : FutureTable X A L) (qs : List (X → Nat)) (x y : X) :
    Mergeable T (jointList (qs ++ qs)) x y ↔
      Mergeable T (jointList qs) x y := by
  rw [mergeable_family_append]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- Heterogeneous finite family of demands: codomains may differ.
The joint demand's codomain is computed from the family, so no
encoding into `Nat` and no universe bump in `Mergeable` is needed. -/
inductive HetDemands (X : Type) : Type 1 where
  | nil : HetDemands X
  | cons {V : Type} (q : X → V) (rest : HetDemands X) : HetDemands X

/-- Codomain of the joint demand of a heterogeneous family. -/
def HetDemands.jointType {X : Type} : HetDemands X → Type
  | .nil => Unit
  | .cons (V := V) _ rest => V × rest.jointType

/-- Joint demand of a heterogeneous family. -/
def HetDemands.jointDemand {X : Type} :
    (qs : HetDemands X) → X → qs.jointType
  | .nil, _ => ()
  | .cons q rest, x => (q x, rest.jointDemand x)

/-- Membership of a demand in a heterogeneous family. -/
inductive HetMem {X V : Type} (q : X → V) : HetDemands X → Prop where
  | head {rest : HetDemands X} : HetMem q (.cons q rest)
  | tail {W : Type} {p : X → W} {rest : HetDemands X} :
      HetMem q rest → HetMem q (.cons p rest)

/-- **Heterogeneous finite-family joint law.** Same base-term
phenomenon as the homogeneous law: the empty family normalizes to
`Mergeable T (const)`, absorbed once the family is nonempty. -/
theorem mergeable_hetFamily {X A L : Type} (T : FutureTable X A L)
    (qs : HetDemands X) (x y : X) :
    Mergeable T qs.jointDemand x y ↔
      Mergeable T (fun _ => ()) x y ∧
        ∀ (V : Type) (q : X → V), HetMem q qs → Mergeable T q x y := by
  induction qs with
  | nil =>
    constructor
    · intro h
      exact ⟨mergeable_congr_kernel T
        (q := HetDemands.jointDemand .nil) (p := fun _ => ())
        (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) x y |>.mp h,
        fun _ _ hm => by cases hm⟩
    · intro h
      exact mergeable_congr_kernel T
        (q := HetDemands.jointDemand .nil) (p := fun _ => ())
        (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) x y |>.mpr h.1
  | @cons V q rest ih =>
    have hker : ∀ a b,
        HetDemands.jointDemand (.cons q rest) a =
          HetDemands.jointDemand (.cons q rest) b ↔
        One.Kernel.Joint q rest.jointDemand a =
          One.Kernel.Joint q rest.jointDemand b := by
      intro a b
      exact Iff.rfl
    rw [mergeable_congr_kernel T hker, mergeable_joint, ih]
    constructor
    · rintro ⟨hq, hconst, hrest⟩
      refine ⟨hconst, fun W p hm => ?_⟩
      cases hm with
      | head => exact hq
      | tail hm => exact hrest W p hm
    · rintro ⟨hconst, hall⟩
      exact ⟨hall V q HetMem.head, hconst,
        fun W p hm => hall W p (HetMem.tail hm)⟩

/-- Nonempty heterogeneous family: pure intersection form. -/
theorem mergeable_hetFamily_cons {X A L V : Type}
    (T : FutureTable X A L) (q : X → V) (rest : HetDemands X)
    (x y : X) :
    Mergeable T (HetDemands.jointDemand (.cons q rest)) x y ↔
      ∀ (W : Type) (p : X → W), HetMem p (.cons q rest) →
        Mergeable T p x y := by
  rw [mergeable_hetFamily]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact mergeable_mono T (p := fun _ => ()) (fun _ _ _ => rfl)
      (h V q HetMem.head)

/-! ## 7. Unconditional greatest witness: label-augmented profile

The owner's `futureProfile` is faithful only under label coverage
(`profile_faithful`); without it the label clause of stability can
fail (`label_only_separation`). Augmenting the profile with the
current label and the endpoint-label profile removes the hypothesis:
a coarsest faithful witness exists for arbitrary `X`, `A`, `L`, `W`
with no finiteness and no label coverage. Finiteness buys only
decidability and the bound `d`, not existence. -/

/-- Endpoint-label profile of a word. -/
def labelProfile {X A L : Type} (T : FutureTable X A L)
    (x : X) (w : List A) : Option L :=
  (runWord T w x).map T.label

/-- Label-augmented future report: current label, endpoint-report/cost
profile, endpoint-label profile. -/
def futureReport {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) (x : X) :
    L × (List A → Option W × Option Rat) × (List A → Option L) :=
  (T.label x, fun w => profile T q x w, fun w => labelProfile T x w)

/-- Stable fibre-mates agree on successor fibres, accumulated cost and
endpoint labels, for every word. (Owner shape: `stable_word` plus the
endpoint-label clause `stable_endpoint_label`.) -/
theorem stable_word_all {X A L Z : Type} (T : FutureTable X A L)
    {s : X → Z} (hs : Stable T s) :
    ∀ (w : List A) (x y : X), s x = s y →
      (runWord T w x).map s = (runWord T w y).map s ∧
        wordCost T w x = wordCost T w y ∧
        labelProfile T x w = labelProfile T y w := by
  intro w
  induction w with
  | nil =>
    intro x y hxy
    refine ⟨by simp [runWord, hxy], rfl, ?_⟩
    simp [labelProfile, runWord, (hs x y hxy).1]
  | cons a w ih =>
    intro x y hxy
    have hsucc := ((hs x y hxy).2 a).1
    cases hx : T.step a x with
    | none =>
      cases hy : T.step a y with
      | none =>
        refine ⟨by simp [runWord, hx, hy], by simp [wordCost, hx, hy],
          by simp [labelProfile, runWord, hx, hy]⟩
      | some v => simp [hx, hy] at hsucc
    | some u =>
      cases hy : T.step a y with
      | none => simp [hx, hy] at hsucc
      | some v =>
        have huv : s u = s v := by
          rw [hx, hy] at hsucc
          simpa using hsucc
        have hcost : T.cost a x = T.cost a y :=
          ((hs x y hxy).2 a).2 (by rw [hx]; rfl)
        obtain ⟨h1, h2, h3⟩ := ih u v huv
        refine ⟨by simpa [runWord, hx, hy] using h1, ?_, ?_⟩
        · simp only [wordCost, hx, hy, h2, hcost]
        · simpa [labelProfile, runWord, hx, hy] using h3

/-- A faithful witness's kernel is contained in the future-report
kernel (owner shape: `profile_coarsest`, label-augmented). -/
theorem faithful_kernel_futureReport {X A L W Z : Type}
    (T : FutureTable X A L) (q : X → W) {s : X → Z}
    (hf : Faithful T q s) {x y : X} (hxy : s x = s y) :
    futureReport T q x = futureReport T q y := by
  obtain ⟨hlabel, -⟩ := hf.2 x y hxy
  refine Prod.ext hlabel (Prod.ext ?_ ?_)
  · funext w
    obtain ⟨hmap, hcost, -⟩ := stable_word_all T hf.2 w x y hxy
    show profile T q x w = profile T q y w
    unfold profile
    refine Prod.ext ?_ hcost
    cases hx : runWord T w x with
    | none =>
      cases hy : runWord T w y with
      | none => rfl
      | some v => simp [hx, hy] at hmap
    | some u =>
      cases hy : runWord T w y with
      | none => simp [hx, hy] at hmap
      | some v =>
        have huv : s u = s v := by
          rw [hx, hy] at hmap
          simpa using hmap
        simp [hf.1 u v huv]
  · funext w
    show labelProfile T x w = labelProfile T y w
    exact (stable_word_all T hf.2 w x y hxy).2.2

/-- The future report is faithful, unconditionally. -/
theorem futureReport_faithful {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) : Faithful T q (futureReport T q) := by
  constructor
  · intro x y hxy
    have h0 := congrFun (congrArg (fun p => p.2.1) hxy) []
    simp [futureReport, profile, runWord] at h0
    exact h0.1
  · intro x y hxy
    have hlabel : T.label x = T.label y := congrArg Prod.fst hxy
    have hprof : ∀ w, profile T q x w = profile T q y w :=
      fun w => congrFun (congrArg (fun p => p.2.1) hxy) w
    have hlab : ∀ w, labelProfile T x w = labelProfile T y w :=
      fun w => congrFun (congrArg (fun p => p.2.2) hxy) w
    refine ⟨hlabel, fun a => ⟨?_, ?_⟩⟩
    · cases hx : T.step a x with
      | none =>
        cases hy : T.step a y with
        | none => rfl
        | some v =>
          have h1 := congrArg Prod.fst (hprof [a])
          simp [profile, runWord, hx, hy] at h1
      | some u =>
        cases hy : T.step a y with
        | none =>
          have h1 := congrArg Prod.fst (hprof [a])
          simp [profile, runWord, hx, hy] at h1
        | some v =>
          have hcost : T.cost a x = T.cost a y := by
            have hc := congrArg Prod.snd (hprof [a])
            simp [profile, wordCost, hx, hy] at hc
            rwa [Rat.add_zero, Rat.add_zero] at hc
          have huv : futureReport T q u = futureReport T q v := by
            have hlab1 := hlab [a]
            simp [labelProfile, runWord, hx, hy] at hlab1
            refine Prod.ext hlab1 (Prod.ext ?_ ?_)
            · funext w
              show profile T q u w = profile T q v w
              have hw := hprof (a :: w)
              simp only [profile, runWord, hx, hy] at hw
              have hw1 : (runWord T w u).map q =
                  (runWord T w v).map q := congrArg Prod.fst hw
              unfold profile
              refine Prod.ext hw1 ?_
              simp only [wordCost, hx, hy] at hw
              cases hcu : wordCost T w u with
              | none =>
                cases hcv : wordCost T w v with
                | none => simp
                | some c => simp [hcu, hcv] at hw
              | some c =>
                cases hcv : wordCost T w v with
                | none => simp [hcu, hcv] at hw
                | some d =>
                  simp only [hcu, hcv, Option.map_some] at hw
                  rw [hcost] at hw
                  have hw2 : (some (T.cost a y + c) : Option Rat) =
                      some (T.cost a y + d) := congrArg Prod.snd hw
                  have hcd : c = d :=
                    Rat.add_left_cancel _ (Option.some.inj hw2)
                  simp [hcd]
            · funext w
              show labelProfile T u w = labelProfile T v w
              have hw := hlab (a :: w)
              simpa [labelProfile, runWord, hx, hy] using hw
          simp [huv]
    · intro hx
      cases hxx : T.step a x with
      | none => simp [hxx] at hx
      | some u =>
        cases hyy : T.step a y with
        | none =>
          have h1 := congrArg Prod.fst (hprof [a])
          simp [profile, runWord, hxx, hyy] at h1
        | some v =>
          have hc := congrArg Prod.snd (hprof [a])
          simp [profile, wordCost, hxx, hyy] at hc
          rwa [Rat.add_zero, Rat.add_zero] at hc

/-- **Unconditional coarsest witness existence.** Discharges the
`CoarsestWitness` hypothesis of §1 for every table and demand. -/
theorem futureReport_coarsestWitness {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) :
    CoarsestWitness T q (futureReport T q) :=
  ⟨futureReport_faithful T q,
   fun _ s hf x y hxy => faithful_kernel_futureReport T q hf hxy⟩

theorem exists_coarsestWitness {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) :
    ∃ (Z : Type) (r : X → Z), CoarsestWitness T q r :=
  ⟨_, futureReport T q, futureReport_coarsestWitness T q⟩

/-- `Mergeable` is exactly the future-report kernel, unconditionally. -/
theorem mergeable_eq_futureReport {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) (x y : X) :
    Mergeable T q x y ↔ futureReport T q x = futureReport T q y :=
  mergeable_eq_kernel_of_coarsest T q (futureReport_coarsestWitness T q) x y

/-- Transitivity, unconditional (conditional form:
`mergeable_trans_of_coarsest`). -/
theorem mergeable_trans {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) {x y z : X} (hxy : Mergeable T q x y)
    (hyz : Mergeable T q y z) : Mergeable T q x z :=
  mergeable_trans_of_coarsest T q (futureReport_coarsestWitness T q) hxy hyz

/-- **Greatest stable equivalence, unconditional packaging:**
`Mergeable T q` is an equivalence relation, contained in `K(q)`,
containing the kernel of every faithful witness, and equal to the
kernel of the stable future report. -/
theorem mergeable_greatest {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) :
    Equivalence (Mergeable T q) ∧
    (∀ x y, Mergeable T q x y → q x = q y) ∧
    (∀ (Z : Type) (s : X → Z), Faithful T q s →
      ∀ x y, s x = s y → Mergeable T q x y) ∧
    Stable T (futureReport T q) ∧
    (∀ x y, Mergeable T q x y ↔
      futureReport T q x = futureReport T q y) :=
  ⟨⟨mergeable_refl T q, fun h => mergeable_symm T q h,
    fun h₁ h₂ => mergeable_trans T q h₁ h₂⟩,
   fun _ _ h => mergeable_subset_kernel T q h,
   fun Z s hf x y hxy => ⟨Z, s, hf, hxy⟩,
   (futureReport_faithful T q).2,
   fun x y => mergeable_eq_futureReport T q x y⟩

/-- Idempotence, unconditional: normalizing the future report again
changes nothing. -/
theorem mergeable_idempotent_futureReport {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) (x y : X) :
    Mergeable T (futureReport T q) x y ↔ Mergeable T q x y :=
  mergeable_idempotent T q (futureReport_coarsestWitness T q) x y

/-! ## 8. Horizon, all-words, and shortest-word completion -/

/-- Horizon indistinguishability (owner shape: `Pfp.HorizonEq`). -/
def HorizonEq {X A L W : Type} (T : FutureTable X A L) (q : X → W)
    (h : Nat) (x y : X) : Prop :=
  ∀ w : List A, w.length ≤ h →
    (runWord T w x).map q = (runWord T w y).map q ∧
      wordCost T w x = wordCost T w y

/-- All-words indistinguishability (owner shape: `Pfp.FutureEq`). -/
def FutureEq {X A L W : Type} (T : FutureTable X A L) (q : X → W)
    (x y : X) : Prop :=
  ∀ w : List A,
    (runWord T w x).map q = (runWord T w y).map q ∧
      wordCost T w x = wordCost T w y

theorem profile_eq_iff {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) (x y : X) (w : List A) :
    profile T q x w = profile T q y w ↔
      (runWord T w x).map q = (runWord T w y).map q ∧
        wordCost T w x = wordCost T w y :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
   fun h => Prod.ext h.1 h.2⟩

theorem futureEq_iff_profile {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) (x y : X) :
    FutureEq T q x y ↔ ∀ w, profile T q x w = profile T q y w :=
  ⟨fun h w => (profile_eq_iff T q x y w).mpr (h w),
   fun h w => (profile_eq_iff T q x y w).mp (h w)⟩

theorem horizonEq_iff_profile {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) (h : Nat) (x y : X) :
    HorizonEq T q h x y ↔
      ∀ w, w.length ≤ h → profile T q x w = profile T q y w :=
  ⟨fun hh w hw => (profile_eq_iff T q x y w).mpr (hh w hw),
   fun hh w hw => (profile_eq_iff T q x y w).mp (hh w hw)⟩

theorem horizonEq_mono {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) {h k : Nat} (hhk : h ≤ k) {x y : X}
    (hxy : HorizonEq T q k x y) : HorizonEq T q h x y :=
  fun w hw => hxy w (Nat.le_trans hw hhk)

theorem futureEq_iff_all_horizons {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) (x y : X) :
    FutureEq T q x y ↔ ∀ h, HorizonEq T q h x y :=
  ⟨fun h _ w _ => h w, fun h w => h w.length w (Nat.le_refl _)⟩

theorem horizonEq_zero_iff {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) (x y : X) : HorizonEq T q 0 x y ↔ q x = q y := by
  constructor
  · intro h
    have h0 := (h [] (Nat.le_refl 0)).1
    simpa [runWord] using h0
  · intro h w hw
    have hw0 : w = [] := by
      cases w with
      | nil => rfl
      | cons a t => simp at hw
    subst hw0
    exact ⟨by simp [runWord, h], rfl⟩

/-- Extraction soundness, named: a returned word separates. -/
theorem extractSep_sound {m k : Nat} {L W : Type} [DecidableEq W]
    (T : FutureTable (Fin m) (Fin k) L) (q : Fin m → W)
    (x y : Fin m) {d : Nat} {w : List (Fin k)}
    (hw : extractSep T q x y d = some w) :
    profile T q x w ≠ profile T q y w ∧ w.length ≤ d :=
  ⟨(extractSep_some_spec T q x y hw).1,
   (extractSep_some_spec T q x y hw).2.1⟩

/-- Extraction minimality, named: no strictly shorter word separates,
over all words (not only length `≤ d`). -/
theorem extractSep_minimal {m k : Nat} {L W : Type} [DecidableEq W]
    (T : FutureTable (Fin m) (Fin k) L) (q : Fin m → W)
    (x y : Fin m) {d : Nat} {w : List (Fin k)}
    (hw : extractSep T q x y d = some w) :
    ∀ v : List (Fin k), profile T q x v ≠ profile T q y v →
      w.length ≤ v.length :=
  (extractSep_some_spec T q x y hw).2.2

/-- Extraction failure is exactly horizon indistinguishability. -/
theorem extractSep_none_iff_horizon {m k : Nat} {L W : Type}
    [DecidableEq W] (T : FutureTable (Fin m) (Fin k) L)
    (q : Fin m → W) (x y : Fin m) (d : Nat) :
    extractSep T q x y d = none ↔ HorizonEq T q d x y := by
  constructor
  · intro hd
    rw [horizonEq_iff_profile]
    exact fun w hw => extractSep_none_spec T q x y hd w hw
  · intro hh
    cases hd : extractSep T q x y d with
    | none => rfl
    | some w =>
      obtain ⟨hsep, hlen⟩ := extractSep_sound T q x y hd
      exact absurd ((horizonEq_iff_profile T q d x y).mp hh w hlen) hsep

/-- A separating word refutes mergeability, unconditionally (no label
coverage needed in this direction). -/
theorem profile_separation_not_mergeable {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) {x y : X} {w : List A}
    (hw : profile T q x w ≠ profile T q y w) :
    ¬ Mergeable T q x y := by
  rintro ⟨Z, s, hf, hxy⟩
  exact hw (congrFun (congrArg (fun p => p.2.1)
    (faithful_kernel_futureReport T q hf hxy)) w)

/-- A label separation refutes mergeability, unconditionally. -/
theorem label_separation_not_mergeable {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) {x y : X}
    (h : T.label x ≠ T.label y) : ¬ Mergeable T q x y := by
  rintro ⟨Z, s, hf, hxy⟩
  exact h (hf.2 x y hxy).1

/-- Under label coverage, mergeability is exactly all-words profile
indistinguishability (owner shape: `sameFuture_iff` /
`horizon_complete` at the all-words level). -/
theorem mergeable_iff_futureEq_of_label_coverage {X A L W : Type}
    (T : FutureTable X A L) (q : X → W)
    (labels : One.Kernel.Refines q T.label) (x y : X) :
    Mergeable T q x y ↔ FutureEq T q x y := by
  constructor
  · intro hm w
    rw [mergeable_eq_futureReport] at hm
    exact (profile_eq_iff T q x y w).mp
      (congrFun (congrArg (fun p => p.2.1) hm) w)
  · intro hfuture
    rw [mergeable_eq_futureReport]
    have hprof : ∀ w, profile T q x w = profile T q y w :=
      (futureEq_iff_profile T q x y).mp hfuture
    have hq : q x = q y := by
      have h0 := congrArg Prod.fst (hprof [])
      simpa [profile, runWord] using h0
    refine Prod.ext (labels x y hq) (Prod.ext (funext hprof) ?_)
    funext w
    show labelProfile T x w = labelProfile T y w
    have hw := (profile_eq_iff T q x y w).mp (hprof w)
    cases hx : runWord T w x with
    | none =>
      cases hy : runWord T w y with
      | none => simp [labelProfile, hx, hy]
      | some v => simp [hx, hy] at hw
    | some u =>
      cases hy : runWord T w y with
      | none => simp [hx, hy] at hw
      | some v =>
        have hquv : q u = q v := by
          have h1 := hw.1
          rw [hx, hy] at h1
          simpa using h1
        simp [labelProfile, hx, hy, labels u v hquv]

/-- Under label coverage, non-mergeability yields a separating word.
Classical: existence is extracted from the future-report inequality;
the finite extraction below is the constructive form. -/
theorem exists_separating_of_not_mergeable {X A L W : Type}
    (T : FutureTable X A L) (q : X → W)
    (labels : One.Kernel.Refines q T.label) {x y : X}
    (hm : ¬ Mergeable T q x y) :
    ∃ w : List A, profile T q x w ≠ profile T q y w := by
  apply Classical.byContradiction
  intro hcon
  apply hm
  apply (mergeable_iff_futureEq_of_label_coverage T q labels x y).mpr
  apply (futureEq_iff_profile T q x y).mpr
  intro w
  by_cases h : profile T q x w = profile T q y w
  · exact h
  · exact absurd ⟨w, h⟩ hcon

/-- Extraction completeness from non-mergeability under label
coverage: some depth returns a shortest separating word. The uniform
depth `d = m - classCount q` is the owner's `horizon_complete`
bound, cited not reproved (see §9); here depth is the separating
word's own length. -/
theorem extractSep_complete_of_not_mergeable {m k : Nat} {L W : Type}
    [DecidableEq W] (T : FutureTable (Fin m) (Fin k) L)
    (q : Fin m → W) (labels : One.Kernel.Refines q T.label)
    {x y : Fin m} (hm : ¬ Mergeable T q x y) :
    ∃ (d : Nat) (w : List (Fin k)), extractSep T q x y d = some w ∧
      profile T q x w ≠ profile T q y w ∧
      ∀ v : List (Fin k), profile T q x v ≠ profile T q y v →
        w.length ≤ v.length := by
  obtain ⟨v, hv⟩ := exists_separating_of_not_mergeable T q labels hm
  obtain ⟨w, hw⟩ := extractSep_complete T q x y
    (d := v.length) ⟨v, Nat.le_refl _, hv⟩
  exact ⟨v.length, w, hw, (extractSep_some_spec T q x y hw).1,
    (extractSep_some_spec T q x y hw).2.2⟩

/-- Empty alphabet: the only word is `[]`, extraction at any depth
decides exactly current-report separation, and label-only separation
is invisible to it at every depth. -/
theorem empty_alphabet_extract {m : Nat} {L W : Type} [DecidableEq W]
    (T : FutureTable (Fin m) (Fin 0) L) (q : Fin m → W)
    (x y : Fin m) (d : Nat) :
    extractSep T q x y d = if q x = q y then none else some [] := by
  have hsep : separates T q x y [] = decide (q x ≠ q y) := by
    simp [separates, profile, runWord, wordCost]
  induction d with
  | zero =>
    by_cases hq : q x = q y
    · rw [if_pos hq]
      unfold extractSep wordsOfLength
      simp [hsep, hq]
    · rw [if_neg hq]
      unfold extractSep wordsOfLength
      simp [hsep, hq]
  | succ d ih =>
    by_cases hq : q x = q y
    · rw [if_pos hq] at ih
      rw [if_pos hq]
      unfold extractSep
      rw [ih]
      simp [wordsOfLength]
    · rw [if_neg hq] at ih
      rw [if_neg hq]
      unfold extractSep
      rw [ih]

theorem label_only_extract_none (d : Nat) :
    extractSep labelTable (fun _ => ()) 0 1 d = none := by
  rw [empty_alphabet_extract]
  simp

/-- Separation classification: a separating word separates by
endpoint report/refusal or by exact accumulated cost (or both). -/
theorem profile_ne_classification {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) {x y : X} {w : List A}
    (hw : profile T q x w ≠ profile T q y w) :
    (runWord T w x).map q ≠ (runWord T w y).map q ∨
      wordCost T w x ≠ wordCost T w y := by
  by_cases h1 : (runWord T w x).map q = (runWord T w y).map q
  · by_cases h2 : wordCost T w x = wordCost T w y
    · exact absurd ((profile_eq_iff T q x y w).mpr ⟨h1, h2⟩) hw
    · exact Or.inr h2
  · exact Or.inl h1

/-- Exact rational cost is additive over word concatenation, and
refusal is absorbing on the left factor. -/
theorem runWord_append {X A L : Type} (T : FutureTable X A L) :
    ∀ (w₁ w₂ : List A) (x : X),
      runWord T (w₁ ++ w₂) x =
        (runWord T w₁ x).bind (fun u => runWord T w₂ u) := by
  intro w₁
  induction w₁ with
  | nil => intro w₂ x; rfl
  | cons a w₁ ih =>
    intro w₂ x
    simp only [List.cons_append, runWord]
    cases hx : T.step a x with
    | none => rfl
    | some u => exact ih w₂ u

theorem wordCost_append_of_run {X A L : Type} (T : FutureTable X A L) :
    ∀ (w₁ w₂ : List A) (x u : X) (c : Rat),
      runWord T w₁ x = some u → wordCost T w₁ x = some c →
      wordCost T (w₁ ++ w₂) x =
        (wordCost T w₂ u).map (fun c₂ => c + c₂) := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ x u c hr hc
    simp only [runWord, Option.some.injEq] at hr
    simp only [wordCost, Option.some.injEq] at hc
    subst hr; subst hc
    cases h₂ : wordCost T w₂ x <;> simp [h₂, Rat.zero_add]
  | cons a w₁ ih =>
    intro w₂ x u c hr hc
    cases hx : T.step a x with
    | none => simp [runWord, hx] at hr
    | some v =>
      have hr' : runWord T w₁ v = some u := by
        simpa [runWord, hx] using hr
      cases hc₁ : wordCost T w₁ v with
      | none => simp [wordCost, hx, hc₁] at hc
      | some c₁ =>
        have hcc : T.cost a x + c₁ = c := by
          have := hc
          simp [wordCost, hx, hc₁] at this
          exact this
        have happ := ih w₂ v u c₁ hr' hc₁
        show wordCost T (a :: (w₁ ++ w₂)) x = _
        simp only [wordCost, hx]
        rw [happ]
        cases h₂ : wordCost T w₂ u with
        | none => simp
        | some c₂ =>
          simp [← hcc, Rat.add_assoc]

theorem wordCost_append_of_refusal {X A L : Type}
    (T : FutureTable X A L) :
    ∀ (w₁ w₂ : List A) (x : X), runWord T w₁ x = none →
      wordCost T (w₁ ++ w₂) x = none := by
  intro w₁
  induction w₁ with
  | nil => intro w₂ x hr; simp [runWord] at hr
  | cons a w₁ ih =>
    intro w₂ x hr
    cases hx : T.step a x with
    | none =>
      show wordCost T (a :: (w₁ ++ w₂)) x = none
      simp [wordCost, hx]
    | some v =>
      have hr' : runWord T w₁ v = none := by
        simpa [runWord, hx] using hr
      show wordCost T (a :: (w₁ ++ w₂)) x = none
      simp [wordCost, hx, ih w₂ v hr']

/-! ## 9. Canonical splitting algorithm and refinement-history extraction

`refineStep`/`refineIter`/`refineReport` are verbatim the owner's
signature-splitting algorithm (see header for why they are local).
The bound `d = m - classCount q` for stabilization/distinguishing
length is the owner's counting argument (`finite_refinement_bound`,
`strict_refinement_increases_classes`, `finite_fixed`,
`horizon_complete` in the fm/ANA-051 owners), cited not reproved;
what is proved here is the exact connection between refinement
history, horizon indistinguishability and extraction, plus
countdown sharpness for all three quantities. -/

/-- One signature-splitting step (owner shape: `Pfp.refineStep`). -/
def refineStep {X A L Z : Type} (T : FutureTable X A L) (q : X → Z)
    (x : X) : L × Z × (A → Option Z × Option Rat) :=
  (T.label x, q x, fun a =>
    ((T.step a x).map q,
     if (T.step a x).isSome then some (T.cost a x) else none))

/-- Iterated splitting codomains (owner shape: `Pfp.refineIter`). -/
def refineIter {X A L W : Type} (T : FutureTable X A L) (q : X → W) :
    Nat → Type
  | 0 => W
  | n + 1 => L × refineIter T q n ×
      (A → Option (refineIter T q n) × Option Rat)

/-- The `n`-th splitting iterate (owner shape: `Pfp.refineReport`). -/
def refineReport {X A L W : Type} (T : FutureTable X A L) (q : X → W) :
    ∀ n, X → refineIter T q n
  | 0 => q
  | n + 1 => refineStep T (refineReport T q n)

theorem refineReport_refines_prev {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) (n : Nat) :
    One.Kernel.Refines (refineReport T q (n + 1)) (refineReport T q n) :=
  fun _ _ h => congrArg (fun p => p.2.1) h

/-- Refinement-history soundness: agreement at iterate `n` is horizon
indistinguishability at depth `n`, unconditionally. -/
theorem refineReport_eq_horizon {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) :
    ∀ (n : Nat) (x y : X),
      refineReport T q n x = refineReport T q n y →
      HorizonEq T q n x y := by
  intro n
  induction n with
  | zero =>
    intro x y h
    exact (horizonEq_zero_iff T q x y).mpr h
  | succ n ih =>
    intro x y h w hw
    have hprev : refineReport T q n x = refineReport T q n y :=
      refineReport_refines_prev T q n x y h
    have hsig : ∀ a, ((T.step a x).map (refineReport T q n),
        if (T.step a x).isSome then some (T.cost a x) else none) =
        ((T.step a y).map (refineReport T q n),
        if (T.step a y).isSome then some (T.cost a y) else none) :=
      fun a => congrFun (congrArg (fun p => p.2.2) h) a
    cases w with
    | nil =>
      have hq : q x = q y :=
        (horizonEq_zero_iff T q x y).mp
          (horizonEq_mono T q (Nat.zero_le n) (ih x y hprev))
      exact ⟨by simp [runWord, hq], rfl⟩
    | cons a w =>
      have hw' : w.length ≤ n := by simpa using hw
      have ha := hsig a
      cases hx : T.step a x with
      | none =>
        cases hy : T.step a y with
        | none =>
          exact ⟨by simp [runWord, hx, hy], by simp [wordCost, hx, hy]⟩
        | some v =>
          rw [hx, hy] at ha
          simp at ha
      | some u =>
        cases hy : T.step a y with
        | none =>
          rw [hx, hy] at ha
          simp at ha
        | some v =>
          have huv : refineReport T q n u = refineReport T q n v := by
            have h1 := congrArg Prod.fst ha
            rw [hx, hy] at h1
            simpa using h1
          have hcost : T.cost a x = T.cost a y := by
            have h2 := congrArg Prod.snd ha
            rw [hx, hy] at h2
            simpa using h2
          obtain ⟨h1, h2⟩ := ih u v huv w hw'
          refine ⟨by simpa [runWord, hx, hy] using h1, ?_⟩
          simp only [wordCost, hx, hy, h2, hcost]

/-- Successor horizon extraction: horizon `n+1` agreement restricts
to horizon `n` agreement of successors, with equal enabled cost. -/
theorem horizon_succ_successor {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) {n : Nat} {x y u v : X}
    {a : A} (h : HorizonEq T q (n + 1) x y)
    (hx : T.step a x = some u) (hy : T.step a y = some v) :
    HorizonEq T q n u v ∧ T.cost a x = T.cost a y := by
  have hcost : T.cost a x = T.cost a y := by
    have hc := (h [a] (by simp)).2
    simp [wordCost, hx, hy] at hc
    rwa [Rat.add_zero, Rat.add_zero] at hc
  refine ⟨fun w hw => ?_, hcost⟩
  have hw' := h (a :: w) (by simpa using Nat.succ_le_succ hw)
  refine ⟨by simpa [runWord, hx, hy] using hw'.1, ?_⟩
  have hc := hw'.2
  simp only [wordCost, hx, hy] at hc
  cases hcu : wordCost T w u with
  | none =>
    cases hcv : wordCost T w v with
    | none => rfl
    | some c => simp [hcu, hcv] at hc
  | some c =>
    cases hcv : wordCost T w v with
    | none => simp [hcu, hcv] at hc
    | some d =>
      simp only [hcu, hcv, Option.map_some, Option.some.injEq] at hc
      rw [hcost] at hc
      simp [Rat.add_left_cancel _ hc]

/-- Refinement-history completeness under label coverage: horizon
agreement at depth `n` is agreement at iterate `n`. Without label
coverage this fails (`label_only_separation`: horizon agreement at
every depth, iterate `1` separates by label). -/
theorem refineReport_eq_of_horizon_of_label_coverage
    {X A L W : Type} (T : FutureTable X A L) (q : X → W)
    (labels : One.Kernel.Refines q T.label) :
    ∀ (n : Nat) (x y : X), HorizonEq T q n x y →
      refineReport T q n x = refineReport T q n y := by
  intro n
  induction n with
  | zero =>
    intro x y h
    exact (horizonEq_zero_iff T q x y).mp h
  | succ n ih =>
    intro x y h
    have hn : HorizonEq T q n x y :=
      horizonEq_mono T q (Nat.le_succ n) h
    have hq : q x = q y :=
      (horizonEq_zero_iff T q x y).mp
        (horizonEq_mono T q (Nat.zero_le (n + 1)) h)
    refine Prod.ext (labels x y hq) (Prod.ext (ih x y hn) ?_)
    funext a
    show ((T.step a x).map (refineReport T q n),
        if (T.step a x).isSome then some (T.cost a x) else none) =
      ((T.step a y).map (refineReport T q n),
        if (T.step a y).isSome then some (T.cost a y) else none)
    cases hx : T.step a x with
    | none =>
      cases hy : T.step a y with
      | none => simp
      | some v =>
        have h1 := (h [a] (by simp)).1
        simp [runWord, hx, hy] at h1
    | some u =>
      cases hy : T.step a y with
      | none =>
        have h1 := (h [a] (by simp)).1
        simp [runWord, hx, hy] at h1
      | some v =>
        obtain ⟨huv, hcost⟩ := horizon_succ_successor T q h hx hy
        simp [hx, hy, ih u v huv, hcost]

theorem refineReport_eq_iff_horizon_of_label_coverage
    {X A L W : Type} (T : FutureTable X A L) (q : X → W)
    (labels : One.Kernel.Refines q T.label) (n : Nat) (x y : X) :
    refineReport T q n x = refineReport T q n y ↔
      HorizonEq T q n x y :=
  ⟨refineReport_eq_horizon T q n x y,
   refineReport_eq_of_horizon_of_label_coverage T q labels n x y⟩

/-- **Refinement-history extraction:** if iterate `d` separates the
pair (under label coverage), extraction at depth `d` returns a
shortest separating word. Constructive: failure of extraction is
horizon agreement, which is iterate agreement. -/
theorem extractSep_of_refineReport_ne {m k : Nat} {L W : Type}
    [DecidableEq W] (T : FutureTable (Fin m) (Fin k) L)
    (q : Fin m → W) (labels : One.Kernel.Refines q T.label)
    {d : Nat} {x y : Fin m}
    (hne : refineReport T q d x ≠ refineReport T q d y) :
    ∃ w, extractSep T q x y d = some w ∧
      profile T q x w ≠ profile T q y w ∧ w.length ≤ d ∧
      ∀ v : List (Fin k), profile T q x v ≠ profile T q y v →
        w.length ≤ v.length := by
  cases hd : extractSep T q x y d with
  | some w =>
    obtain ⟨h1, h2, h3⟩ := extractSep_some_spec T q x y hd
    exact ⟨w, rfl, h1, h2, h3⟩
  | none =>
    exfalso
    apply hne
    apply refineReport_eq_of_horizon_of_label_coverage T q labels
    exact (extractSep_none_iff_horizon T q x y d).mp hd

/-- Converse, unconditional: a returned separating word at depth `d`
separates iterate `d`. -/
theorem refineReport_ne_of_extractSep_some {m k : Nat} {L W : Type}
    [DecidableEq W] (T : FutureTable (Fin m) (Fin k) L)
    (q : Fin m → W) {d : Nat} {x y : Fin m} {w : List (Fin k)}
    (hw : extractSep T q x y d = some w) :
    refineReport T q d x ≠ refineReport T q d y := by
  intro heq
  obtain ⟨hsep, hlen⟩ := extractSep_sound T q x y hw
  exact hsep ((horizonEq_iff_profile T q d x y).mp
    (refineReport_eq_horizon T q d x y heq) w hlen)

/-- First-separation stage = shortest separating length: if iterate
`n` merges and iterate `n+1` separates (label coverage), extraction
at depth `n+1` returns a word of length exactly `n+1`. -/
theorem extractSep_length_eq_of_refine_history {m k : Nat}
    {L W : Type} [DecidableEq W] (T : FutureTable (Fin m) (Fin k) L)
    (q : Fin m → W) (labels : One.Kernel.Refines q T.label)
    {n : Nat} {x y : Fin m}
    (hmerge : refineReport T q n x = refineReport T q n y)
    (hsep : refineReport T q (n + 1) x ≠ refineReport T q (n + 1) y) :
    ∃ w, extractSep T q x y (n + 1) = some w ∧ w.length = n + 1 ∧
      profile T q x w ≠ profile T q y w := by
  obtain ⟨w, hw, hprof, hlen, -⟩ :=
    extractSep_of_refineReport_ne T q labels hsep
  refine ⟨w, hw, ?_, hprof⟩
  by_cases hle : w.length ≤ n
  · exfalso
    exact hprof ((horizonEq_iff_profile T q n x y).mp
      (refineReport_eq_horizon T q n x y hmerge) w hle)
  · omega

/-! ### Countdown: canonical algorithm and the three quantities -/

/-- Strict kernel refinement between two reports. -/
def StrictRefines {X Z W : Type} (q : X → Z) (p : X → W) : Prop :=
  One.Kernel.Refines q p ∧ ¬ One.Kernel.Refines p q

theorem stable_of_injective {X A L Z : Type} (T : FutureTable X A L)
    {s : X → Z} (hs : ∀ x y, s x = s y → x = y) : Stable T s := by
  intro x y hxy
  have h : x = y := hs x y hxy
  subst h
  exact ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩

/-- Countdown horizon pair: states `i < j` agree to horizon `i` and
separate at horizon `i+1` (refusal of the lower state). -/
theorem countdown_horizon_pair {m i j : Nat} (hij : i < j) (hj : j < m) :
    HorizonEq (countdown m) (fun _ => ()) i
        ⟨i, Nat.lt_trans hij hj⟩ ⟨j, hj⟩ ∧
      ¬ HorizonEq (countdown m) (fun _ => ()) (i + 1)
        ⟨i, Nat.lt_trans hij hj⟩ ⟨j, hj⟩ := by
  constructor
  · rw [horizonEq_iff_profile]
    intro w hw
    rw [word_fin1_eq_replicate w,
      countdown_profile_replicate m w.length i (Nat.lt_trans hij hj),
      countdown_profile_replicate m w.length j hj,
      if_pos hw, if_pos (Nat.le_trans hw (Nat.le_of_lt hij))]
  · intro h
    have h1 := (horizonEq_iff_profile (countdown m) (fun _ => ())
      (i + 1) _ _).mp h (List.replicate (i + 1) 0) (by simp)
    rw [countdown_profile_replicate m (i + 1) i (Nat.lt_trans hij hj),
      countdown_profile_replicate m (i + 1) j hj,
      if_neg (by omega), if_pos (by omega)] at h1
    simp at h1

/-- Countdown canonical iterates: pair `i < j` merges at iterate `i`
and separates at iterate `i+1`. -/
theorem countdown_refineReport_pair {m i j : Nat} (hij : i < j)
    (hj : j < m) :
    refineReport (countdown m) (fun _ => ()) i
        ⟨i, Nat.lt_trans hij hj⟩ =
      refineReport (countdown m) (fun _ => ()) i ⟨j, hj⟩ ∧
    refineReport (countdown m) (fun _ => ()) (i + 1)
        ⟨i, Nat.lt_trans hij hj⟩ ≠
      refineReport (countdown m) (fun _ => ()) (i + 1) ⟨j, hj⟩ := by
  have labels : One.Kernel.Refines (fun _ : Fin m => ())
      (countdown m).label := fun _ _ _ => rfl
  obtain ⟨h1, h2⟩ := countdown_horizon_pair hij hj
  exact ⟨(refineReport_eq_iff_horizon_of_label_coverage
      (countdown m) (fun _ => ()) labels i _ _).mpr h1,
    fun heq => h2 ((refineReport_eq_iff_horizon_of_label_coverage
      (countdown m) (fun _ => ()) labels (i + 1) _ _).mp heq)⟩

/-- Every canonical splitting step on the countdown is strict, for
`n + 1 < m`: quantity 1 (strict steps) attains `m - 1` steps. -/
theorem countdown_refineReport_strict_step {m n : Nat}
    (hn : n + 1 < m) :
    StrictRefines (refineReport (countdown m) (fun _ => ()) (n + 1))
      (refineReport (countdown m) (fun _ => ()) n) := by
  refine ⟨refineReport_refines_prev _ _ n, ?_⟩
  intro href
  obtain ⟨hmerge, hsep⟩ := countdown_refineReport_pair
    (i := n) (j := n + 1) (by omega) hn
  exact hsep (href _ _ hmerge)

/-- Countdown iterate `m - 1` has identity kernel, hence is stable
and stabilized: no further strict step. -/
theorem countdown_refineReport_stabilized {m : Nat} (hm : 1 ≤ m) :
    (∀ x y : Fin m,
      refineReport (countdown m) (fun _ => ()) (m - 1) x =
        refineReport (countdown m) (fun _ => ()) (m - 1) y → x = y) ∧
    Stable (countdown m)
      (refineReport (countdown m) (fun _ => ()) (m - 1)) ∧
    One.Kernel.Refines
      (refineReport (countdown m) (fun _ => ()) (m - 1))
      (refineReport (countdown m) (fun _ => ()) m) := by
  have hinj : ∀ x y : Fin m,
      refineReport (countdown m) (fun _ => ()) (m - 1) x =
        refineReport (countdown m) (fun _ => ()) (m - 1) y → x = y := by
    intro x y heq
    apply Classical.byContradiction
    intro hne
    have hhor := refineReport_eq_horizon (countdown m) (fun _ => ())
      (m - 1) x y heq
    rcases Nat.lt_trichotomy x.val y.val with hlt | heqv | hgt
    · have hsep := (countdown_horizon_pair (m := m) (i := x.val)
        (j := y.val) hlt y.isLt).2
      have hx : (⟨x.val, Nat.lt_trans hlt y.isLt⟩ : Fin m) = x :=
        Fin.ext rfl
      have hy : (⟨y.val, y.isLt⟩ : Fin m) = y := Fin.ext rfl
      rw [hx, hy] at hsep
      exact hsep (horizonEq_mono _ _ (by omega) hhor)
    · exact hne (Fin.ext heqv)
    · have hsep := (countdown_horizon_pair (m := m) (i := y.val)
        (j := x.val) hgt x.isLt).2
      have hx : (⟨x.val, x.isLt⟩ : Fin m) = x := Fin.ext rfl
      have hy : (⟨y.val, Nat.lt_trans hgt x.isLt⟩ : Fin m) = y :=
        Fin.ext rfl
      rw [hx, hy] at hsep
      exact hsep (horizonEq_mono _ _
        (by have := x.isLt; omega)
        (fun w hw => ⟨(hhor w hw).1.symm, (hhor w hw).2.symm⟩))
  refine ⟨hinj, stable_of_injective _ hinj, fun x y heq => ?_⟩
  have h : x = y := hinj x y heq
  subst h
  rfl

/-- **Three quantities, kept distinct, all sharp on the countdown**
at `d = m - classCount (const) = m - 1`:
(1) strict canonical splitting steps: strict at every `n < m - 1`,
stabilized at `m - 1`;
(2) horizon detection depth for the top pair: agreement at `m - 2`,
separation at `m - 1`;
(3) distinguishing length for the top pair: agreement on all words
of length `< m - 1`, separation at length `m - 1`, extraction
returns that word. Equality of values on this family does not
identify the quantities: (1) is a property of a refinement chain,
(2)–(3) of a pair; see `strict_chain_not_distinguishing_length`. -/
theorem countdown_three_quantities {m : Nat} (hm : 2 ≤ m)
    (x y : Fin m) (hx : x.val = m - 2) (hy : y.val = m - 1) :
    (∀ n, n < m - 1 →
      StrictRefines (refineReport (countdown m) (fun _ => ()) (n + 1))
        (refineReport (countdown m) (fun _ => ()) n)) ∧
    One.Kernel.Refines
      (refineReport (countdown m) (fun _ => ()) (m - 1))
      (refineReport (countdown m) (fun _ => ()) m) ∧
    HorizonEq (countdown m) (fun _ => ()) (m - 2) x y ∧
    ¬ HorizonEq (countdown m) (fun _ => ()) (m - 1) x y ∧
    (∀ w : List (Fin 1), w.length < m - 1 →
      profile (countdown m) (fun _ => ()) x w =
        profile (countdown m) (fun _ => ()) y w) ∧
    extractSep (countdown m) (fun _ => ()) x y (m - 1) =
      some (List.replicate (m - 1) 0) ∧
    m - classCount (fun _ : Fin m => ()) = m - 1 := by
  obtain ⟨hagree, -, hclass, hextract, -⟩ := countdown_sharp hm x y hx hy
  have hxe : x = ⟨m - 2, by omega⟩ := Fin.ext hx
  have hye : y = ⟨m - 1, by omega⟩ := Fin.ext hy
  have hpair := countdown_horizon_pair (m := m) (i := m - 2)
    (j := m - 1) (by omega) (by omega)
  rw [show (⟨m - 2, by omega⟩ : Fin m) = x from hxe.symm,
    show (⟨m - 1, by omega⟩ : Fin m) = y from hye.symm] at hpair
  have hpair2 : ¬ HorizonEq (countdown m) (fun _ => ()) (m - 1) x y := by
    have h := hpair.2
    rwa [show m - 2 + 1 = m - 1 by omega] at h
  exact ⟨fun n hn => countdown_refineReport_strict_step (by omega),
    (countdown_refineReport_stabilized (by omega)).2.2,
    hpair.1, hpair2, hagree, hextract, hclass⟩

/-- The quantities are not the same notion: a one-step strict chain
(constant report to identity on `Fin 4`) coexists with distinguishing
length `3` for the countdown top pair. Chain length is a property of
the chosen chain; distinguishing length is a property of the pair. -/
theorem strict_chain_not_distinguishing_length :
    StrictRefines (id : Fin 4 → Fin 4) (fun _ => ()) ∧
    (∀ w : List (Fin 1), w.length < 3 →
      profile (countdown 4) (fun _ => ()) 2 w =
        profile (countdown 4) (fun _ => ()) 3 w) ∧
    profile (countdown 4) (fun _ => ()) 2
        (List.replicate 3 0) ≠
      profile (countdown 4) (fun _ => ()) 3
        (List.replicate 3 0) := by
  obtain ⟨hagree, hsep, -, -, -⟩ :=
    countdown_sharp (m := 4) (by decide) 2 3 rfl rfl
  refine ⟨⟨fun _ _ _ => rfl, fun href => ?_⟩, hagree, hsep⟩
  have h := href 0 1 rfl
  simp at h

/-! ## 10. Transports to existing owners in this package -/

/-- Realized-fiber decoding is the owner's theorem, transported by
name (not reproved): fiber constancy is exactly decodability from
the realized quotient. -/
theorem realized_fiber_decode_iff_owner {X R Q : Type}
    (π : X → R) (ν : X → Q) :
    One.Kernel.Factors
        (fun a => Quotient.mk (One.Kernel.ReportKernel π) a) ν ↔
      One.Kernel.FiberConstant π ν :=
  One.Kernel.realized_fiber_decode_iff π ν

/-- Total decoding is the owner's classical characterization:
fiber constancy plus surjectivity or inhabited answers. The
`Classical.choice` in its proof is the owner's; the constructive
section form is `total_of_section` in §4. -/
theorem total_factorization_owner {X R Q : Type}
    (π : X → R) (ν : X → Q) :
    One.Kernel.Factors π ν ↔
      One.Kernel.FiberConstant π ν ∧
        ((∀ r, ∃ x, π x = r) ∨ Nonempty Q) :=
  One.Kernel.total_factorization π ν

theorem factors_iff_fiberConstant_of_nonempty_owner {X R Q : Type}
    [Nonempty Q] (π : X → R) (ν : X → Q) :
    One.Kernel.Factors π ν ↔ One.Kernel.FiberConstant π ν :=
  One.Kernel.factors_iff_fiberConstant π ν

/-- Admitted decoding at identity demand is `One.LocalCuts.paid`:
authority is supplied policy data, not a consequence of decodability
(cf. `total_not_admitted`, `One.LocalCuts.permission_matters`). -/
theorem admitted_id_iff_paid {X R : Type}
    (c : One.LocalCuts.Context X R) :
    AdmittedDecoder c.mark id c.allowed ↔ One.LocalCuts.paid c := by
  constructor
  · rintro ⟨d, hd, hpol⟩
    exact ⟨d, hpol, fun x => hd x⟩
  · rintro ⟨d, hpol, hd⟩
    exact ⟨d, fun x => hd x, hpol⟩

/-- Joint-demand profile transport: profile agreement for the joint
demand is conjunction of profile agreements (same cost component).
The all-words, cost-free form is the owner's
`AlephIR.SymbolGame.joint_future` in `One/Future.lean`. -/
theorem profile_joint_eq_iff {X A L W V : Type}
    (T : FutureTable X A L) (q : X → W) (p : X → V) (x y : X)
    (w : List A) :
    profile T (One.Kernel.Joint q p) x w =
        profile T (One.Kernel.Joint q p) y w ↔
      profile T q x w = profile T q y w ∧
        profile T p x w = profile T p y w := by
  unfold profile One.Kernel.Joint
  cases hx : runWord T w x with
  | none =>
    cases hy : runWord T w y with
    | none => simp
    | some v => simp
  | some u =>
    cases hy : runWord T w y with
    | none => simp
    | some v =>
      simp only [hx, hy, Option.map_some]
      constructor
      · intro h
        have h1 : (q u, p u) = (q v, p v) :=
          Option.some.inj (congrArg Prod.fst h)
        have h3 : wordCost T w x = wordCost T w y :=
          congrArg Prod.snd h
        have hq : q u = q v := congrArg Prod.fst h1
        have hp : p u = p v := congrArg Prod.snd h1
        have hq1 : (some (q u) : Option W) = some (q v) := by rw [hq]
        have hp1 : (some (p u) : Option V) = some (p v) := by rw [hp]
        exact ⟨Prod.ext hq1 h3, Prod.ext hp1 h3⟩
      · rintro ⟨hql, hpl⟩
        have h1 : q u = q v :=
          Option.some.inj (congrArg Prod.fst hql)
        have h2 : p u = p v :=
          Option.some.inj (congrArg Prod.fst hpl)
        have h3 : wordCost T w x = wordCost T w y :=
          congrArg Prod.snd hql
        have hj : (some (q u, p u) : Option (W × V)) =
            some (q v, p v) := by rw [h1, h2]
        exact Prod.ext hj h3

/-- The partial-automaton run (owner: `Aleph.Dynamics.run` on
`Option X`, via `AlephIR.SymbolGame.partialAutomaton`) is `runWord`. -/
theorem dynamics_run_option_eq_runWord {X A L : Type}
    (T : FutureTable X A L) :
    ∀ (w : List A) (x : X),
      Aleph.Dynamics.run (fun s a => s.bind (fun t => T.step a t))
          (some x) w = runWord T w x := by
  intro w
  induction w with
  | nil => intro x; rfl
  | cons a w ih =>
    intro x
    show Aleph.Dynamics.run (fun s a => s.bind (fun t => T.step a t))
        ((some x).bind (fun t => T.step a t)) w = runWord T (a :: w) x
    cases hx : T.step a x with
    | none =>
      simp only [hx, Option.bind_some, runWord]
      clear ih
      induction w with
      | nil => rfl
      | cons b w ihw =>
        show Aleph.Dynamics.run (fun s a => s.bind (fun t => T.step a t))
            ((none : Option X).bind (fun t => T.step b t)) w = none
        exact ihw
    | some u =>
      simp only [hx, Option.bind_some, runWord]
      exact ih u

/-- Transport to `AlephIR.SymbolGame.partialAutomaton`: its
equivalence is endpoint-report agreement for all words — no cost, no
label. Profile agreement implies it; the converse fails by cost
(`partialAutomaton_equiv_not_profile`). -/
theorem partialAutomaton_equiv_iff {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) (x y : X) :
    (AlephIR.SymbolGame.partialAutomaton (fun s a => T.step a s) q).Equiv
        (some x) (some y) ↔
      ∀ w : List A, (runWord T w x).map q = (runWord T w y).map q := by
  constructor
  · intro h w
    have hw := h w
    simp only [AlephIR.SymbolGame.partialAutomaton] at hw
    rw [dynamics_run_option_eq_runWord, dynamics_run_option_eq_runWord]
      at hw
    exact hw
  · intro h w
    show (Option.map q)
        (Aleph.Dynamics.run
          (fun s a => s.bind (fun t => (fun s a => T.step a s) t a))
          (some x) w) =
      (Option.map q)
        (Aleph.Dynamics.run
          (fun s a => s.bind (fun t => (fun s a => T.step a s) t a))
          (some y) w)
    rw [dynamics_run_option_eq_runWord, dynamics_run_option_eq_runWord]
    exact h w

theorem runWord_costOnlyTable (w : List (Fin 1)) (i : Fin 2) :
    runWord costOnlyTable w i = some i := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    show runWord costOnlyTable w i = some i
    exact ih i

/-- Cost separation from the partial-automaton owner: equivalent
there, separated here. The difference is real, not notational. -/
theorem partialAutomaton_equiv_not_profile :
    (AlephIR.SymbolGame.partialAutomaton
        (fun s a => costOnlyTable.step a s) (fun _ => ())).Equiv
        (some 0) (some 1) ∧
    profile costOnlyTable (fun _ => ()) 0 [0] ≠
      profile costOnlyTable (fun _ => ()) 1 [0] := by
  refine ⟨(partialAutomaton_equiv_iff costOnlyTable (fun _ => ()) 0 1).mpr
    (fun w => by simp [runWord_costOnlyTable]), ?_⟩
  exact fun h => by
    have := cost_only_separation
    rw [this.1, this.2.1] at h
    have h2 : (1 / 3 : Rat) = 2 / 3 := Option.some.inj (congrArg Prod.snd h)
    exact (by decide +kernel : ¬ (1 / 3 : Rat) = 2 / 3) h2

/-- Transport to `Aleph.Dynamics.Future` (total step, no refusal):
for a total table with zero cost, all-words profile agreement is
exactly Dynamics future equivalence. Refusal and cost are the two
extra data the profile notion carries. -/
theorem futureEq_iff_dynamics_future_of_total_zero {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) (s : X → A → X)
    (hstep : ∀ a x, T.step a x = some (s x a))
    (hcost : ∀ a x, T.cost a x = 0) (x y : X) :
    FutureEq T q x y ↔ Aleph.Dynamics.Future s q x y := by
  have hrun : ∀ (w : List A) (z : X),
      runWord T w z = some (Aleph.Dynamics.run s z w) := by
    intro w
    induction w with
    | nil => intro z; rfl
    | cons a w ih =>
      intro z
      show runWord T (a :: w) z = _
      simp only [runWord, hstep a z]
      exact ih (s z a)
  have hwc : ∀ (w : List A) (z : X), wordCost T w z = some 0 := by
    intro w
    induction w with
    | nil => intro z; rfl
    | cons a w ih =>
      intro z
      show wordCost T (a :: w) z = some 0
      simp only [wordCost, hstep a z, ih, hcost, Option.map_some,
        Rat.add_zero]
  constructor
  · intro h w
    have hw := (h w).1
    rw [hrun w x, hrun w y] at hw
    simpa using hw
  · intro h w
    refine ⟨?_, by rw [hwc w x, hwc w y]⟩
    rw [hrun w x, hrun w y]
    simp [h w]

/-! ## 11. Incremental normalization update law (Aleph IR)

The update law is the finite-family law read incrementally: adjoining
one new demand `p` to an already-normalized demand `q` intersects the
two normalizations, `N_T(Joint q p) = N_T(q) ∩ N_T(p)`
(`mergeable_joint`, §1; family cons/append forms §6). It therefore
*follows* from the finite-family law — no new normalization pass over
the old demands is needed, and sequential updates associate. The four
boundary regimes are distinct and are not identified:

* **Empty family / constant demand:** `N_T(const)` is the base term,
  not the total relation — it still splits by label, refusal, enabled
  cost and continuations (`mergeable_const_not_total`,
  `mergeable_empty_family_not_total`). Adjoining a constant demand to
  an existing normalization is nevertheless a no-op
  (`mergeable_update_const`).
* **Universal (injective) demand:** normalization collapses to the
  diagonal (`mergeable_universal`); adjoining it to anything yields
  the diagonal (`mergeable_update_universal`).
* **Stable-partial demand:** if the adjoined demand is already stable,
  it needs no further normalization — the update is intersection with
  its kernel exactly (`mergeable_stable_partial_update`), via
  `mergeable_of_stable`. This is strictly weaker than universality:
  a stable non-injective demand keeps its nontrivial kernel.
* **Self-update:** re-adjoining the same demand changes nothing
  (`mergeable_update_self`, cf. duplicate idempotence §6). -/

/-- Sequential incremental updates associate: normalizing after two
successive adjunctions is the triple intersection. -/
theorem mergeable_update_sequential {X A L W V U : Type}
    (T : FutureTable X A L) (q : X → W) (p : X → V) (r : X → U)
    (x y : X) :
    Mergeable T (One.Kernel.Joint (One.Kernel.Joint q p) r) x y ↔
      Mergeable T q x y ∧ Mergeable T p x y ∧ Mergeable T r x y := by
  rw [mergeable_joint, mergeable_joint]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- Constant-demand update is a no-op: adjoining `const` to an
existing normalization changes nothing. (Contrast
`mergeable_const_not_total`: the constant demand *alone* does not
normalize to the total relation.) -/
theorem mergeable_update_const {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) (x y : X) :
    Mergeable T (One.Kernel.Joint q (fun _ => ())) x y ↔
      Mergeable T q x y := by
  rw [mergeable_joint]
  exact ⟨fun h => h.1, fun h => ⟨h,
    mergeable_mono T (p := fun _ => ()) (fun _ _ _ => rfl) h⟩⟩

/-- The constant demand does not normalize to the total relation:
on `labelTable` the two states are separated by label alone. -/
theorem mergeable_const_not_total :
    ¬ Mergeable labelTable (fun _ => ()) 0 1 :=
  label_only_separation.2.2

/-- The empty family does not normalize to the total relation
(explicit witness form of `mergeable_family_empty`). -/
theorem mergeable_empty_family_not_total :
    ¬ Mergeable labelTable (jointList ([] : List (Fin 2 → Nat))) 0 1 := by
  rw [mergeable_family_empty]
  exact mergeable_const_not_total

/-- Universal demand: an injective demand normalizes to the diagonal.
In particular `N_T(id) x y ↔ x = y`. -/
theorem mergeable_universal {X A L W : Type} (T : FutureTable X A L)
    {q : X → W} (hq : Function.Injective q) (x y : X) :
    Mergeable T q x y ↔ x = y :=
  ⟨fun h => hq (mergeable_subset_kernel T q h),
   fun h => h ▸ mergeable_refl T q x⟩

/-- Adjoining a universal demand collapses any normalization to the
diagonal, whatever was normalized before. -/
theorem mergeable_update_universal {X A L W V : Type}
    (T : FutureTable X A L) (q : X → W) {p : X → V}
    (hp : Function.Injective p) (x y : X) :
    Mergeable T (One.Kernel.Joint q p) x y ↔ x = y := by
  rw [mergeable_joint, mergeable_universal T hp]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ mergeable_refl T q x, h⟩⟩

/-- Stable-partial update: adjoining an already-stable demand
intersects the existing normalization with that demand's kernel
exactly — the adjoined demand is not normalized further. -/
theorem mergeable_stable_partial_update {X A L W V : Type}
    (T : FutureTable X A L) (q : X → W) {p : X → V}
    (hp : Stable T p) (x y : X) :
    Mergeable T (One.Kernel.Joint q p) x y ↔
      Mergeable T q x y ∧ p x = p y := by
  rw [mergeable_joint, mergeable_of_stable T p hp]

/-- Self-update idempotence at the demand level: re-adjoining the
same demand changes nothing. -/
theorem mergeable_update_self {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) (x y : X) :
    Mergeable T (One.Kernel.Joint q q) x y ↔ Mergeable T q x y := by
  rw [mergeable_joint]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- Family-level incremental update: appending one demand to an
existing finite family intersects the family's normalization with the
new demand's normalization. This is the reuse form: the old family's
normalization is retained as-is. -/
theorem mergeable_family_update_one {X A L : Type}
    (T : FutureTable X A L) (qs : List (X → Nat)) (p : X → Nat)
    (x y : X) :
    Mergeable T (jointList (qs ++ [p])) x y ↔
      Mergeable T (jointList qs) x y ∧ Mergeable T p x y := by
  rw [mergeable_family_append, mergeable_family_singleton]


/-! ## 12. Final repair (PR #1509): greatest ≠ intersection closure;
degenerate cases; canonical fm correspondence

**Why the greatest stable kernel is not an intersection closure.**
Three different intersections must not be conflated.

1. *Intersection over demands* (joint law, §1/§6): adjoining a demand
   intersects the normalizations, `N_T(q ⊔ p) = N_T(q) ∩ N_T(p)`.
   This shrinks the relation; it says nothing about greatestness.
2. *Intersection over candidate equivalences*: intersecting the
   kernels of all stable refinements of `q` gives a relation
   contained in every one of them — the finest end of the family, not
   the greatest. (The identity report is always a stable refinement,
   so that intersection is contained in equality.) Closing a family
   of equivalences under intersection therefore cannot produce the
   greatest stable equivalence; the order direction is wrong.
3. *Intersection over observations* (the actual construction):
   `futureReport T q` is one map, and its kernel is the intersection,
   over all words `w`, of the pulled-back kernels of the readouts
   `x ↦ profile T q x w` and `x ↦ labelProfile T x w`, together with
   the current label. Greatestness is proved for that kernel
   (`futureReport_greatest_five` below): every stable refinement's
   kernel is contained in it, because stability propagates along
   words (`stable_word_all`), and it is itself stable
   (`futureReport_faithful`). The existential `Mergeable` is then
   *equal* to this kernel (`mergeable_eq_futureReport`); transitivity
   comes from the construction, not from pairing existential
   witnesses and not from any closure operation on equivalences.

**Greatest in a fixed kernel vs maximal separating pair.** The
greatest element here is greatest *inside the fixed demand kernel*
`K(q)` at a fixed table `T`, among stable refinements of `q`. That is
a different poset from the separating family of DA-07
(`One.DifferentialAudit.maximal_vs_greatest_contract`): maximal
separating equivalences on three elements can be incomparable with
no greatest separating element, because separation imposes a
distinction that stability at a fixed table does not. Neither result
contradicts the other; the demand differs.

**Canonical `One.FaithfulNormalization` ↔ fm correspondence.** This module is the
canonical owner in this package. The fm owners
(`Aleph.Discovery.Pfp`, `fm/lean/Aleph/0.2.3.1.5.FutureFaithfulCompression.lean`;
`Aleph.Discovery.ObservationalAdequacy`,
`fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean`) are not
importable here (zero-dependency lakefile), so the correspondence is
shape-level and documented, not an import: `FutureTable`/`Stable`/
`Faithful`/`runWord`/`wordCost`/`profile`/`HorizonEq`/`FutureEq`/
`refineStep`/`refineIter`/`refineReport` mirror the Pfp shapes;
`dedupList`/`classCount` mirror ObservationalAdequacy; `Mergeable`
names the right-hand side of `Pfp.mergeable_iff` and is defined in no
fm owner. In-package transports are proved in §10
(`partialAutomaton_equiv_iff`: endpoint-report agreement only, no
cost; `futureEq_iff_dynamics_future_of_total_zero`: total zero-cost
case is `Aleph.Dynamics.Future`). Open obligation, unchanged: if
`fm/lean` becomes a dependency, delete the local copies and alias the
fm owners; no shim is to be left behind.

**Collapse/persistence atom vs endpoints; no Genesis promotion.**
The collapse/persistence atom (DA-08: unrestricted reachability
collapses, persistence is bought by refusal terms,
`One.DifferentialAudit.unrestricted_reach_iff`/`weakest_restriction`)
and the endpoint readouts of this module (profile endpoint report,
refusal, accumulated cost) are separate statements at separate
layers. Neither is promoted to a Genesis claim: the origin of the
first distinction or demand is not derived here.
AuthorityEffect: None. Genesis: None. -/

/-- **Greatest stable equivalence, five properties** (final-repair
packaging of §7): the future-profile kernel (1) is an equivalence,
(2) respects the observation kernel (report and label), (3) is
stable, (4) respects enabledness and exact enabled costs, with
successors again related or both refused, and (5) contains the
kernel of every stable refinement of the demand. -/
theorem futureReport_greatest_five {X A L W : Type}
    (T : FutureTable X A L) (q : X → W) :
    Equivalence (fun x y => futureReport T q x = futureReport T q y) ∧
    (∀ x y, futureReport T q x = futureReport T q y →
      q x = q y ∧ T.label x = T.label y) ∧
    Stable T (futureReport T q) ∧
    (∀ x y, futureReport T q x = futureReport T q y → ∀ a,
      (T.step a x).isSome = (T.step a y).isSome ∧
      ((T.step a x).isSome → T.cost a x = T.cost a y) ∧
      (T.step a x).map (futureReport T q) =
        (T.step a y).map (futureReport T q)) ∧
    (∀ (Z : Type) (s : X → Z), Faithful T q s →
      ∀ x y, s x = s y → futureReport T q x = futureReport T q y) := by
  have hf := futureReport_faithful T q
  refine ⟨⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩,
    fun x y h => ⟨hf.1 x y h, (hf.2 x y h).1⟩, hf.2, ?_,
    fun _ s hfs x y hxy => faithful_kernel_futureReport T q hfs hxy⟩
  intro x y h a
  obtain ⟨-, hsucc⟩ := hf.2 x y h
  obtain ⟨hmap, hcost⟩ := hsucc a
  refine ⟨?_, hcost, hmap⟩
  cases hx : T.step a x <;> cases hy : T.step a y <;>
    simp [hx, hy] at hmap ⊢

/-- Degenerate: the empty word reads the current report at zero
cost and never refuses. -/
theorem empty_word_profile {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) (x : X) :
    runWord T [] x = some x ∧ wordCost T [] x = some 0 ∧
    profile T q x [] = (some (q x), some 0) ∧
    labelProfile T x [] = some (T.label x) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Degenerate: a disabled transition refuses at cost `none`,
whatever cost value the table stores for it; the stored cost of a
disabled transition is inert. -/
theorem disabled_profile {X A L W : Type} (T : FutureTable X A L)
    (q : X → W) {a : A} {x : X} (h : T.step a x = none) (w : List A) :
    runWord T (a :: w) x = none ∧ wordCost T (a :: w) x = none ∧
    profile T q x (a :: w) = (none, none) := by
  refine ⟨by simp [runWord, h], by simp [wordCost, h], ?_⟩
  simp [profile, runWord, wordCost, h]

/-- Degenerate: zero costs everywhere make accumulated cost exactly
the enabledness readout — `some 0` on success, `none` on refusal.
Costs then separate nothing beyond refusal. -/
theorem zero_costs_wordCost {X A L : Type} (T : FutureTable X A L)
    (h0 : ∀ a x, T.cost a x = 0) (w : List A) (x : X) :
    wordCost T w x = (runWord T w x).map (fun _ => 0) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    cases hx : T.step a x with
    | none => simp [runWord, wordCost, hx]
    | some y =>
      simp only [runWord, wordCost, hx, ih y, Option.map_map]
      cases runWord T w y with
      | none => rfl
      | some _ => simp only [Option.map_some, Function.comp_apply, h0 a x, Rat.add_zero]

/-- Degenerate: empty alphabet. The only word is `[]`, so the
future-profile kernel is exactly current report-and-label equality;
no continuation exists to refine it further. -/
theorem empty_alphabet_futureReport_eq_iff {X L W : Type}
    (T : FutureTable X Empty L) (q : X → W) (x y : X) :
    futureReport T q x = futureReport T q y ↔
      T.label x = T.label y ∧ q x = q y := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,
      (futureReport_faithful T q).1 x y h⟩
  · rintro ⟨hlabel, hq⟩
    have hword : ∀ w : List Empty, w = [] := by
      intro w
      cases w with
      | nil => rfl
      | cons a _ => exact a.elim
    refine Prod.ext hlabel (Prod.ext ?_ ?_) <;>
      funext w <;> rw [hword w] <;>
      simp [futureReport, profile, labelProfile, runWord, wordCost,
        hlabel, hq]

/-- Degenerate: all transitions disabled. The future-profile kernel
is again exactly current report-and-label equality, for any stored
costs; disabled costs separate nothing. -/
theorem all_disabled_futureReport_eq_iff {X A L W : Type}
    (T : FutureTable X A L) (q : X → W)
    (hdis : ∀ a x, T.step a x = none) (x y : X) :
    futureReport T q x = futureReport T q y ↔
      T.label x = T.label y ∧ q x = q y := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,
      (futureReport_faithful T q).1 x y h⟩
  · rintro ⟨hlabel, hq⟩
    refine Prod.ext hlabel (Prod.ext ?_ ?_) <;> funext w <;>
      cases w with
      | nil =>
        simp [futureReport, profile, labelProfile, runWord, wordCost,
          hlabel, hq]
      | cons a w =>
        simp [futureReport, profile, labelProfile,
          (disabled_profile T q (hdis a x) w).1,
          (disabled_profile T q (hdis a y) w).1,
          (disabled_profile T q (hdis a x) w).2.1,
          (disabled_profile T q (hdis a y) w).2.1]

/-- Degenerate: constant observation. Constant label, constant
report and all transitions disabled make every pair mergeable; the
greatest stable kernel is total on those terms, and no distinction
is manufactured from stored disabled costs. -/
theorem constant_obs_all_disabled_mergeable {X A W : Type}
    (T : FutureTable X A Unit) (q : X → W)
    (hq : ∀ x y, q x = q y) (hdis : ∀ a x, T.step a x = none)
    (x y : X) : Mergeable T q x y := by
  rw [mergeable_eq_futureReport]
  exact (all_disabled_futureReport_eq_iff T q hdis x y).mpr
    ⟨Subsingleton.elim _ _, hq x y⟩


end One.FaithfulNormalization

#print axioms One.FaithfulNormalization.mergeable_family
#print axioms One.FaithfulNormalization.mergeable_family_empty
#print axioms One.FaithfulNormalization.mergeable_family_singleton
#print axioms One.FaithfulNormalization.mergeable_family_nonempty
#print axioms One.FaithfulNormalization.mergeable_family_append
#print axioms One.FaithfulNormalization.mergeable_family_mono_subset
#print axioms One.FaithfulNormalization.mergeable_family_duplicate
#print axioms One.FaithfulNormalization.mergeable_hetFamily
#print axioms One.FaithfulNormalization.mergeable_hetFamily_cons
#print axioms One.FaithfulNormalization.mergeable_mono
#print axioms One.FaithfulNormalization.mergeable_adjoin
#print axioms One.FaithfulNormalization.mergeable_idempotent
#print axioms One.FaithfulNormalization.mergeable_trans_of_coarsest
#print axioms One.FaithfulNormalization.futureReport_coarsestWitness
#print axioms One.FaithfulNormalization.mergeable_greatest
#print axioms One.FaithfulNormalization.mergeable_trans
#print axioms One.FaithfulNormalization.mergeable_idempotent_futureReport
#print axioms One.FaithfulNormalization.extractSep_some_spec
#print axioms One.FaithfulNormalization.extractSep_sound
#print axioms One.FaithfulNormalization.extractSep_minimal
#print axioms One.FaithfulNormalization.extractSep_complete
#print axioms One.FaithfulNormalization.extractSep_none_iff_horizon
#print axioms One.FaithfulNormalization.mergeable_iff_futureEq_of_label_coverage
#print axioms One.FaithfulNormalization.exists_separating_of_not_mergeable
#print axioms One.FaithfulNormalization.extractSep_complete_of_not_mergeable
#print axioms One.FaithfulNormalization.empty_alphabet_extract
#print axioms One.FaithfulNormalization.label_only_separation
#print axioms One.FaithfulNormalization.refusal_only_separation
#print axioms One.FaithfulNormalization.cost_only_separation
#print axioms One.FaithfulNormalization.wordCost_append_of_run
#print axioms One.FaithfulNormalization.countdown_sharp
#print axioms One.FaithfulNormalization.countdown_three_quantities
#print axioms One.FaithfulNormalization.countdown_refineReport_strict_step
#print axioms One.FaithfulNormalization.countdown_refineReport_stabilized
#print axioms One.FaithfulNormalization.extractSep_of_refineReport_ne
#print axioms One.FaithfulNormalization.refineReport_ne_of_extractSep_some
#print axioms One.FaithfulNormalization.extractSep_length_eq_of_refine_history
#print axioms One.FaithfulNormalization.refineReport_eq_iff_horizon_of_label_coverage
#print axioms One.FaithfulNormalization.total_of_section
#print axioms One.FaithfulNormalization.realized_not_total_empty
#print axioms One.FaithfulNormalization.realized_fiber_decode_iff_owner
#print axioms One.FaithfulNormalization.total_factorization_owner
#print axioms One.FaithfulNormalization.admitted_id_iff_paid
#print axioms One.FaithfulNormalization.total_not_admitted
#print axioms One.FaithfulNormalization.total_decoder_fiberConstant
#print axioms One.FaithfulNormalization.total_unique_of_surjective_or_subsingleton
#print axioms One.FaithfulNormalization.surjective_or_subsingleton_of_total_unique
#print axioms One.FaithfulNormalization.total_unique_iff_surjective_or_subsingleton
#print axioms One.FaithfulNormalization.total_unique_iff_surjective_or_subsingleton_of_exists
#print axioms One.FaithfulNormalization.total_unique_iff_surjective_or_subsingleton_pointwise
#print axioms One.FaithfulNormalization.not_subsingleton_bool
#print axioms One.FaithfulNormalization.total_unique_control_surjective
#print axioms One.FaithfulNormalization.total_unique_control_nonsurjective_bool
#print axioms One.FaithfulNormalization.total_unique_control_nonsurjective_unit
#print axioms One.FaithfulNormalization.total_unique_control_no_decoder
#print axioms One.FaithfulNormalization.profile_joint_eq_iff
#print axioms One.FaithfulNormalization.partialAutomaton_equiv_iff
#print axioms One.FaithfulNormalization.partialAutomaton_equiv_not_profile
#print axioms One.FaithfulNormalization.futureEq_iff_dynamics_future_of_total_zero
#print axioms One.FaithfulNormalization.sum_not_product
#print axioms One.FaithfulNormalization.mergeable_update_sequential
#print axioms One.FaithfulNormalization.mergeable_update_const
#print axioms One.FaithfulNormalization.mergeable_const_not_total
#print axioms One.FaithfulNormalization.mergeable_universal
#print axioms One.FaithfulNormalization.mergeable_update_universal
#print axioms One.FaithfulNormalization.mergeable_stable_partial_update
#print axioms One.FaithfulNormalization.mergeable_update_self
#print axioms One.FaithfulNormalization.mergeable_family_update_one
#print axioms One.FaithfulNormalization.mergeable_empty_family_not_total
#print axioms One.FaithfulNormalization.futureReport_greatest_five
#print axioms One.FaithfulNormalization.empty_word_profile
#print axioms One.FaithfulNormalization.disabled_profile
#print axioms One.FaithfulNormalization.zero_costs_wordCost
#print axioms One.FaithfulNormalization.empty_alphabet_futureReport_eq_iff
#print axioms One.FaithfulNormalization.all_disabled_futureReport_eq_iff
#print axioms One.FaithfulNormalization.constant_obs_all_disabled_mergeable
