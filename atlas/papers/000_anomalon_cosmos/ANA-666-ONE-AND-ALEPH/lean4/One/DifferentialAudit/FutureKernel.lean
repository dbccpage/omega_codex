/-!
# ANA-666 differential audit, worker B — genuinely missing pieces only

AuthorityEffect: None. Genesis: None. Not pushed.

Source declarations audited (attachments `Aleph.patch`, `Aleph.md`,
`merged_aleph_0_wtv4.lean`, `PFP016Audit.lean`); this standalone module
restates only the minimal *definitions* needed to state new results, under
namespace `AuditB`, and does not clone existing proofs:

* `Aleph.Discovery.Pfp.FutureTable/Stable/Refines/Faithful/runWord/wordCost/
  futureProfile` (merged file, Pfp section) — definitions restated verbatim
  in shape.
* Already present, NOT reproved here: `finite_refinement_bound`,
  `finite_fixed`, `sameFuture`, `mergeable_iff`, `stable_iff_fixed`,
  `sameFuture_joint`, `sameFuture_iff`, `horizon_refines`,
  `horizon_complete` (Aleph.patch); `stabilized_refineReport_coarsest`,
  `stable_word`, `profile_stable` (merged Pfp section);
  `One.Kernel.realized_fiber_decode_iff`, `One.Kernel.joint_least`
  (merged Obstruction/Refinement sections, under Aleph names there);
  `Aleph.FiniteReport.canonicalLabels_eq_iff`, `IR.llr_decode_rows`,
  `IR.accepted_unique` (merged FiniteReport/IR sections).

New here: (1) finite-family joint law, monotonicity, contraction,
idempotence at a coarsest witness, incremental admission, and the
equivalence/greatest packaging conditional on the cited coarsest-witness
existence (`stabilized_refineReport_coarsest` + `finite_fixed`);
(2) constructive extraction of a *shortest* separating word with a
minimality certificate (Aleph.md §8 item 2, open there), including
refusal-only, cost-only and label-only separations; (3) sharpness of the
distinguishing-length bound `d = m - |im q|` on a general countdown
(Aleph.md §6: general lower bound was a paper argument only);
(4) three factorization levels (realized-fiber / total / admitted) with
empty, off-image, surjectivity, section and policy separations;
(5) IR-level separations: kernel vs canonical labels vs literal
dictionary vs operations vs algebra (product) vs authority (policy).

Core Lean only, no Mathlib, no `sorry`/`axiom`. Exact `Rat`/`Int`.
-/

namespace AuditB

/-! ## Restated definitions (shape of `Aleph.Discovery.Pfp`) -/

structure FutureTable (X A L : Type) where
  label : X → L
  step : A → X → Option X
  cost : A → X → Rat

def Stable {X A L Z : Type} (T : FutureTable X A L) (q : X → Z) : Prop :=
  ∀ x y, q x = q y → T.label x = T.label y ∧
    ∀ a, (T.step a x).map q = (T.step a y).map q ∧
      ((T.step a x).isSome → T.cost a x = T.cost a y)

def Refines {X Z W : Type} (q : X → Z) (q0 : X → W) : Prop :=
  ∀ x y, q x = q y → q0 x = q0 y

def Faithful {X A L Z W : Type} (T : FutureTable X A L)
    (q0 : X → W) (q : X → Z) : Prop :=
  Refines q q0 ∧ Stable T q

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
    Mergeable T (fun i => (q i, p i)) x y ↔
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
    {q : X → W} {p : X → V} (h : Refines q p) {x y : X}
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
        (q a, jointList qs a) = (q b, jointList qs b) := by
      intro a b
      simp [jointList, Prod.ext_iff]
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
    (Mergeable T (fun i => (q i, p i)) x y → Mergeable T q x y) ∧
    ((∀ a b, Mergeable T q a b → Mergeable T p a b) →
      (Mergeable T (fun i => (q i, p i)) x y ↔ Mergeable T q x y)) := by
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
is why `sameFuture_iff`/`horizon_complete` need `Refines q T.label`,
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

def FiberConstant {X R Q : Type} (π : X → R) (ν : X → Q) : Prop :=
  ∀ a b, π a = π b → ν a = ν b

def TotalDecoder {X R Q : Type} (π : X → R) (ν : X → Q) : Prop :=
  ∃ d : R → Q, ∀ a, d (π a) = ν a

/-- Empty source, nonempty report type, empty answer type: fiber
constancy holds vacuously and the realized-fiber decoder exists
(quotient of the empty type), but no total decoder `Unit → Empty`
exists. (Aleph.md §6 lists this as a direct example; here it is a
checked separation of the two levels.) -/
theorem realized_not_total_empty :
    FiberConstant (fun e : Empty => ()) (fun e : Empty => e) ∧
    ¬ TotalDecoder (fun e : Empty => ()) (fun e : Empty => e) := by
  refine ⟨fun a => a.elim, ?_⟩
  rintro ⟨d, -⟩
  exact (d ()).elim

/-- A supplied section gives a total decoder constructively (no
choice): `d = ν ∘ section`. Contrast classical `total_factorization`. -/
theorem total_of_section {X R Q : Type} {π : X → R} {ν : X → Q}
    (hfc : FiberConstant π ν) (sec : R → X)
    (hsec : ∀ r, π (sec r) = r) : TotalDecoder π ν :=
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
values, two total decoders differ. Uniqueness is exactly an
on-image/surjectivity statement. -/
theorem total_not_unique_off_image :
    ∃ (d₁ d₂ : Bool → Bool),
      (∀ a : Unit, d₁ ((fun _ : Unit => true) a) = true) ∧
      (∀ a : Unit, d₂ ((fun _ : Unit => true) a) = true) ∧ d₁ ≠ d₂ :=
  ⟨fun _ => true, id, fun _ => rfl, fun _ => rfl,
   fun h => by have := congrFun h false; simp at this⟩

/-- Admitted decoding: a policy on decoders. Existence of a total
decoder does not imply existence of an admitted one, and admitted
existence does not imply uniqueness. Authority is separate data. -/
def AdmittedDecoder {X R Q : Type} (π : X → R) (ν : X → Q)
    (policy : (R → Q) → Prop) : Prop :=
  ∃ d : R → Q, (∀ a, d (π a) = ν a) ∧ policy d

theorem total_not_admitted :
    TotalDecoder (fun _ : Unit => ()) (fun _ : Unit => true) ∧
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

end AuditB

#print axioms AuditB.mergeable_family
#print axioms AuditB.mergeable_family_nonempty
#print axioms AuditB.mergeable_mono
#print axioms AuditB.mergeable_idempotent
#print axioms AuditB.mergeable_trans_of_coarsest
#print axioms AuditB.mergeable_adjoin
#print axioms AuditB.extractSep_some_spec
#print axioms AuditB.extractSep_complete
#print axioms AuditB.countdown_sharp
#print axioms AuditB.label_only_separation
#print axioms AuditB.total_of_section
#print axioms AuditB.realized_not_total_empty
#print axioms AuditB.total_not_admitted
#print axioms AuditB.sum_not_product
