import Computation.CostModelIndependence

/-!
# Second-End Erasure Equivalence, Grammar vs Run-Charge Separation, and Two-Target Symmetry

Slice 9 (`DER-44985`) of the Witnessed-Difference Erasure investigation around `OWE-51` (`COMP-P-VERSUS-NP-OPEN`).
Separates formal distinctions, operational model comparisons, and symmetry obstructions without
making any claim to settle `OWE-51`:

1. **Axiom-Free Second-End Erasure Equivalence (`[]` — zero axioms):**
   Directly from the repository definitions (`InP`, `NP`, `PEqualsNP` in
   `Computation.PolyTimeClasses`), for a declared calculus `(M, pair)`, `PEqualsNP M pair` holds
   precisely when erasing a polynomially bounded second end from any polynomially checkable binary
   relation leaves a first-end relation decidable in polynomial cost
   (`pequalsnp_iff_second_end_erasure`, `pequalsnp_iff_paired_second_end_erasure`).
   In two-presentation terms, an accepted pair `(x, y)` settles a positive case directly
   (`accepted_pair_settles_first_end`), whereas a presentation exposing only `x` asks whether an
   admissible calculation can decide if `x` has any compatible second end.

2. **Two-Model Output-Length Charge Counterexample (Admitted Grammar vs Run Charge):**
   - `fnModel` (`Word → Word`) charges exact output length on every run (`SameRunChargeAsOutputLength`)
     with pairing `tpair`, satisfies all four repository structures (`CostModel`, `PairLen`,
     `Projection`, `PairTransport`), satisfies `PEqualsNP fnModel tpair`, and admits an exact
     constructive host-decidability qualification (`0 Classical.choice`): for every `L : Word → Prop`,
     both `InP fnModel L` and `NP fnModel tpair L` are equivalent to `Nonempty (DecidablePred L)`
     (`fnModel_inP_iff_decidablePred`, `fnModel_np_iff_decidablePred`), while
     retaining distinct word occurrences and opposite answers.
   - `oOutLenModel diagOracle` equips the bounded-query program grammar `OProg` and fixed computable
     diagonal oracle `diagOracle` (`Computation.CostModelIndependence`) with the **exact same
     output-length charge on every run** and **same pairing `tpair`**, satisfying all four repository
     structures. Yet `searchLang diagOracle` (`∃ y` of length `|x|` receiving `true` from
     `diagOracle`) lies in `NP` (`1` oracle query when `y` is supplied,
     `querySameLen_single_query_on_supplied_second_end`, `searchLang_in_NP_outLen`) and outside `P`
     (`no_oprog_decides_diag_outLen`, `searchLang_not_in_P_diag_outLen`,
     `diag_outLen_not_PEqualsNP`). Holding run charge fixed at output length therefore separates
     **(a) what a calculation may do (admitted grammar)** from **(b) what it pays for doing it
     (run charge)** (`grammar_vs_output_length_charge_separation`).

3. **Smallest Shared-First-End / Fano Gambit Two-Target Theorem (`[]` — zero axioms):**
   Given two witnessed occurrences sharing the same first end (`fst o0 = fst o1`, `o0 ≠ o1`) with
   record-exchange symmetry `swap` fixing everything visible at the first end (`fst ∘ swap = fst`)
   and exchanging the two records (`swap o0 = o1`, `swap o1 = o0`), a section exists
   (`∃ s, ∀ x, fst (s x) = x`, recognizing lift existence) while **no deterministic section respects
   `swap`** (`shared_first_end_two_targets`), giving the Fano gambit two distinct targets:
   recognizing that a lift exists versus returning a lift respecting declared changes of
   presentation.

Core-only Lean 4.33.0, zero Mathlib, zero `Classical.choice`, zero `sorryAx`; all theorems within
`[propext, Quot.sound]`, with `[]` (zero axioms) on all 4 second-end erasure theorems and all 6 shared-first-end
two-target theorems (`10` zero-axiom theorems total).
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.WitnessedOccurrenceCost

open OmegaCodex.Computation.PolyTimeClasses
open OmegaCodex.Computation.WitnessedDifferenceErasure
open OmegaCodex.Computation.CostModelIndependence

/-! ## Part 1. Axiom-Free Second-End Erasure Equivalence (`[]` — zero axioms) -/

/-- Presentation exposing only the first end `x`: asks whether `x` admits a compatible second end
    `y` within polynomial length bound `c * (|x| + 1)^k` accepted by paired predicate `V`. -/
def EraseSecondEnd (pair : Word → Word → Word) (c k : Nat) (V : Word → Prop) (x : Word) : Prop :=
  ∃ y : Word, y.length ≤ c * (x.length + 1) ^ k ∧ V (pair x y)

/-- A binary relation `R : Word → Word → Prop` is polynomially checkable in `(M, pair)` when some
    `InP M` predicate `V` on paired words agrees with `R` at every pair `(x, y)`. -/
def PolyCheckableRel (M : CostModel) (pair : Word → Word → Word)
    (R : Word → Word → Prop) : Prop :=
  ∃ V : Word → Prop, InP M V ∧ ∀ x y : Word, R x y ↔ V (pair x y)

/-- Erasing a polynomially bounded second end `y` (`|y| ≤ c * (|x| + 1)^k`) from binary relation
    `R : Word → Word → Prop` leaves the first-end relation `EraseRelSecondEnd c k R`. -/
def EraseRelSecondEnd (c k : Nat) (R : Word → Word → Prop) (x : Word) : Prop :=
  ∃ y : Word, y.length ≤ c * (x.length + 1) ^ k ∧ R x y

/-- Two-presentation witness settlement (`[]` axioms): an accepted pair `(x, y)` within the
    polynomial length bound settles a positive case of the first-end erased relation directly. -/
theorem accepted_pair_settles_first_end
    {pair : Word → Word → Word} {c k : Nat} {V : Word → Prop} {x y : Word}
    (hy : y.length ≤ c * (x.length + 1) ^ k) (hv : V (pair x y)) :
    EraseSecondEnd pair c k V x :=
  ⟨y, hy, hv⟩

/-- Erasing a polynomially bounded second end from any polynomially checkable binary relation yields
    an `NP M pair` relation (`[]` axioms). -/
theorem eraseRelSecondEnd_in_NP
    {M : CostModel} {pair : Word → Word → Word} {R : Word → Word → Prop}
    (hR : PolyCheckableRel M pair R) (c k : Nat) :
    NP M pair (EraseRelSecondEnd c k R) :=
  match hR with
  | ⟨V, hV, hRV⟩ =>
    ⟨c, k, V, hV, fun x =>
      ⟨fun ⟨y, hy, hr⟩ => ⟨y, hy, (hRV x y).mp hr⟩,
       fun ⟨y, hy, hv⟩ => ⟨y, hy, (hRV x y).mpr hv⟩⟩⟩

/-- **Axiom-Free Second-End Erasure Equivalence (`[]` — zero axioms):**
    For a declared calculus `(M, pair)`, `P` equals `NP` (`PEqualsNP M pair`) precisely when
    erasing a polynomially bounded second end from any polynomially checkable binary relation leaves
    a relation decidable in polynomial cost (`InP M`). -/
theorem pequalsnp_iff_second_end_erasure (M : CostModel) (pair : Word → Word → Word) :
    PEqualsNP M pair ↔
      ∀ (R : Word → Word → Prop), PolyCheckableRel M pair R →
        ∀ c k : Nat, InP M (EraseRelSecondEnd c k R) :=
  ⟨fun hpeq R hR c k => hpeq (EraseRelSecondEnd c k R) (eraseRelSecondEnd_in_NP hR c k),
   fun herase _L hNP =>
     match hNP with
     | ⟨c, k, V, hV, hx⟩ =>
       let R : Word → Word → Prop := fun x y => V (pair x y)
       have hR : PolyCheckableRel M pair R := ⟨V, hV, fun _ _ => Iff.rfl⟩
       match herase R hR c k with
       | ⟨e, he, hd⟩ => ⟨e, he, fun x => (hx x).trans (hd x)⟩⟩

/-- Direct paired-predicate form of the axiom-free second-end erasure equivalence (`[]` — zero
    axioms): `PEqualsNP M pair` holds iff `EraseSecondEnd pair c k V` lies in `InP M` for every
    `V` in `InP M` and every polynomial bound `(c, k)`. -/
theorem pequalsnp_iff_paired_second_end_erasure (M : CostModel) (pair : Word → Word → Word) :
    PEqualsNP M pair ↔
      ∀ (V : Word → Prop), InP M V → ∀ c k : Nat, InP M (EraseSecondEnd pair c k V) :=
  ⟨fun hpeq V hV c k =>
     hpeq (EraseSecondEnd pair c k V) ⟨c, k, V, hV, fun _ => Iff.rfl⟩,
   fun herase _L hNP =>
     match hNP with
     | ⟨c, k, V, hV, hx⟩ =>
       match herase V hV c k with
       | ⟨e, he, hd⟩ => ⟨e, he, fun x => (hx x).trans (hd x)⟩⟩

/-! ## Part 2. Output-Length Charge Qualification on `fnModel` (`0 Classical.choice`) -/

/-- A cost model charges exact output length on every run when `steps e w = (out e w).length`. -/
def SameRunChargeAsOutputLength (M : CostModel) : Prop :=
  ∀ (e : M.Prog) (w : Word), M.steps e w = (M.out e w).length

theorem fnModel_charge_eq_output_length : SameRunChargeAsOutputLength fnModel :=
  fun _ _ => rfl

/-- Constructive host-decidability qualification for `InP fnModel` (`0 Classical.choice`):
    a language `L` lies in `InP fnModel` iff `L` is constructively host-decidable
    (`Nonempty (DecidablePred L)`). -/
theorem fnModel_inP_iff_decidablePred (L : Word → Prop) :
    InP fnModel L ↔ Nonempty (DecidablePred L) := by
  refine ⟨?_, ?_⟩
  · intro hInP
    rcases hInP with ⟨e, _, hd⟩
    refine ⟨fun w => ?_⟩
    match h : fnModel.out e w with
    | [true] => exact isTrue ((hd w).mpr h)
    | [] => exact isFalse (fun hL => nomatch Eq.trans h.symm ((hd w).mp hL))
    | [false] => exact isFalse (fun hL => nomatch Eq.trans h.symm ((hd w).mp hL))
    | _ :: _ :: _ => exact isFalse (fun hL => nomatch Eq.trans h.symm ((hd w).mp hL))
  · intro hDec
    rcases hDec with ⟨inst⟩
    let e : Word → Word := fun w =>
      match inst w with
      | isTrue _ => [true]
      | isFalse _ => []
    refine ⟨e, ⟨1, 0, fun w => ?_⟩, fun w => ?_⟩
    · show (e w).length ≤ 1 * (w.length + 1) ^ 0
      rw [Nat.pow_zero, Nat.one_mul]
      dsimp only [e]
      cases inst w with
      | isTrue _ => exact Nat.le_refl 1
      | isFalse _ => exact Nat.zero_le 1
    · show L w ↔ e w = [true]
      dsimp only [e]
      cases inst w with
      | isTrue hL => exact ⟨fun _ => rfl, fun _ => hL⟩
      | isFalse hnL => exact ⟨fun hL => False.elim (hnL hL), fun heq => nomatch heq⟩

/-- Constructive host-decidability qualification for `NP fnModel tpair` (`0 Classical.choice`):
    for every `L : Word → Prop`, `NP fnModel tpair L ↔ Nonempty (DecidablePred L)`. -/
theorem fnModel_np_iff_decidablePred (L : Word → Prop) :
    NP fnModel tpair L ↔ Nonempty (DecidablePred L) :=
  ⟨fun hNP => (fnModel_inP_iff_decidablePred L).mp (fnModel_PEqualsNP L hNP),
   fun hDec => p_sub_np fnProjection ((fnModel_inP_iff_decidablePred L).mpr hDec)⟩

/-- `fnModel` retains distinct `Word` occurrences and opposite verdicts (`0 Classical.choice`):
    `[true]` and `[false]` remain distinct inputs and both `{[true]}` and its complement lie in
    `InP fnModel` with opposite answers on `[true]` and `[false]`. -/
theorem fnModel_retains_distinct_occurrences_and_opposite_verdicts :
    ([true] : Word) ≠ [false] ∧
    InP fnModel (fun w => w = [true]) ∧
    InP fnModel (fun w => w ≠ [true]) := by
  refine ⟨(fun h => nomatch h), ?_, ?_⟩
  · exact (fnModel_inP_iff_decidablePred (fun w => w = [true])).mpr ⟨inferInstance⟩
  · exact (fnModel_inP_iff_decidablePred (fun w => w ≠ [true])).mpr ⟨inferInstance⟩

/-! ## Part 3. Bounded-Query Oracle Grammar with Exact Output-Length Charge (`oOutLenModel`) -/

/-- Bounded-query oracle program algebra `OProg` equipped with the **exact same output-length run
    charge** as `fnModel`: every run `(oOutLenModel O).run p w` charges `((evalWithLog O p w).1).length`. -/
def oOutLenModel (O : Word → Bool) : CostModel where
  Prog := OProg
  run p w := let out := (evalWithLog O p w).1; (out, out.length)
  comp := OProg.comp
  κ := 1
  comp_out _ _ _ := rfl
  comp_cost q p x := by
    simp only [evalWithLog, Nat.one_mul]
    omega
  size_law _ _ := Nat.le_add_right _ _

theorem oOutLenModel_charge_eq_output_length (O : Word → Bool) :
    SameRunChargeAsOutputLength (oOutLenModel O) :=
  fun _ _ => rfl

def oOutLenProjection (O : Word → Bool) : Projection (oOutLenModel O) tpair where
  fst := .proj1
  proj_out x y := by
    show (dec (tpair x y)).1 = x
    rw [dec_tpair]
  proj_poly := ⟨1, 1, fun w => by
    show ((dec w).1).length ≤ 1 * (w.length + 1) ^ 1
    have hd := (dec_length w).1
    rw [Nat.pow_one, Nat.one_mul]
    omega⟩

def oOutLenPairTransport (O : Word → Bool) : PairTransport (oOutLenModel O) tpair where
  pmap := OProg.pmap
  pmap_out h x y := by
    show tpair (evalWithLog O h (dec (tpair x y)).1).1 (dec (tpair x y)).2 =
      tpair (evalWithLog O h x).1 y
    rw [dec_tpair]
  pmap_poly h hh := by
    obtain ⟨c, k, hb⟩ := hh
    have hpoly : PolyBounded (fun n => 2 * (c * (n + 1) ^ k) + 2 + n) :=
      polyBounded_add
        (polyBounded_add
          (polyBounded_mul (polyBounded_const 2) (polyBounded_powBound c k))
          (polyBounded_const 2))
        polyBounded_id
    obtain ⟨c', k', hF⟩ := hpoly
    refine ⟨c', k', fun w => Nat.le_trans ?_ (hF w.length)⟩
    show (tpair (evalWithLog O h (dec w).1).1 (dec w).2).length ≤
      2 * (c * (w.length + 1) ^ k) + 2 + w.length
    rw [tpair, List.length_append, dbl_length]
    simp only [List.length_cons]
    have h1 : ((evalWithLog O h (dec w).1).1).length ≤ c * (w.length + 1) ^ k :=
      Nat.le_trans (hb (dec w).1) (powBound_mono c k (dec_length w).1)
    have h2 := (dec_length w).2
    omega
  guard := OProg.guard
  guard_out c k e x y := by
    dsimp only [CostModel.out, oOutLenModel, evalWithLog]
    rw [dec_tpair]
    split <;> rfl
  guard_poly c k e he := by
    obtain ⟨ce, ke, hbe⟩ := he
    refine ⟨ce, ke, fun w => Nat.le_trans ?_ (hbe w)⟩
    dsimp only [CostModel.steps, oOutLenModel, evalWithLog]
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

/-- When a second end `y` of length `|x|` is supplied in `tpair x y`, `.querySameLen` issues
    exactly `1` oracle query (`[y]`) and accepts iff `O y = true`. -/
theorem querySameLen_single_query_on_supplied_second_end
    (O : Word → Bool) (x y : Word) (hlen : y.length = x.length) :
    (evalWithLog O .querySameLen (tpair x y)).2.2 = [y] ∧
    ((oOutLenModel O).out .querySameLen (tpair x y) = [true] ↔ O y = true) := by
  have hbeq : ((dec (tpair x y)).1.length == (dec (tpair x y)).2.length) = true := by
    rw [dec_tpair]
    exact beq_iff_eq.mpr hlen.symm
  refine ⟨?_, ?_⟩
  · dsimp only [evalWithLog]
    rw [if_pos hbeq, dec_tpair]
  · dsimp only [CostModel.out, oOutLenModel, evalWithLog]
    rw [if_pos hbeq, dec_tpair]
    cases O y <;> simp

/-- Under exact output-length charge, the existential-second-end language `searchLang O` lies in
    `NP (oOutLenModel O) tpair` for every oracle `O`. -/
theorem searchLang_in_NP_outLen (O : Word → Bool) :
    NP (oOutLenModel O) tpair (searchLang O) := by
  let V : Word → Prop := fun w => (dec w).1.length = (dec w).2.length ∧ O (dec w).2 = true
  have hV_inP : InP (oOutLenModel O) V := by
    refine ⟨.querySameLen, ⟨1, 0, fun w => ?_⟩, fun w => ?_⟩
    · dsimp only [CostModel.steps, oOutLenModel, evalWithLog]
      rw [Nat.pow_zero, Nat.one_mul]
      split
      · split <;> simp
      · simp
    · dsimp only [CostModel.out, oOutLenModel, evalWithLog, V]
      cases hlen : ((dec w).1.length == (dec w).2.length) with
      | false =>
        have hne : (dec w).1.length ≠ (dec w).2.length := fun h => by
          rw [beq_iff_eq.mpr h] at hlen
          exact Bool.noConfusion hlen
        simp [hne]
      | true =>
        have heq : (dec w).1.length = (dec w).2.length := beq_iff_eq.mp hlen
        cases O (dec w).2 <;> simp [heq]
  refine ⟨1, 1, V, hV_inP, fun x => ?_⟩
  constructor
  · rintro ⟨y, hyl, hyO⟩
    refine ⟨y, ?_, ?_⟩
    · rw [Nat.pow_one, Nat.one_mul]; omega
    · unfold V; rw [dec_tpair]; exact ⟨hyl.symm, hyO⟩
  · rintro ⟨y, _, hV⟩
    unfold V at hV
    rw [dec_tpair] at hV
    exact ⟨y, hV.1.symm, hV.2⟩

/-- Changing the run charge to output length leaves the diagonal failure intact when the second end
    `y` is erased: no `p : OProg` decides `searchLang diagOracle` in `oOutLenModel diagOracle`. -/
theorem no_oprog_decides_diag_outLen (p : OProg) :
    ¬ Decides (oOutLenModel diagOracle) p (searchLang diagOracle) :=
  no_oprog_decides_diag p

theorem searchLang_not_in_P_diag_outLen :
    ¬ InP (oOutLenModel diagOracle) (searchLang diagOracle) := by
  rintro ⟨p, _, hdec⟩
  exact no_oprog_decides_diag_outLen p hdec

theorem diag_outLen_not_PEqualsNP :
    ¬ PEqualsNP (oOutLenModel diagOracle) tpair := by
  intro hpeq
  exact searchLang_not_in_P_diag_outLen
    (hpeq (searchLang diagOracle) (searchLang_in_NP_outLen diagOracle))

/-- **Admitted Grammar vs Run Charge Separation Theorem:**
    `fnModel` (`Word → Word`) and `oOutLenModel diagOracle` (`OProg` with `diagOracle`) share the
    exact same output-length charge on every run (`SameRunChargeAsOutputLength`) and the exact same
    pairing `tpair`, and both satisfy `CostModel`, `PairLen`, `Projection`, and `PairTransport`;
    yet `PEqualsNP` holds in `fnModel` (where `InP` and `NP` both coincide with
    `Nonempty (DecidablePred L)`) and fails in `oOutLenModel diagOracle` (where
    `searchLang diagOracle` lies in `NP` and outside `P`). -/
theorem grammar_vs_output_length_charge_separation :
    (Nonempty (PairLen tpair) ∧
     Nonempty (Projection fnModel tpair) ∧
     Nonempty (PairTransport fnModel tpair) ∧
     SameRunChargeAsOutputLength fnModel ∧
     PEqualsNP fnModel tpair ∧
     (∀ L : Word → Prop,
       (InP fnModel L ↔ Nonempty (DecidablePred L)) ∧
       (NP fnModel tpair L ↔ Nonempty (DecidablePred L)))) ∧
    (Nonempty (PairLen tpair) ∧
     Nonempty (Projection (oOutLenModel diagOracle) tpair) ∧
     Nonempty (PairTransport (oOutLenModel diagOracle) tpair) ∧
     SameRunChargeAsOutputLength (oOutLenModel diagOracle) ∧
     NP (oOutLenModel diagOracle) tpair (searchLang diagOracle) ∧
     ¬ InP (oOutLenModel diagOracle) (searchLang diagOracle) ∧
     ¬ PEqualsNP (oOutLenModel diagOracle) tpair) :=
  ⟨⟨⟨fnPairLen⟩, ⟨fnProjection⟩, ⟨fnTransport⟩, fnModel_charge_eq_output_length,
    fnModel_PEqualsNP, fun L => ⟨fnModel_inP_iff_decidablePred L, fnModel_np_iff_decidablePred L⟩⟩,
   ⟨⟨fnPairLen⟩, ⟨oOutLenProjection diagOracle⟩, ⟨oOutLenPairTransport diagOracle⟩,
    oOutLenModel_charge_eq_output_length diagOracle,
    searchLang_in_NP_outLen diagOracle,
    searchLang_not_in_P_diag_outLen,
    diag_outLen_not_PEqualsNP⟩⟩

/-! ## Part 4. Smallest Shared-First-End / Fano Gambit Two-Target Theorem (`[]` — zero axioms) -/

/-- Smallest shared-first-end presentation package: two distinct actual occurrences `o0`, `o1`
    sharing the same first end (`fst o0 = fst o1`) with record-exchange symmetry `swap` fixing
    everything visible at the first end (`fst ∘ swap = fst`) and exchanging `o0` and `o1`. -/
structure SmallestSharedFirstEnd where
  Occ : Type
  X : Type
  fst : Occ → X
  o0 : Occ
  o1 : Occ
  distinct : o0 ≠ o1
  shared : fst o0 = fst o1
  two_occ : ∀ o : Occ, o = o0 ∨ o = o1
  first_end_witnessed : ∀ x : X, ∃ o : Occ, fst o = x
  swap : Occ → Occ
  fst_swap : ∀ o : Occ, fst (swap o) = fst o
  swap_o0 : swap o0 = o1
  swap_o1 : swap o1 = o0

/-- Deterministic section of `fst`: selects an occurrence above every visible first end `x`. -/
def IsSection {Occ X : Type} (fst : Occ → X) (s : X → Occ) : Prop :=
  ∀ x : X, fst (s x) = x

/-- Section `s` respects `swap` when presenting a swapped occurrence yields the swapped selected
    record (`s (fst (swap o)) = swap (s (fst o))`). -/
def RespectsSwap {Occ X : Type} (fst : Occ → X) (swap : Occ → Occ) (s : X → Occ) : Prop :=
  ∀ o : Occ, s (fst (swap o)) = swap (s (fst o))

/-- Pointwise invariance of `s` under `swap` across all visible first ends (`swap (s x) = s x`). -/
def FixesSectionOnBase {Occ X : Type} (swap : Occ → Occ) (s : X → Occ) : Prop :=
  ∀ x : X, swap (s x) = s x

/-- Target 1 (`[]` — zero axioms): a section exists on `SmallestSharedFirstEnd` (recognizing that a
    lift exists above every witnessed first end). -/
theorem section_exists_on_shared_first_end (P : SmallestSharedFirstEnd) :
    ∃ s : P.X → P.Occ, IsSection P.fst s := by
  refine ⟨fun _ => P.o0, fun x => ?_⟩
  cases P.first_end_witnessed x with
  | intro o ho =>
    cases P.two_occ o with
    | inl h0 => exact Eq.trans (congrArg P.fst h0.symm) ho
    | inr h1 => exact Eq.trans P.shared (Eq.trans (congrArg P.fst h1.symm) ho)

/-- General fibre obstruction (`[]` — zero axioms): on *any* carrier `Occ` and first-end projection
    `fst : Occ → X` having a two-occurrence fibre `{o0, o1}` exchanged by `swap` with
    `fst (swap o0) = fst o0`, no deterministic section respects `swap`. -/
theorem no_section_on_two_fibre_respects_swap
    {Occ X : Type} (fst : Occ → X) (swap : Occ → Occ) (o0 o1 : Occ)
    (h_distinct : o0 ≠ o1)
    (h_fibre : ∀ o : Occ, fst o = fst o0 → o = o0 ∨ o = o1)
    (h_vis0 : fst (swap o0) = fst o0)
    (h_swap0 : swap o0 = o1)
    (h_swap1 : swap o1 = o0) :
    ¬ ∃ s : X → Occ, IsSection fst s ∧ RespectsSwap fst swap s := by
  intro h
  rcases h with ⟨s, hs, hresp⟩
  have hfix : s (fst o0) = swap (s (fst o0)) :=
    Eq.trans (congrArg s h_vis0.symm) (hresp o0)
  cases h_fibre (s (fst o0)) (hs (fst o0)) with
  | inl h0 =>
    have h01 : o0 = o1 :=
      Eq.trans h0.symm (Eq.trans hfix (Eq.trans (congrArg swap h0) h_swap0))
    exact h_distinct h01
  | inr h1 =>
    have h10 : o1 = o0 :=
      Eq.trans h1.symm (Eq.trans hfix (Eq.trans (congrArg swap h1) h_swap1))
    exact h_distinct h10.symm

/-- Target 2 (`[]` — zero axioms): on `SmallestSharedFirstEnd`, no deterministic section respects
    `swap`. -/
theorem no_section_respects_swap (P : SmallestSharedFirstEnd) :
    ¬ ∃ s : P.X → P.Occ, IsSection P.fst s ∧ RespectsSwap P.fst P.swap s :=
  no_section_on_two_fibre_respects_swap P.fst P.swap P.o0 P.o1 P.distinct
    (fun o _ => P.two_occ o) (P.fst_swap P.o0) P.swap_o0 P.swap_o1

/-- Target 2 pointwise form (`[]` — zero axioms): on `SmallestSharedFirstEnd`, no deterministic
    section satisfies `∀ x, swap (s x) = s x`. -/
theorem no_section_fixed_by_swap (P : SmallestSharedFirstEnd) :
    ¬ ∃ s : P.X → P.Occ, IsSection P.fst s ∧ FixesSectionOnBase P.swap s := by
  intro h
  rcases h with ⟨s, hs, hfix⟩
  exact no_section_respects_swap P
    ⟨s, hs, fun o => Eq.trans (congrArg s (P.fst_swap o)) (hfix (P.fst o)).symm⟩

/-- **Smallest Shared-First-End / Fano Gambit Two-Target Theorem (`[]` — zero axioms):**
    On two witnessed occurrences sharing the same first end under record-exchange symmetry `swap`,
    a section exists (`∃ s, IsSection P.fst s`), yet no deterministic section respects `swap`
    (either on occurrences or pointwise on first ends). -/
theorem shared_first_end_two_targets (P : SmallestSharedFirstEnd) :
    (∃ s : P.X → P.Occ, IsSection P.fst s) ∧
    (¬ ∃ s : P.X → P.Occ, IsSection P.fst s ∧ RespectsSwap P.fst P.swap s) ∧
    (¬ ∃ s : P.X → P.Occ, IsSection P.fst s ∧ FixesSectionOnBase P.swap s) :=
  ⟨section_exists_on_shared_first_end P,
   no_section_respects_swap P,
   no_section_fixed_by_swap P⟩

/-- Forgotten-base minimal witness (`Occ = Bool`, `X = Unit`, `swap = Bool.not`) realizing
    `SmallestSharedFirstEnd`: here the base `X = Unit` carries the trivial action, corresponding to
    choosing between the two witness bits `w ∈ {false, true}` of `(false, true, true)` or choosing a
    pole over an unnamed quotient `Unit` (distinct from the actual boundary projection onto
    `{000, 111}`, formalized below in `fano_boundary_projection_equivariant_sections`). -/
def minimalBoolSharedFirstEnd : SmallestSharedFirstEnd where
  Occ := Bool
  X := Unit
  fst := fun _ => ()
  o0 := false
  o1 := true
  distinct := fun h => Bool.noConfusion h
  shared := rfl
  two_occ := fun b =>
    match b with
    | false => Or.inl rfl
    | true => Or.inr rfl
  first_end_witnessed := fun u =>
    match u with
    | () => ⟨false, rfl⟩
  swap := Bool.not
  fst_swap := fun _ => rfl
  swap_o0 := rfl
  swap_o1 := rfl

/-- Concrete forgotten-base two-witness realization (`[]` — zero axioms): both witness bits
    `false` and `true` mark valid differences on `(false, true, true)` (`Marked`), both antipodal
    boundary poles `false` and `true` satisfy the six-report punctured Fano patch (`six`), and on
    the forgotten-base projection `Bool → Unit` ordinary selection succeeds while swap-equivariant
    selection is impossible. -/
theorem fano_two_witness_shared_first_end :
    Marked id ⟨false, true, true⟩ false ∧
    Marked id ⟨false, true, true⟩ true ∧
    six false false false true true true true = true ∧
    six true true true false false false false = true ∧
    ((∃ s : Unit → Bool, IsSection (fun _ => ()) s) ∧
     (¬ ∃ s : Unit → Bool, IsSection (fun _ => ()) s ∧ RespectsSwap (fun _ => ()) Bool.not s)) :=
  ⟨fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h,
   six_realizes_agreement false,
   six_realizes_agreement true,
   ⟨(shared_first_end_two_targets minimalBoolSharedFirstEnd).1,
    (shared_first_end_two_targets minimalBoolSharedFirstEnd).2.1⟩⟩

/-! ## Part 4. Three Symmetry Targets & Actual Punctured-Fano Boundary Equivariance -/

/-- Target 1 (Decision): deciding whether the fibre over `b : Base` is nonempty. -/
def FibreDecision {Occ Base : Type} (proj : Occ → Base) (dec : Base → Bool) : Prop :=
  ∀ b : Base, dec b = true ↔ ∃ o : Occ, proj o = b

/-- Target 3 (Equivariant Selection, with BOTH total-space action `actOcc` and base action `actBase`
    explicitly named): `s` is a section (`proj (s b) = b`) satisfying `s (actBase b) = actOcc (s b)`. -/
def IsEquivariantSection {Occ Base : Type}
    (proj : Occ → Base) (actOcc : Occ → Occ) (actBase : Base → Base) (s : Base → Occ) : Prop :=
  IsSection proj s ∧ ∀ b : Base, s (actBase b) = actOcc (s b)

/-- Seven-tuple carrier for full punctured-Fano assignments `(a, b, c, u, v, w, z)`. -/
abbrev FanoTuple7 := Bool × Bool × Bool × Bool × Bool × Bool × Bool

def fanoTupleHolds (t : FanoTuple7) : Bool :=
  match t with
  | (a, b, c, u, v, w, z) => six a b c u v w z

def flipFanoTuple7 : FanoTuple7 → FanoTuple7
  | (a, b, c, u, v, w, z) => (!a, !b, !c, !u, !v, !w, !z)

def allFanoTuples7 : List FanoTuple7 :=
  let bs : List Bool := [false, true]
  bs.flatMap fun a => bs.flatMap fun b => bs.flatMap fun c =>
  bs.flatMap fun u => bs.flatMap fun v => bs.flatMap fun w =>
  bs.map fun z => (a, b, c, u, v, w, z)

def legalFanoTuples7 : List FanoTuple7 :=
  allFanoTuples7.filter fanoTupleHolds

def fanoFibre000 : List FanoTuple7 :=
  legalFanoTuples7.filter fun t => !(t.1)

def fanoFibre111 : List FanoTuple7 :=
  legalFanoTuples7.filter fun t => t.1

/-- All `5 × 5 = 25` ordinary sections `(s_000, s_111)` of the actual punctured-Fano boundary
    projection `legalFanoTuples7 → {000, 111}`. -/
def allFanoBoundarySections : List (FanoTuple7 × FanoTuple7) :=
  fanoFibre000.flatMap fun t0 => fanoFibre111.map fun t1 => (t0, t1)

/-- Equivariant sections under `(actOcc = flipFanoTuple7, actBase = Bool.not)`: choosing `t0` over
    `000` forces `t1 = flipFanoTuple7 t0` over `111`. -/
def equivariantFanoBoundarySections : List (FanoTuple7 × FanoTuple7) :=
  allFanoBoundarySections.filter fun pair => decide (pair.2 = flipFanoTuple7 pair.1)

/-- **Actual Punctured-Fano Boundary Projection vs Forgotten-Base Symmetry (`0` axioms `[]`):**
    On the actual boundary projection from the `10` legal colorings of `fanoPatch` onto the legal
    boundary `{000, 111}` (where global pole flip `flipFanoTuple7` exchanges the two boundary states
    `000 ↔ 111` rather than acting trivially on `Unit`):
    1. **Zero** complete legal colorings are fixed by global flip (`0` fixed points).
    2. **`25`** ordinary sections exist (`5` lifts over `000` × `5` lifts over `111`).
    3. **`5`** global-flip-equivariant sections exist (`s(111) = ¬ s(000)`), witnessed explicitly in
       `IsEquivariantSection` as well as exhaustively enumerated.
    Thus absence of fixed full colorings does NOT imply absence of equivariant sections when the
    base action exchanges `000` and `111`. -/
theorem fano_boundary_projection_equivariant_sections :
    legalFanoTuples7.length = 10 ∧
    (legalFanoTuples7.filter fun t => decide (flipFanoTuple7 t = t)).length = 0 ∧
    allFanoBoundarySections.length = 25 ∧
    equivariantFanoBoundarySections.length = 5 ∧
    ∃ s : Bool → FanoTuple7,
      (∀ pole : Bool, fanoTupleHolds (s pole) = true) ∧
      IsEquivariantSection (fun t : FanoTuple7 => t.1) flipFanoTuple7 Bool.not s := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨fun pole => (pole, pole, pole, !pole, !pole, !pole, !pole), ?_, ?_⟩
  · intro pole; cases pole <;> decide
  · refine ⟨fun pole => rfl, fun pole => ?_⟩
    cases pole <;> rfl

#print axioms accepted_pair_settles_first_end
#print axioms eraseRelSecondEnd_in_NP
#print axioms pequalsnp_iff_second_end_erasure
#print axioms pequalsnp_iff_paired_second_end_erasure
#print axioms fnModel_charge_eq_output_length
#print axioms fnModel_inP_iff_decidablePred
#print axioms fnModel_np_iff_decidablePred
#print axioms fnModel_retains_distinct_occurrences_and_opposite_verdicts
#print axioms oOutLenModel_charge_eq_output_length
#print axioms querySameLen_single_query_on_supplied_second_end
#print axioms searchLang_in_NP_outLen
#print axioms no_oprog_decides_diag_outLen
#print axioms searchLang_not_in_P_diag_outLen
#print axioms diag_outLen_not_PEqualsNP
#print axioms grammar_vs_output_length_charge_separation
#print axioms section_exists_on_shared_first_end
#print axioms no_section_on_two_fibre_respects_swap
#print axioms no_section_respects_swap
#print axioms no_section_fixed_by_swap
#print axioms shared_first_end_two_targets
#print axioms fano_two_witness_shared_first_end
#print axioms fano_boundary_projection_equivariant_sections

end OmegaCodex.Computation.WitnessedOccurrenceCost
