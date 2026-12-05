/-
  WGOC packet — Setting W5: finite convergence, and Setting W6: the
  faithfulness boundary.

  Packet: WGOC-20260730. Frozen statements:
  research/proof_packets/wgoc_witness_observer_convergence/001_frozen_formal_statements.md

  Contents (frozen labels):
    W5a  `strict_chain_bound`            — n + k₀ ≤ |X| for a chain of n
                                           strict refinements from a seed with
                                           k₀ classes (the brief's |X| − k₀,
                                           stated subtraction-free).
    W5b  `Chain3.*`                      — the bound is ATTAINED (|X| = 3,
                                           k₀ = 1, 2 strict steps).
    W6a  `bI_eq_diagonal_iff`            — B_I = Δ_X ⟺ joint separation.
    W6b  `qI_injective_iff`              — the generated observer is faithful
                                           exactly on that condition.
    W6c  `empty_probes_collapse`,
         `const_probes_collapse`         — degenerate boundary instances.

  Counting engine: PCC-20260730 Setting D (`reps`, `reps_length_le`,
  `reps_length_lt_of_proper`, `PairwiseNe`), imported and cited, NOT
  re-proved. W5a is the chain iteration of PCC's single-step strict growth
  lemma; the estate owner of the refinement-chain problem itself is the WD-2
  ledger (`000_wd002_history_escape.lean`), whose rows this packet does not
  modify.

  W5c (termination at Q_I under fair admission) is NOT a separate Lean
  declaration: it is the conjunction of W4f (`updateFold_complete_eq_bI`),
  W4g (`witnessUpdate_bI_fixed`) and W5a below, recorded as prose in the
  paper proof and typed PROVED-PROSE (composition) in the claim ledger.

  AuthorityEffect: None. A convergence bound is a diagnostic budget, not a
  license; reaching a fixed point authorizes nothing.
-/
import «004_wgoc_update»
import «004_pcc_finite_refine»

namespace WGOC

open PCC

universe u v w uI

variable {C : Type u} {X : Type v} {I : Type uI} {O : I → Type w}

/-! ## W5a — the strict-refinement chain bound -/

/-- **W5a.** Let `E : Nat → X → X → Prop` be a chain of equivalences over a
complete listing `xs`, descending (`E (j+1) ⊆ E j`) and STRICT at every step
below `n` (each step drops at least one pair). Then

  `n + (reps (E 0) xs).length ≤ xs.length`.

Reading with `k₀ := (reps (E 0) xs).length` the initial class count and
`xs.length = |X|` for a duplicate-free complete listing: there can be at most
`|X| − k₀` strict refinements. Stated subtraction-free so it carries no
truncated-subtraction artifact at the boundary.

Engine: each strict step adds at least one representative
(PCC `reps_length_lt_of_proper`), and representatives never outnumber the
listing (PCC `reps_length_le`). -/
theorem reps_grow (E : Nat → X → X → Prop)
    [inst : ∀ j, DecidableRel (E j)]
    (hEq : ∀ j, Equivalence (E j))
    (xs : List X) (hxs : ∀ x, x ∈ xs) :
    ∀ n : Nat,
      (∀ j, j < n → Sub (E (j + 1)) (E j)) →
      (∀ j, j < n → ∃ a b, E j a b ∧ ¬ E (j + 1) a b) →
      n + (reps (E 0) xs).length ≤ (reps (E n) xs).length := by
  intro n
  induction n with
  | zero =>
    intro _ _
    omega
  | succ m ih =>
    intro hsub hstrict
    have ihm := ih (fun j hj => hsub j (Nat.lt_succ_of_lt hj))
      (fun j hj => hstrict j (Nat.lt_succ_of_lt hj))
    have hstep : (reps (E m) xs).length < (reps (E (m + 1)) xs).length := by
      match hstrict m (Nat.lt_succ_self m) with
      | ⟨a, b, hab, hnab⟩ =>
        exact reps_length_lt_of_proper (E m) (E (m + 1)) (hEq m) (hEq (m + 1))
          (hsub m (Nat.lt_succ_self m)) xs hxs hab hnab
    omega

/-- **W5a.** The chain bound: `n` strict refinements from a seed with `k₀`
classes require `n + k₀ ≤ length xs`. Immediate from `reps_grow` (each strict
step adds a representative) and PCC's `reps_length_le` (representatives never
outnumber the listing).

READ THE RIGHT-HAND SIDE CAREFULLY. The bound is against `xs.length`, NOT
against a cardinality of `X`, and **no duplicate-freeness of `xs` is assumed**.
For a listing with repeats the statement is still true but weaker than the
`|X|` form (e.g. `xs = [0,1,2,0,1,2]` is a legal complete listing of `Fin 3`
and only yields `n + k₀ ≤ 6`). The brief's `n + k₀ ≤ |X|` is recovered exactly
when `xs` is duplicate-free, in which case `xs.length` IS the cardinality of
`X` — well-defined by `complete_nodup_length_unique` below. -/
theorem strict_chain_bound (E : Nat → X → X → Prop)
    [inst : ∀ j, DecidableRel (E j)]
    (hEq : ∀ j, Equivalence (E j))
    (xs : List X) (hxs : ∀ x, x ∈ xs)
    (n : Nat)
    (hsub : ∀ j, j < n → Sub (E (j + 1)) (E j))
    (hstrict : ∀ j, j < n → ∃ a b, E j a b ∧ ¬ E (j + 1) a b) :
    n + (reps (E 0) xs).length ≤ xs.length :=
  Nat.le_trans (reps_grow E hEq xs hxs n hsub hstrict)
    (reps_length_le (E n) xs)

/-- **W5a (cardinality is well-defined).** Any two duplicate-free complete
listings of `X` have the same length. This is what licenses reading
`xs.length` as `|X|` in the brief's form of the bound: the number is a
property of `X`, not of the chosen listing. Proved by PCC's counting kernel
`length_le_of_inj_on` applied in both directions with the identity map. -/
theorem complete_nodup_length_unique (xs ys : List X)
    (hxs : ∀ x : X, x ∈ xs) (hys : ∀ x : X, x ∈ ys)
    (hxsNd : PairwiseNe xs) (hysNd : PairwiseNe ys) :
    xs.length = ys.length := by
  letI : DecidableEq X := fun a b => Classical.propDecidable _
  have h₁ : xs.length ≤ ys.length :=
    length_le_of_inj_on (fun x => x) xs ys hxsNd (fun a _ => hys a)
      (fun _ _ _ _ h => h)
  have h₂ : ys.length ≤ xs.length :=
    length_le_of_inj_on (fun x => x) ys xs hysNd (fun a _ => hxs a)
      (fun _ _ _ _ h => h)
  omega

/-- **W5a (`k₀` really is the class count).** Over a complete listing, the
representative transversal of an equivalence covers every state and contains
no two related states — so `(reps S xs).length` is the number of `S`-classes,
which is how `k₀` is read in the paper. Two-line assembly of PCC's
`reps_covers` and `reps_related_eq`; recorded because the paper's gloss of
`k₀` otherwise rests on an unmechanized step. -/
theorem reps_transversal_exact (S : X → X → Prop) [DecidableRel S]
    (hS : Equivalence S) (xs : List X) (hxs : ∀ x : X, x ∈ xs) :
    (∀ x : X, ∃ t, t ∈ reps S xs ∧ S x t) ∧
      (∀ a b, a ∈ reps S xs → b ∈ reps S xs → S a b → a = b) :=
  ⟨fun x =>
     match reps_covers S hS.refl xs x (hxs x) with
     | ⟨t, ht, hst⟩ => ⟨t, ht, hst⟩,
   reps_related_eq S (fun h => hS.symm h) xs⟩

/-- The total relation has exactly one class on an inhabited carrier — so the
fair-admission run of Setting W5c, which folds from `topRel` (W4f), starts at
`k₀ = 1` and its budget is `n ≤ |X| − 1`. (On an empty carrier `reps` returns
`[]` and the bound is vacuous, since strictness demands a pair of states.) -/
theorem topRel_reps_length [inst : DecidableRel (topRel : X → X → Prop)]
    (xs : List X) (hxs : ∀ x : X, x ∈ xs) (x₀ : X) :
    (reps (topRel : X → X → Prop) xs).length = 1 := by
  letI : DecidableEq X := fun a b => Classical.propDecidable _
  -- at most one: every two representatives are `topRel`-related, hence equal
  have hle : (reps (topRel : X → X → Prop) xs).length ≤ [x₀].length :=
    length_le_of_inj_on (fun _ => x₀) (reps (topRel : X → X → Prop) xs) [x₀]
      (reps_pairwiseNe (topRel : X → X → Prop) (fun _ => True.intro) xs)
      (fun _ _ => List.mem_cons_self ..)
      (fun a ha b hb _ =>
        reps_related_eq (topRel : X → X → Prop) (fun _ => True.intro) xs
          a b ha hb True.intro)
  -- at least one: the transversal covers `x₀`
  have hpos : 0 < (reps (topRel : X → X → Prop) xs).length :=
    match reps_covers (topRel : X → X → Prop) (fun _ => True.intro) xs x₀
        (hxs x₀) with
    | ⟨_, ht, _⟩ => length_pos_of_mem ht
  simp only [List.length_cons, List.length_nil] at hle
  omega

/-! ## W5b — the bound is attained -/

namespace Chain3

/-- Level maps: everything collapsed, then "am I state 0?", then full
identity. The chain is their kernels, so decidability and the equivalence
laws come from PCC's `kerF` layer rather than from ad-hoc instances. -/
def f0 : Fin 3 → Unit := fun _ => ()

def f1 : Fin 3 → Bool := fun a => decide (a.val = 0)

def f2 : Fin 3 → Fin 3 := fun a => a

/-- A 3-state carrier with a chain that starts from ONE class (`k₀ = 1`) and
performs exactly `|X| − k₀ = 2` strict refinements, ending at equality. -/
def E : Nat → Fin 3 → Fin 3 → Prop
  | 0 => kerF f0
  | 1 => kerF f1
  | _ => kerF f2

instance : ∀ j, DecidableRel (E j)
  | 0 => fun a b => inferInstanceAs (Decidable (f0 a = f0 b))
  | 1 => fun a b => inferInstanceAs (Decidable (f1 a = f1 b))
  | _ + 2 => fun a b => inferInstanceAs (Decidable (f2 a = f2 b))

theorem E_equivalence : ∀ j, Equivalence (E j)
  | 0 => kerF_equivalence f0
  | 1 => kerF_equivalence f1
  | _ + 2 => kerF_equivalence f2

def xs : List (Fin 3) := [0, 1, 2]

theorem xs_complete : ∀ x : Fin 3, x ∈ xs := by decide

/-- The seed has exactly one class: `k₀ = 1`. -/
theorem k0_eq_one : (reps (E 0) xs).length = 1 := by decide

theorem descending : ∀ j, j < 2 → Sub (E (j + 1)) (E j)
  | 0, _ => fun _ _ _ => rfl
  | 1, _ => fun _ _ h => congrArg f1 h
  | _ + 2, h => absurd h (by omega)

theorem strict : ∀ j, j < 2 → ∃ a b, E j a b ∧ ¬ E (j + 1) a b
  | 0, _ => ⟨0, 1, by decide, by decide⟩
  | 1, _ => ⟨1, 2, by decide, by decide⟩
  | _ + 2, h => absurd h (by omega)

/-- **W5b.** The chain performs 2 strict steps with `k₀ = 1` on `|X| = 3`:
`n + k₀ = 3 = |X|`, so the W5a bound is ATTAINED — `|X| − k₀` is sharp at
this mechanized instance. -/
theorem bound_attained :
    2 + (reps (E 0) xs).length ≤ xs.length ∧
      2 + (reps (E 0) xs).length = xs.length :=
  ⟨strict_chain_bound E E_equivalence xs xs_complete 2 descending strict,
   by decide⟩

/-- The chain has genuinely terminated at equality: no third strict step is
available. -/
theorem no_further_refinement : ∀ a b : Fin 3, E 2 a b → a = b := by
  decide

end Chain3

/-! ## W6 — the faithfulness boundary -/

/-- The admitted probes jointly separate states when every pair of distinct
states is told apart by SOME admitted probe in SOME admitted context. -/
def JointlySeparating (M : MAction C X) (d : (i : I) → X → O i) : Prop :=
  ∀ x y : X, x ≠ y → ∃ (i : I) (c : C), d i (M.act c x) ≠ d i (M.act c y)

/-- **W6a.** `B_I = Δ_X` exactly when the contextual probes jointly separate
states. (`Δ_X ⊆ B_I` is free from reflexivity; the content is the converse.) -/
theorem bI_eq_diagonal_iff (M : MAction C X) (d : (i : I) → X → O i) :
    RelEq (bI M d) (fun x y => x = y) ↔ JointlySeparating M d := by
  constructor
  · intro hEq x y hne
    have hnb : ¬ bI M d x y := fun h => hne ((hEq x y).mp h)
    match Classical.byContradiction
      (fun hc : ¬ ∃ (i : I) (c : C), d i (M.act c x) ≠ d i (M.act c y) =>
        hnb (fun i c => Classical.byContradiction
          (fun hne' => hc ⟨i, c, hne'⟩))) with
    | ⟨i, c, hic⟩ => exact ⟨i, c, hic⟩
  · intro hsep x y
    constructor
    · intro h
      apply Classical.byContradiction
      intro hne
      match hsep x y hne with
      | ⟨i, c, hic⟩ => exact hic (h i c)
    · intro h
      rw [h]
      exact fun _ _ => rfl

/-- **W6b.** The generated observer is faithful — its class map is injective,
so no two distinct states are conflated — exactly when the admitted contextual
probes jointly separate states. -/
theorem qI_injective_iff (M : MAction C X) (d : (i : I) → X → O i) :
    (∀ x y : X, qI M d x = qI M d y → x = y) ↔ JointlySeparating M d := by
  constructor
  · intro hinj
    refine (bI_eq_diagonal_iff M d).mp (fun x y => ⟨fun h => ?_, fun h => ?_⟩)
    · exact hinj x y ((qI_eq_iff M d x y).mpr h)
    · rw [h]
      exact fun _ _ => rfl
  · intro hsep x y hq
    exact ((bI_eq_diagonal_iff M d).mpr hsep x y).mp ((qI_eq_iff M d x y).mp hq)

/-- **W6c (i).** With NO admitted probes the observer collapses: `B_I` is
total, so every pair of states shares one observer state. No admitted
difference, no observer structure — the W6 counterpart of PCC's no-genesis
boundary A6 and its CE1 collapse. -/
theorem empty_probes_collapse (M : MAction C X) (d : (i : I) → X → O i)
    (hI : I → False) (x y : X) : bI M d x y :=
  fun i _ => (hI i).elim

theorem empty_probes_qI_collapse (M : MAction C X) (d : (i : I) → X → O i)
    (hI : I → False) (x y : X) : qI M d x = qI M d y :=
  (qI_eq_iff M d x y).mpr (empty_probes_collapse M d hI x y)

/-- **W6c (i), frozen wording).** With no admitted probes the observer is a
SUBSINGLETON — the statement the frozen file actually makes. Obtained from
`empty_probes_qI_collapse` by quotient induction (equivalently, by
surjectivity of `qI`); recorded because collapse of the class map on carrier
states is formally weaker than subsingleton-ness of the quotient type. -/
theorem empty_probes_subsingleton (M : MAction C X) (d : (i : I) → X → O i)
    (hI : I → False) : ∀ q q' : QI M d, q = q' := by
  intro q q'
  refine Quotient.inductionOn₂ q q' (fun x y => ?_)
  exact empty_probes_qI_collapse M d hI x y


/-- **W6c (ii).** Probes that report the same outcome everywhere collapse the
observer just as completely, on any carrier and under any dynamics: what
matters is that admitted probes DIFFER somewhere, not that they exist. -/
theorem const_probes_collapse (M : MAction C X) (d : (i : I) → X → O i)
    (hconst : ∀ (i : I) (u v : X), d i u = d i v) (x y : X) :
    qI M d x = qI M d y :=
  (qI_eq_iff M d x y).mpr (fun i _ => hconst i _ _)

/-- **W6c (ii), frozen wording).** Constant probes make the observer a
SUBSINGLETON, matching the frozen text (the class-map collapse above is
formally weaker than subsingleton-ness of the quotient type). -/
theorem const_probes_subsingleton (M : MAction C X) (d : (i : I) → X → O i)
    (hconst : ∀ (i : I) (u v : X), d i u = d i v) :
    ∀ q q' : QI M d, q = q' := by
  intro q q'
  refine Quotient.inductionOn₂ q q' (fun x y => ?_)
  exact const_probes_collapse M d hconst x y

/-- Faithfulness fails on any carrier with two distinct states whose entire
contextual signature agrees — the exact negation boundary of W6b. -/
theorem not_faithful_of_unseparated (M : MAction C X)
    (d : (i : I) → X → O i) {x y : X} (hne : x ≠ y) (h : bI M d x y) :
    ¬ (∀ u v : X, qI M d u = qI M d v → u = v) :=
  fun hinj => hne (hinj x y ((qI_eq_iff M d x y).mpr h))

end WGOC
