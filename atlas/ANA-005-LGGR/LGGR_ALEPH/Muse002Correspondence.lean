/-!
# MUSE-002 correspondence lemmas — NOT a canonical owner

AuthorityEffect: None. Init only; no Mathlib.

Purpose: check, in isolation, three correspondences from the PR #1264
review against the *shape* of fetched Aleph declarations
(`Aleph.Obstruction.RelWitness`, `empty_source_no_pair`,
`empty_source_no_factors` in `0.0.0.0.3.Obstruction.lean`, fetched
2026-12-11). Definitions are restated locally because the fetched modules
import unfetched predecessors; this file must not be integrated as a
parallel owner. Canonical owners remain in Aleph.

Toolchain fence: repo pins Lean 4.33.0 (`fm/lean/lean-toolchain`);
checked locally with 4.35.0 standalone.
-/

namespace Muse002Correspondence

variable {X R Q : Type}

/-- Restated shape of `Aleph.Obstruction.RelWitness`: report relation and
demand relation supplied independently. -/
def RelWitness (rr : R → R → Prop) (rq : Q → Q → Prop)
    (π : X → R) (N : X → Q) : X → X → Prop :=
  fun a b => rr (π a) (π b) ∧ ¬ rq (N a) (N b)

/-- Criterion-indexed instantiation: with comparison values `C_R, C_Q` and
sameness predicates `S_R : A → V_R → Prop`, `S_Q : B → V_Q → Prop`, the
criterion-relative obstruction is a `RelWitness` instance. No metric,
topology, reflexivity, symmetry, transitivity, or numerical criterion is
assumed; criteria `α, β` need not coincide. -/
theorem criterion_obstruction_is_relWitness
    {A B V_R V_Q : Type}
    (C_R : R → R → V_R) (C_Q : Q → Q → V_Q)
    (S_R : A → V_R → Prop) (S_Q : B → V_Q → Prop)
    (α : A) (β : B) (π : X → R) (N : X → Q) (a b : X) :
    RelWitness (fun r s => S_R α (C_R r s)) (fun q t => S_Q β (C_Q q t)) π N a b
      ↔ (S_R α (C_R (π a) (π b)) ∧ ¬ S_Q β (C_Q (N a) (N b))) :=
  Iff.rfl

/-- Decoder obstruction at criterion level, mirroring
`relWitness_blocks_decoder`: a decoder respecting the report criterion
cannot recover a demand failing the demand criterion. -/
theorem criterion_blocks_decoder
    {rr : R → R → Prop} {rq : Q → Q → Prop} {π : X → R} {N : X → Q}
    {a b : X} (h : RelWitness rr rq π N a b)
    (decode : R → Q)
    (respects : ∀ r s, rr r s → rq (decode r) (decode s)) :
    ¬ ∀ x, decode (π x) = N x := by
  intro recovers
  apply h.2
  rw [← recovers a, ← recovers b]
  exact respects _ _ h.1

/-- Negative control (review P1): nonzero evaluator defect does not imply
nonfactorization. Singleton carrier, local verdicts (1,1), global 0,
defect −1, constant decoder succeeds. -/
theorem singleton_defect_factors :
    (0 : Int) - 1 * 1 = -1 ∧
    ∃ f : Int → Int, ∀ _x : Unit, f 1 = 0 :=
  ⟨rfl, ⟨fun _ => 0, fun _ => rfl⟩⟩

/-- Empty source (review P1): no obstructing pair, and no decoder
`Unit → Empty`; choice cannot manufacture one. Restated shape of
`empty_source_no_pair` / `empty_source_no_factors`. -/
theorem empty_source_no_pair :
    ¬ ∃ a b : Empty, a = b ∧ a ≠ b :=
  fun ⟨a, _⟩ => a.elim

theorem empty_source_no_decoder : ¬ ∃ _f : Unit → Empty, True :=
  fun ⟨f, _⟩ => (f ()).elim

/-- Finite-prefix sameness, abstract shape of DER-14703: a family of
criteria `Same N` with witnesses at every finite level and no exact
witness is consistent; no distance or epsilon is involved. Stated as the
correspondence shape only — the dyadic instance is owned by
`1.2.0.0.17.DyadicThreadTopologyPrices`
(`thirdThread_prefix_indistinguishable`,
`not_isIntegerThread_thirdThread`), not rebuilt here. -/
theorem finite_criteria_without_exact_witness :
    ∃ (T : Type) (Same : Nat → T → T → Prop) (exact : T → T → Prop)
      (adm : T → Prop) (u : T),
      (∀ N, ∃ t, adm t ∧ Same N t u) ∧ ¬ ∃ t, adm t ∧ exact t u := by
  refine ⟨Nat, fun N t _ => t = N, fun t _ => False, fun _ => True, 0, ?_, ?_⟩
  · intro N; exact ⟨N, trivial, rfl⟩
  · rintro ⟨_, _, h⟩; exact h

end Muse002Correspondence

#print axioms Muse002Correspondence.criterion_obstruction_is_relWitness
#print axioms Muse002Correspondence.criterion_blocks_decoder
#print axioms Muse002Correspondence.singleton_defect_factors
#print axioms Muse002Correspondence.empty_source_no_decoder
#print axioms Muse002Correspondence.finite_criteria_without_exact_witness

/- MUSE-003 relabel: `finite_criteria_without_exact_witness` above is a
weak logical-consistency example only — its criteria `t = N` are not
nested and `exact := False` is not an infimum of the family. The
representative nonattainment statement is
`Muse003Criterion.dyadic_nonattainment` (Muse003Criterion.lean). -/
