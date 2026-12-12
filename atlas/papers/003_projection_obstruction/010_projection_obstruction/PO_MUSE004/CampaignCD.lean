/-!
# CampaignCD — MUSE-004 Campaigns C/D + secondary. AuthorityEffect: None.
Init-only, no imports. Lean 4.35.0 standalone.

Provenance: `Factors`/`O`/`RelWitness` copied in shape from
`Aleph.Obstruction` (~/workspace/lggr_aleph/muse002/texts/0.0.0.0.3.Obstruction.lean):
`Factors pi need := ∃ d, ∀ a, d (pi a) = need a`,
`O pi need a b := pi a = pi b ∧ need a ≠ need b`,
`RelWitness rr rq pi need a b := rr (pi a) (pi b) ∧ ¬ rq (need a) (need b)`.
Catalog claims (293/265/289/365/278/…) are SUPPLIED at catalog level;
nothing here proves them. Finite/abstract statements below are verified.
-/
namespace CampaignCD
universe u v w

abbrev Factors {X : Type u} {R : Type v} {Q : Type w} (pi : X → R) (need : X → Q) : Prop :=
  ∃ d : R → Q, ∀ a, d (pi a) = need a
abbrev O {X : Type u} {R : Type v} {Q : Type w} (pi : X → R) (need : X → Q) (a b : X) : Prop :=
  pi a = pi b ∧ need a ≠ need b
def RelWitness {X : Type u} {R : Type v} {Q : Type w}
    (rr : R → R → Prop) (rq : Q → Q → Prop) (pi : X → R) (need : X → Q) : X → X → Prop :=
  fun a b => rr (pi a) (pi b) ∧ ¬ rq (need a) (need b)

theorem O_blocks_factors {X : Type u} {R : Type v} {Q : Type w} (pi : X → R) (need : X → Q)
    {a b : X} (h : O pi need a b) : ¬ Factors pi need :=
  fun ⟨d, hd⟩ => h.2 ((hd a).symm.trans ((congrArg d h.1).trans (hd b)))

/-! ## Campaign C: hyperinvariance as kernel preservation

`pM : X → Q` is the quotient report, `M := {x | pM x = pM zero}` (ker
characterisation as hypothesis/definition), `comm : (X → X) → Prop` is
membership in the commutant C(T) (supplied predicate; in the finite model
`A ∘ T = T ∘ A` checked exactly in Python). -/
section Hyper
variable {X : Type u} {Q : Type v} (pM : X → Q) (zero : X) (comm : (X → X) → Prop)

/-- M invariant under a single operator A (kernel form). -/
def InvariantUnder (A : X → X) : Prop := ∀ x, pM x = pM zero → pM (A x) = pM (A zero)
/-- M hyperinvariant: invariant under every A ∈ C(T). -/
def Hyperinvariant : Prop := ∀ A, comm A → InvariantUnder pM zero A

/-- Ordinary invariance is the A := T instance, given T ∈ C(T) (T commutes
with itself — supplied as hypothesis `hT`). Hyper ⇒ ordinary. -/
theorem hyper_imp_invariant (T : X → X) (hT : comm T)
    (h : Hyperinvariant pM zero comm) : InvariantUnder pM zero T := h T hT

/-- Factorization for every commuting A implies hyperinvariance. -/
theorem factors_imp_hyper
    (h : ∀ A, comm A → Factors pM (fun x => pM (A x))) : Hyperinvariant pM zero comm := by
  intro A hA x hx
  obtain ⟨d, hd⟩ := h A hA
  exact (hd x).symm.trans (by rw [hx]; exact hd zero)

/-- Non-hyperinvariance is witnessed by an obstruction pair (x, zero):
pM x = pM zero but pM (A x) ≠ pM (A zero), blocking Factors for that A.
This direction uses classical logic and allows arbitrary functions. -/
theorem not_hyper_witnessed (h : ¬ Hyperinvariant pM zero comm) :
    ∃ A, comm A ∧ ∃ x, O pM (fun y => pM (A y)) x zero ∧ ¬ Factors pM (fun y => pM (A y)) := by
  classical
  by_cases hex : ∃ A, comm A ∧ ∃ x, pM x = pM zero ∧ pM (A x) ≠ pM (A zero)
  · obtain ⟨A, hA, x, hx, hne⟩ := hex
    exact ⟨A, hA, x, ⟨hx, hne⟩, O_blocks_factors pM _ ⟨hx, hne⟩⟩
  · exfalso; apply h; intro A hA x hx
    exact Classical.byContradiction (fun hne => hex ⟨A, hA, x, hx, hne⟩)

/-- Converse (hyper ⇒ Factors) is FALSE bare; it becomes true under priced
Terms: a section `s` of `pM`, subtraction on X/Q respected by `pM` and each
commuting A, `A zero` in the kernel, and Q-subtraction cancellation.
Decoder: `d q = pM (A (s q))`. -/
theorem hyper_imp_factors_of_terms
    (s : Q → X) (hs : ∀ q, pM (s q) = q)
    (subX : X → X → X) (subQ : Q → Q → Q)
    (hp_sub : ∀ x y, pM (subX x y) = subQ (pM x) (pM y))
    (hnorm : ∀ q : Q, subQ q q = pM zero)
    (hcancel : ∀ a b : Q, subQ a b = subQ b b → a = b)
    (hA_sub : ∀ A, comm A → ∀ x y, A (subX x y) = subX (A x) (A y))
    (hA_zero : ∀ A, comm A → pM (A zero) = pM zero)
    (h : Hyperinvariant pM zero comm) :
    ∀ A, comm A → Factors pM (fun x => pM (A x)) := by
  intro A hA
  refine ⟨fun q => pM (A (s q)), fun x => ?_⟩
  have hy : pM (subX x (s (pM x))) = pM zero := by rw [hp_sub, hs, hnorm]
  have hAy : pM (A (subX x (s (pM x)))) = pM zero := by
    rw [h A hA _ hy]; exact hA_zero A hA
  have hsub : subQ (pM (A x)) (pM (A (s (pM x)))) = pM zero := by
    rw [← hp_sub, ← hA_sub A hA]; exact hAy
  have : subQ (pM (A x)) (pM (A (s (pM x))))
       = subQ (pM (A (s (pM x)))) (pM (A (s (pM x)))) := by rw [hsub, hnorm]
  exact (hcancel _ _ this).symm

/-- Equivalence, with Terms priced: hyperinvariant ⟺ ∀ A ∈ C(T), Factors.
Without the Terms only ⇐ and the witnessed-obstruction direction hold
(Python C3 finite counterexample to bare ⇒). -/
theorem hyper_iff_factors_of_terms
    (s : Q → X) (hs : ∀ q, pM (s q) = q)
    (subX : X → X → X) (subQ : Q → Q → Q)
    (hp_sub : ∀ x y, pM (subX x y) = subQ (pM x) (pM y))
    (hnorm : ∀ q : Q, subQ q q = pM zero)
    (hcancel : ∀ a b : Q, subQ a b = subQ b b → a = b)
    (hA_sub : ∀ A, comm A → ∀ x y, A (subX x y) = subX (A x) (A y))
    (hA_zero : ∀ A, comm A → pM (A zero) = pM zero) :
    Hyperinvariant pM zero comm ↔ ∀ A, comm A → Factors pM (fun x => pM (A x)) :=
  ⟨hyper_imp_factors_of_terms pM zero comm s hs subX subQ hp_sub hnorm hcancel hA_sub hA_zero,
   factors_imp_hyper pM zero comm⟩
end Hyper

/-! ## Campaign D: D_min attainment (least Nat), e_D attainment separate -/

/-- If some capacity D reaches the criterion, a least such D exists and is
attained as an index satisfying P. The proof uses induction on a given
index and a classical test for existence below it. Whether `e_D`, the
error infimum over M_D, is attained depends on the class M_D. -/
theorem dmin_attained (P : Nat → Prop) (h : ∃ D, P D) :
    ∃ D, P D ∧ ∀ k, k < D → ¬ P k := by
  classical
  have key : ∀ n, (∃ k, k ≤ n ∧ P k) → ∃ D, P D ∧ ∀ j, j < D → ¬ P j := by
    intro n; induction n with
    | zero =>
      rintro ⟨k, hk, hPk⟩
      have : k = 0 := Nat.eq_zero_of_le_zero hk; subst this
      exact ⟨0, hPk, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ n ih =>
      intro hex
      by_cases hn : ∃ k, k ≤ n ∧ P k
      · exact ih hn
      · obtain ⟨k, hk, hPk⟩ := hex
        have hk' : k = n + 1 := by
          by_cases hk2 : k ≤ n
          · exact absurd ⟨k, hk2, hPk⟩ hn
          · omega
        subst hk'
        exact ⟨n + 1, hPk, fun j hj hPj => hn ⟨j, Nat.le_of_lt_succ hj, hPj⟩⟩
  obtain ⟨D, hD⟩ := h
  exact key D ⟨D, Nat.le_refl D, hD⟩

/-- Nested classes give monotone errors, abstractly: if `e` is supplied with
the nesting inequality as hypothesis, `e` is antitone. (Deriving the
inequality from `e_D = inf_{M_D}` needs infimum Terms: completeness/order
on the error type — priced, not proved here.) -/
theorem e_antitone_of_step (e : Nat → Int) (h : ∀ D, e (D + 1) ≤ e D) :
    ∀ {m n : Nat}, m ≤ n → e n ≤ e m := by
  intro m n hmn; induction hmn with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans (h _) ih

/-! ## Secondary: 365 gauge RelWitness; 289 directedness (abstract shape) -/

/-- 365 shape: reports related (e.g. equal boundary data) but demands not
gauge-related blocks any gauge-respecting decoder. Copied shape from
Aleph.Obstruction.relWitness_blocks_decoder. -/
theorem relWitness_blocks_decoder {X : Type u} {R : Type v} {Q : Type w}
    {rr : R → R → Prop} {rq : Q → Q → Prop} {pi : X → R} {need : X → Q}
    {a b : X} (h : RelWitness rr rq pi need a b)
    (decode : R → Q) (respects : ∀ r s, rr r s → rq (decode r) (decode s)) :
    ¬ ∀ x, decode (pi x) = need x := by
  intro recovers; apply h.2; rw [← recovers a, ← recovers b]; exact respects _ _ h.1

/-- 289 shape: a directed criterion need not be symmetric. Finite witness:
P A B := (A ⊆ B) on Bool-valued predicates; P {0} {0,1} holds, converse fails.
One-sided near-inclusion ≠ two-sided closeness (catalog counterexample SUPPLIED). -/
theorem directed_not_symmetric :
    ∃ P : (Nat → Bool) → (Nat → Bool) → Prop, ∃ A B, P A B ∧ ¬ P B A :=
  ⟨fun A B => ∀ n, A n = true → B n = true,
   fun n => n == 0, fun _ => true,
   fun _ _ => rfl,
   fun h => by have := h 1 rfl; simp at this⟩

#print axioms O_blocks_factors
#print axioms hyper_imp_invariant
#print axioms factors_imp_hyper
#print axioms not_hyper_witnessed
#print axioms hyper_imp_factors_of_terms
#print axioms hyper_iff_factors_of_terms
#print axioms dmin_attained
#print axioms e_antitone_of_step
#print axioms relWitness_blocks_decoder
#print axioms directed_not_symmetric

end CampaignCD
