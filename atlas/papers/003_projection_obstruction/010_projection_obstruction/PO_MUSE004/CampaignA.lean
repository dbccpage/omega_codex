/-!
# CampaignA — three-marginal Coulomb nonattainment vs criterion nonattainment

MUSE-004 Campaign A. AuthorityEffect: None.

Init-only standalone file; no imports. Verified with Lean 4.35.0 standalone
(see REPORT_A.md for exit code and axiom footprints).
Repository pin 4.33.0 unavailable locally — integration under the pinned
toolchain is NOT established by this file (fence).

Provenance: `CriterionLE` / `InfCriterion` definitions copied from
`Muse003Criterion.lean` (MUSE-003, PR #1264 reconciliation), which restated
Aleph vocabulary. `Factors` shape copied from Aleph `0.0.0.0.3.Obstruction`
(`Factors pi need := ∃ d, ∀ a, d (pi a) = need a`).

Scope fence: this file proves the *order/criterion packaging* only.
The analytic content of the external manuscript (existence of the smooth
marginal, supporting inequality, mass obstruction Lemma 2.1, equality of
infima Proposition 6.1, strict nonattainment Theorem 1.1) enters §4 as
named hypotheses over a rational-valued cost schema. The manuscript's cost
is real/extended-real valued (possibly `+∞`); a `Rat`-valued `C` and
rational `Cstar` are a schema, not a literal instantiation. The real-valued
analogue needs the Archimedean property of `ℝ` (Mathlib-side Term).
-/

namespace CampaignA

universe u v w

/-! ## 1. Criterion preorder and relational infimum (copied, Muse003) -/

/-- `P ≤ Q`: every pair meeting criterion `P` meets criterion `Q`.
(Copied definition, Muse003Criterion.) -/
def CriterionLE {X : Type u} (P Q : X → X → Prop) : Prop :=
  ∀ a b, P a b → Q a b

theorem criterionLE_refl {X : Type u} (P : X → X → Prop) : CriterionLE P P :=
  fun _ _ h => h

theorem criterionLE_trans {X : Type u} {P Q R : X → X → Prop}
    (h₁ : CriterionLE P Q) (h₂ : CriterionLE Q R) : CriterionLE P R :=
  fun a b h => h₂ a b (h₁ a b h)

/-- Relational infimum of a supplied family: meet every criterion.
(Copied definition, Muse003Criterion.) -/
def InfCriterion {X : Type u} (P : Nat → X → X → Prop) : X → X → Prop :=
  fun a b => ∀ n, P n a b

theorem infCriterion_le {X : Type u} (P : Nat → X → X → Prop) (n : Nat) :
    CriterionLE (InfCriterion P) (P n) :=
  fun _ _ h => h n

theorem le_infCriterion {X : Type u} (P : Nat → X → X → Prop)
    (Q : X → X → Prop) (h : ∀ n, CriterionLE Q (P n)) :
    CriterionLE Q (InfCriterion P) :=
  fun a b hQ n => h n a b hQ

/-! ## 2. Attainability of candidate predicates; no least attainable criterion

Candidate predicates `P : F → Prop` are criteria on candidates `f : F`
(e.g. admissible map pairs). `PredLE` is `CriterionLE` for the relations
`fun f _ => P f`; we keep it as a separate definition for readability and
prove the embedding. -/

/-- A predicate on candidates is attainable if some candidate meets it. -/
def Attainable {F : Type u} (P : F → Prop) : Prop :=
  ∃ f, P f

/-- Infimum predicate: meet every member of the family. -/
def InfPred {F : Type u} (P : Nat → F → Prop) : F → Prop :=
  fun f => ∀ n, P n f

/-- Implication preorder on candidate predicates (stronger below weaker). -/
def PredLE {F : Type u} (P Q : F → Prop) : Prop :=
  ∀ f, P f → Q f

/-- `PredLE` is `CriterionLE` of the constant-in-second-argument relations. -/
theorem predLE_iff_criterionLE {F : Type u} (P Q : F → Prop) :
    PredLE P Q ↔ CriterionLE (fun f _ : F => P f) (fun f _ : F => Q f) :=
  ⟨fun h a _ ha => h a ha, fun h a ha => h a a ha⟩

theorem infPred_le {F : Type u} (P : Nat → F → Prop) (n : Nat) :
    PredLE (InfPred P) (P n) :=
  fun _ h => h n

theorem le_infPred {F : Type u} (P : Nat → F → Prop) (Q : F → Prop)
    (h : ∀ n, PredLE Q (P n)) : PredLE Q (InfPred P) :=
  fun f hf n => h n f hf

/-- Declared family: the finite-stage predicates plus their infimum. -/
def InFamily {F : Type u} (P : Nat → F → Prop) (Q : F → Prop) : Prop :=
  (∃ n, Q = P n) ∨ Q = InfPred P

/-- **General nonattainment form.** If every finite-stage predicate is
attainable and the infimum predicate is not, then the declared family has
no least attainable member: improvement at every finite stage does not
yield a completion, and no single attainable stage is strongest.
This is the same packaging as Muse003 `dyadic_nonattainment`, abstracted
away from threads. -/
theorem no_least_attainable {F : Type u} (P : Nat → F → Prop)
    (hfin : ∀ n, Attainable (P n))
    (hinf : ¬ Attainable (InfPred P)) :
    (∀ n, Attainable (P n)) ∧ ¬ Attainable (InfPred P) ∧
    ¬ ∃ Q, InFamily P Q ∧ Attainable Q ∧
        ∀ Q', InFamily P Q' → Attainable Q' → PredLE Q Q' := by
  refine ⟨hfin, hinf, ?_⟩
  rintro ⟨Q, _hQfam, ⟨f, hfQ⟩, hleast⟩
  -- The witness for a least attainable `Q` meets every `P n` by leastness
  -- against each attainable `P n`, hence meets `InfPred P`: contradiction.
  exact hinf ⟨f, fun n => hleast (P n) (Or.inl ⟨n, rfl⟩) (hfin n) f hfQ⟩

/-! ## 3. Archimedean step over `Rat` (core only)

If `a ≤ b + 1/(n+1)` for every `n`, then `a ≤ b`. Proved from `Rat`
num/den: for `0 < d`, `d * d.den = d.num ≥ 1`, so `1/(d.den+1) < d`. -/

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) :
    a < c :=
  if h : a < c then h
  else absurd h2 (Rat.not_lt.mpr (Rat.le_trans (Rat.not_lt.mp h) h1))

theorem rat_num_pos_of_pos {d : Rat} (hd : 0 < d) : 0 < d.num := by
  have h := (Rat.lt_iff 0 d).mp hd
  simp only [Rat.zero_num, Rat.zero_den, Int.zero_mul] at h
  omega

theorem rat_mul_den {d : Rat} : d * (d.den : Rat) = (d.num : Rat) := by
  have hden : (d.den : Rat) ≠ 0 := by
    rw [Ne, Rat.natCast_eq_zero_iff]
    exact Nat.pos_iff_ne_zero.mp d.den_pos
  have h : (d.num : Rat) / (d.den : Rat) = d := by
    have h' : (d.num : Rat) / ((d.den : Int) : Rat) = d := by
      rw [← Rat.divInt_eq_div]
      exact Rat.num_divInt_den d
    rwa [Rat.intCast_natCast] at h'
  calc d * (d.den : Rat) = ((d.num : Rat) / (d.den : Rat)) * (d.den : Rat) := by
        rw [h]
    _ = (d.num : Rat) := Rat.div_mul_cancel hden

theorem rat_exists_inv_succ_lt {d : Rat} (hd : 0 < d) :
    ∃ n : Nat, 1 / ((n : Rat) + 1) < d := by
  refine ⟨d.den, ?_⟩
  have hmpos : (0 : Rat) < (d.den : Rat) + 1 := by
    have h0 : (0 : Rat) ≤ (d.den : Rat) := Rat.natCast_nonneg
    have h1 : (d.den : Rat) < (d.den : Rat) + 1 := by
      have := (Rat.add_lt_add_left (a := (0 : Rat)) (b := 1)
        (c := (d.den : Rat))).mpr (by decide)
      rwa [Rat.add_zero] at this
    exact rat_lt_of_le_of_lt h0 h1
  rw [Rat.div_lt_iff hmpos]
  -- Goal: `1 < d * (↑d.den + 1)`, from `1 ≤ d * ↑d.den` and `0 < d`.
  have hnum : (1 : Rat) ≤ (d.num : Rat) := by
    have h := rat_num_pos_of_pos hd
    have h' : (1 : Int) ≤ d.num := h
    calc (1 : Rat) = ((1 : Int) : Rat) := rfl
    _ ≤ (d.num : Rat) := Rat.intCast_le_intCast.mpr h'
  have h1 : (1 : Rat) ≤ d * (d.den : Rat) := by
    rw [rat_mul_den]; exact hnum
  rw [Rat.mul_add, Rat.mul_one]
  have h2 : d * (d.den : Rat) < d * (d.den : Rat) + d := by
    have := (Rat.add_lt_add_left (a := (0 : Rat)) (b := d)
      (c := d * (d.den : Rat))).mpr hd
    rwa [Rat.add_zero] at this
  exact rat_lt_of_le_of_lt h1 h2

theorem rat_le_of_forall_le_add_inv_succ {a b : Rat}
    (h : ∀ n : Nat, a ≤ b + 1 / ((n : Rat) + 1)) : a ≤ b := by
  refine if hab : a ≤ b then hab else ?_
  exfalso
  have hlt : b < a := Rat.not_le.mp hab
  have hd : (0 : Rat) < a - b := (Rat.lt_iff_sub_pos b a).mp hlt
  obtain ⟨n, hn⟩ := rat_exists_inv_succ_lt hd
  have hle := h n
  -- `a = b + (a - b) > b + 1/(n+1) ≥ a`: contradiction.
  have hsub : b + (a - b) = a := by
    rw [Rat.add_comm]; exact Rat.sub_add_cancel
  have hlt2 : b + 1 / ((n : Rat) + 1) < a := by
    rw [← hsub]
    exact (Rat.add_lt_add_left).mpr hn
  exact Rat.lt_irrefl (rat_lt_of_le_of_lt hle hlt2)

/-! ## 4. Conditional Coulomb schema

`F` = candidate deterministic map pairs (abstracted), `Admissible` =
Borel + marginal-preserving (abstracted), `C` = cost, `Cstar` = Kantorovich
value. Analytic hypotheses are named parameters:

* `hApprox` — equality of infima (manuscript Proposition 6.1): admissible
  maps with cost within `1/(n+1)` of `Cstar` exist for every `n`.
* `hLower` — every admissible graph plan is a coupling, so `Cstar ≤ C f`.
* `hNonattain` — strict nonattainment (manuscript Theorem 1.1):
  no admissible `f` has `C f = Cstar`.

Conclusion: every approximation predicate
`P n f := Admissible f ∧ C f ≤ Cstar + 1/(n+1)` is attainable, the
conjunction `∀ n, P n f` is not, and the family has no least attainable
member. This is a conditional theorem: it does not prove any of the three
hypotheses, and `Rat` costs are a schema for the real/extended-real cost. -/

section CoulombSchema

variable {F : Type u} (Admissible : F → Prop) (C : F → Rat) (Cstar : Rat)

/-- Approximation predicate at stage `n`. -/
def ApproxPred (n : Nat) : F → Prop :=
  fun f => Admissible f ∧ C f ≤ Cstar + 1 / ((n : Rat) + 1)

theorem coulomb_nonattainment_schema
    (hApprox : ∀ n : Nat, ∃ f, Admissible f ∧
        C f ≤ Cstar + 1 / ((n : Rat) + 1))
    (hLower : ∀ f, Admissible f → Cstar ≤ C f)
    (hNonattain : ∀ f, Admissible f → C f ≠ Cstar) :
    (∀ n, Attainable (ApproxPred Admissible C Cstar n)) ∧
    ¬ Attainable (InfPred (ApproxPred Admissible C Cstar)) ∧
    ¬ ∃ Q, InFamily (ApproxPred Admissible C Cstar) Q ∧ Attainable Q ∧
        ∀ Q', InFamily (ApproxPred Admissible C Cstar) Q' →
          Attainable Q' → PredLE Q Q' := by
  have hfin : ∀ n, Attainable (ApproxPred Admissible C Cstar n) :=
    fun n => hApprox n
  have hinf : ¬ Attainable (InfPred (ApproxPred Admissible C Cstar)) := by
    rintro ⟨f, hf⟩
    have hadm : Admissible f := (hf 0).1
    have hle : C f ≤ Cstar :=
      rat_le_of_forall_le_add_inv_succ (fun n => (hf n).2)
    have heq : C f = Cstar :=
      Rat.le_antisymm hle (hLower f hadm)
    exact hNonattain f hadm heq
  exact no_least_attainable _ hfin hinf

/-- Strict-inequality form of the nonattainment hypothesis, as stated in
manuscript Theorem 1.1 (`cost > E*` for every admissible pair). -/
theorem coulomb_nonattainment_schema_strict
    (hApprox : ∀ n : Nat, ∃ f, Admissible f ∧
        C f ≤ Cstar + 1 / ((n : Rat) + 1))
    (hLower : ∀ f, Admissible f → Cstar ≤ C f)
    (hStrict : ∀ f, Admissible f → Cstar < C f) :
    (∀ n, Attainable (ApproxPred Admissible C Cstar n)) ∧
    ¬ Attainable (InfPred (ApproxPred Admissible C Cstar)) ∧
    ¬ ∃ Q, InFamily (ApproxPred Admissible C Cstar) Q ∧ Attainable Q ∧
        ∀ Q', InFamily (ApproxPred Admissible C Cstar) Q' →
          Attainable Q' → PredLE Q Q' :=
  coulomb_nonattainment_schema Admissible C Cstar hApprox hLower
    (fun f hf heq => Rat.lt_irrefl (heq ▸ hStrict f hf))

end CoulombSchema

/-! ## 5. Pointwise factorization (Aleph `Factors`) vs admissibility

Copied shape: a decoder recovering demand from report at *every* source
element. A pointwise collision (`O`) blocks it. §5 records only that this
pointwise notion is strictly about the report/demand pair: it carries no
marginal-preservation content. The measure-theoretic distinctions
(null-set collisions, Dirac conditionals, mass-ratio obstruction) are
Terms priced in REPORT_A.md and checked finitely in `finite_controls.py`;
they are not formalized here. -/

abbrev Report (X : Type u) (R : Type v) := X → R
abbrev Demand (X : Type u) (Q : Type w) := X → Q

abbrev Factors {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) : Prop :=
  ∃ d : R → Q, ∀ a, d (pi a) = need a

abbrev O {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) (a b : X) : Prop :=
  pi a = pi b ∧ need a ≠ need b

theorem O_blocks_factors {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) {a b : X}
    (h : O pi need a b) : ¬ Factors pi need :=
  fun ⟨d, hd⟩ =>
    h.2 ((hd a).symm.trans ((congrArg d h.1).trans (hd b)))

/-- Identity report always factors (decoder = demand itself): pointwise
factorization alone imposes no constraint. In the Coulomb construction
the report on the central component is (essentially) the identity, a
branch selector exists pointwise, and the obstruction is entirely the
marginal-preservation (mass-ratio) condition, not an `O` pair for the
identity report. -/
theorem factors_id_report {X : Type u} {Q : Type w} (need : Demand X Q) :
    Factors (fun x => x) need :=
  ⟨need, fun _ => rfl⟩

end CampaignA

#print axioms CampaignA.criterionLE_refl
#print axioms CampaignA.criterionLE_trans
#print axioms CampaignA.infCriterion_le
#print axioms CampaignA.le_infCriterion
#print axioms CampaignA.predLE_iff_criterionLE
#print axioms CampaignA.infPred_le
#print axioms CampaignA.le_infPred
#print axioms CampaignA.no_least_attainable
#print axioms CampaignA.rat_lt_of_le_of_lt
#print axioms CampaignA.rat_num_pos_of_pos
#print axioms CampaignA.rat_mul_den
#print axioms CampaignA.rat_exists_inv_succ_lt
#print axioms CampaignA.rat_le_of_forall_le_add_inv_succ
#print axioms CampaignA.coulomb_nonattainment_schema
#print axioms CampaignA.coulomb_nonattainment_schema_strict
#print axioms CampaignA.O_blocks_factors
#print axioms CampaignA.factors_id_report
