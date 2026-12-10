/-!
# Aleph.ANA000.«002.Bare» — Mark, Relation, Admission, Demand, Factors, O

AuthorityEffect: None.

One file. The English of the construction is this comment. Seventeen theorems
follow. They use Lean's `True : Prop`. No Boolean computation is introduced.

## The definitions

`Mark` is the bare mark, witnessed by `()`.

`Admission X R` and `Report X R` are the same role: what is reported from each
already admitted case. `Demand X Q` is the answer required for each case. A
demand specifies one required answer per case. These function definitions take
their source types as given. They do not create the cases themselves.

`Relation c s a b` is `s (c a b)`. For `Mark`, `C` returns `()` and `S` returns
`True`, so `Relation C S` is the trivial binary relation on marks. No general
reflexivity, symmetry, or transitivity is assumed for arbitrary `c` and `s`.

## How admission and demand connect

A report satisfies a demand when an answer can be obtained from the report:
`Factors pi N` means `∃ d, ∀ a, d (pi a) = N a`.

Declaring a demand does not declare that it has been satisfied. `Factors`
expresses that additional claim.

The obstruction is `O pi N a b`, meaning `pi a = pi b` and `N a ≠ N b`.

Report equality is also stated through `Relation`: compare the pair
`(pi a, pi b)`, then apply equality as the criterion.

## The contradiction check

The central theorem is `O pi N a b → ¬ Factors pi N`.

The obstruction is compatible with having a report and a demand. What it
excludes is a successful decoder for that same report and demand.

After admitting `alpha` and `omega`, the witness is:

| Admission / Report | Demand |
| --- | --- |
| `pi alpha = ()` | `N alpha = alpha` |
| `pi omega = ()` | `N omega = omega` |

`Mark` alone cannot witness an obstruction. Here the source has two cases,
while the report has one possible value.

`O` is irreflexive: no case can have a need unequal to itself.

Preserving the demand forces separation: every adequate replacement report
must distinguish cases whose required answers differ.

The refinement `rho a = (pi a, N a)` retains the report and supplies the
demanded answer. The same shape, for an arbitrary report and demand, is
`Joint pi need a = (pi a, need a)`. The old report and the demand both
factor through it. Two cases receive the same joint report exactly when
the old report agrees and the demanded answer agrees. Any other report
through which both factor separates every pair that `Joint` separates.
That comparison is about retained distinctions. It does not assign a
numeric cost, and it does not build a free object.

Weakening the demand works: a constant required answer can be supplied by the
original mark report.

The distinction holding this together is specifying a demand versus the further
claim that the admission supplies it.

Terms: `Mark` is `Unit`. `Admission` and `Report` are `X → R`. `Demand` is
`X → Q`. `C` and `S` are the mark comparison and the unconditional predicate.
The occasions are `alpha` and `omega`. `pi` sends both to `()`. `N` returns
the occasion. `Joint pi need a` is the pair `(pi a, need a)`.

Source: stipulated in this file. `Mark` is the shape of `aleph:sec_0`.
The witnessed obstruction is the shape of `aleph:sec_2`.
-/

namespace Aleph.ANA000.«002.Bare»

/-- The bare mark, witnessed by `()`. -/
abbrev Mark : Type := Unit

/-- What is reported from each already admitted case. -/
abbrev Admission (X R : Type) := X → R

/-- `Report` and `Admission` are the same role. -/
abbrev Report (X R : Type) := Admission X R

/-- One required answer for each case. -/
abbrev Demand (X Q : Type) := X → Q

/-- Apply a comparison, then a criterion. -/
def Relation {X R : Type} (c : X → X → R) (s : R → Prop) (a b : X) : Prop :=
  s (c a b)

/-- The mark comparison. Both arguments are discarded. The result is `()`. -/
def C (_ _ : Mark) : Mark := ()

/-- The mark criterion. It holds of `()` unconditionally. -/
def S (_ : Mark) : Prop := True

/-- `Relation C S` is the trivial binary relation on marks. -/
theorem relation_holds (a b : Mark) : Relation C S a b := True.intro

/-- Non-sameness of the mark comparison cannot be satisfied. -/
theorem mark_no_distinction (a b : Mark) : ¬ C a b ≠ C a a :=
  fun h => h rfl

/-- `Mark` alone cannot witness equal-and-unequal. -/
theorem unit_no_obstruction : ¬ ∃ a b : Mark, a = b ∧ a ≠ b :=
  fun ⟨_, _, heq, hne⟩ => hne heq

/-- The two admitted cases. -/
inductive Occasion where
  | alpha
  | omega

/-- The two cases are distinct. `Mark` does not supply this distinction. -/
theorem cases_distinct : Occasion.alpha ≠ Occasion.omega := by
  intro h
  cases h

/-- The mark report: either case is sent to `()`. -/
def pi : Report Occasion Mark := fun _ => ()

/-- The demand that preserves which case occurred. -/
def N : Demand Occasion Occasion := id

/-- Both cases receive the same mark report. -/
theorem report_identifies : pi .alpha = pi .omega := rfl

/-- Report equality, read as `Relation` on the pair `(pi a, pi b)`. -/
theorem report_eq_through_relation (a b : Occasion) :
    Relation (fun x y => (pi x, pi y)) (fun p : Mark × Mark => p.1 = p.2) a b
      ↔ pi a = pi b :=
  ⟨fun h => h, fun h => h⟩

/-- Equal report, unequal demand. -/
abbrev O {X R Q : Type} (pi : Report X R) (need : Demand X Q) (a b : X) : Prop :=
  pi a = pi b ∧ need a ≠ need b

/-- The witnessed pair is `alpha` with `omega`. -/
theorem obstruction_witness : O pi N .alpha .omega :=
  ⟨report_identifies, cases_distinct⟩

/-- No case has a demand unequal to itself. -/
theorem obstruction_irrefl {X R Q : Type} (pi : Report X R) (need : Demand X Q)
    (a : X) : ¬ O pi need a a :=
  fun h => h.2 rfl

/-- A report supplies a demand when some `d` recovers the required answer. -/
abbrev Factors {X R Q : Type} (pi : Report X R) (need : Demand X Q) : Prop :=
  ∃ d : R → Q, ∀ a, d (pi a) = need a

/-- An obstruction excludes a decoder for that same report and demand. -/
theorem obstruction_blocks_factor {X R Q : Type} (pi : Report X R)
    (need : Demand X Q) {a b : X} (h : O pi need a b) : ¬ Factors pi need :=
  fun ⟨d, hd⟩ =>
    h.2 ((hd a).symm.trans ((congrArg d h.1).trans (hd b)))

/-- An adequate report preserves every distinction the demand requires. -/
theorem adequate_preserves {X R Q : Type} (rho : Report X R) (need : Demand X Q)
    (d : R → Q) (hd : ∀ a, d (rho a) = need a) {a b : X}
    (hne : need a ≠ need b) : rho a ≠ rho b :=
  fun heq => hne ((hd a).symm.trans ((congrArg d heq).trans (hd b)))

/-- The report that keeps `pi` and adds `N`. -/
def rho (a : Occasion) : Mark × Occasion := (pi a, N a)

/-- The refined report separates the two cases. -/
theorem paired_separates : rho .alpha ≠ rho .omega :=
  fun h => cases_distinct (congrArg Prod.snd h)

/-- The refined report supplies the demand, by reading the added coordinate. -/
theorem paired_factors : Factors rho N :=
  ⟨Prod.snd, fun _ => rfl⟩

/-- The weakened demand: both cases require `()`. -/
def Nsame : Demand Occasion Mark := fun _ => ()

/-- Under that weakened demand, the mark report supplies the answer. -/
theorem constant_need_factors : Factors pi Nsame :=
  ⟨fun _ => (), fun _ => rfl⟩

/-- The report that keeps the old report and the demanded answer. -/
def Joint {X R Q : Type} (pi : Report X R) (need : Demand X Q) : X → R × Q :=
  fun a => (pi a, need a)

/-- The old report and the demand both factor through `Joint`. -/
theorem joint_adequate {X R Q : Type} (pi : Report X R) (need : Demand X Q) :
    (∃ p : R × Q → R, ∀ a, p (Joint pi need a) = pi a) ∧
      (∃ d : R × Q → Q, ∀ a, d (Joint pi need a) = need a) :=
  ⟨⟨Prod.fst, fun _ => rfl⟩, ⟨Prod.snd, fun _ => rfl⟩⟩

/-- Agreement of the joint report is agreement of both coordinates. -/
theorem joint_eq_iff {X R Q : Type} (pi : Report X R) (need : Demand X Q)
    (a b : X) :
    Joint pi need a = Joint pi need b ↔ pi a = pi b ∧ need a = need b :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
   fun h => Prod.ext h.1 h.2⟩

/-- A report that keeps both separates every pair `Joint` separates. -/
theorem joint_least {X R Q R' : Type} (pi : Report X R) (need : Demand X Q)
    (rho : X → R') (p : R' → R) (hp : ∀ a, p (rho a) = pi a)
    (d : R' → Q) (hd : ∀ a, d (rho a) = need a) {a b : X}
    (hne : Joint pi need a ≠ Joint pi need b) : rho a ≠ rho b := by
  intro heq
  apply hne
  exact (joint_eq_iff pi need a b).mpr
    ⟨(hp a).symm.trans ((congrArg p heq).trans (hp b)),
     (hd a).symm.trans ((congrArg d heq).trans (hd b))⟩

/-- The witnessed refinement is the joint report of `pi` and `N`. -/
theorem rho_eq_joint (a : Occasion) : rho a = Joint pi N a := rfl

#print axioms relation_holds
#print axioms mark_no_distinction
#print axioms unit_no_obstruction
#print axioms cases_distinct
#print axioms report_identifies
#print axioms report_eq_through_relation
#print axioms obstruction_witness
#print axioms obstruction_irrefl
#print axioms obstruction_blocks_factor
#print axioms adequate_preserves
#print axioms paired_separates
#print axioms paired_factors
#print axioms constant_need_factors
#print axioms joint_adequate
#print axioms joint_eq_iff
#print axioms joint_least
#print axioms rho_eq_joint

end Aleph.ANA000.«002.Bare»
