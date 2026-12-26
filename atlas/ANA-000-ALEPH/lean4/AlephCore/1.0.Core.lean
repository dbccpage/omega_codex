import Init
import Std.Data.HashMap

set_option autoImplicit false

/-!
# One

Kernel factorization, cycle obstructions, and the terms that fence their use.

Terms (host, priced): this is the canonical kernel owner, not a bottom
and not `Init`-only. It imports `Std.Data.HashMap`; the classical
completion (`total_factorization`, `free_or_paid`) uses
`Classical.choice`, and report fibers use `Quotient`/`Quotient.sound`
— compiled axiom set `[propext, Classical.choice, Quot.sound]` for both
named results, against zero axioms for `Kernel.O_blocks_factors`
(census at end of file). Constructive and classical results stay
separate; neither class promotes the other.
-/

/-! ============================================================================
    LAYER I : `One` — THE ULTIMATE COMPRESSION KERNEL
============================================================================ -/

namespace AlephCore

inductive AuthorityEffect where
  | none
  | claimed
  deriving DecidableEq, Repr

/-! ## 1. `AlephCore.Fence` — Refusals, Empty vs. Inhabited Mark, and Indeterminacy -/

namespace Fence

/-- Empty carrier (distinct from the inhabited one-token mark). -/
abbrev EmptyCarrier : Type := Empty

theorem empty_nothing_required (P : EmptyCarrier → Prop) (h : EmptyCarrier) : P h :=
  nomatch h

theorem empty_no_witness (r : EmptyCarrier → EmptyCarrier → Prop) : ¬ ∃ a b, r a b :=
  fun ⟨a, _, _⟩ => nomatch a

theorem no_report_in_empty : ¬ ∃ (_ : Unit → EmptyCarrier), True := by
  rintro ⟨rep, _⟩
  exact nomatch (rep ())

/-- Inhabited one-token mark presentation (`Unit`). -/
abbrev Mark : Type := Unit

def token : Mark := ()

theorem token_unique (a b : Mark) : a = b := by
  cases a; cases b; rfl

theorem mark_no_two_cases : ¬ ∃ a b : Mark, a ≠ b :=
  fun ⟨a, b, h⟩ => h (token_unique a b)

theorem mark_ne_empty : Mark ≠ EmptyCarrier :=
  fun h => nomatch (cast h token)

/-- Fieldless host encoding, equivalent to `Mark`. -/
structure Fieldless where

theorem fieldless_unique (a b : Fieldless) : a = b := by
  cases a; cases b; rfl

def toMark : Fieldless → Mark := fun _ => token
def fromMark : Mark → Fieldless := fun _ => {}

theorem fieldless_roundtrip (a : Fieldless) : fromMark (toMark a) = a :=
  fieldless_unique _ _

theorem mark_roundtrip (a : Mark) : toMark (fromMark a) = a := by
  cases a; rfl

theorem fieldless_ne_empty : Fieldless ≠ EmptyCarrier :=
  fun h => nomatch (cast h ({} : Fieldless))

/-- Uninhabited consequence type: no continuation is silently derived. -/
inductive Consequence where

theorem nothing_follows (c : Consequence) : False := nomatch c

inductive Refused where
  | container | space | time | distance | dimension | metric | object | name
  | number | set | typeCarrier | category | observer | witness | participant
  | inside | outside | here | there | before | after | now | identity
  | difference | relation | us | you | i | singleton | totality | substance
  | state | unityOfParts
  deriving DecidableEq, Repr

inductive Encoding where
  | fieldlessCarrier | emptyCarrier | numeralOne | singleton | terminal
  | totality | substance | state | unityOfParts | alephMark
  | trivialRelation | directedOnBool
  deriving DecidableEq, Repr

def exposed : Encoding → List Refused
  | .fieldlessCarrier => [.typeCarrier, .name, .object, .identity]
  | .emptyCarrier     => [.typeCarrier, .name, .container]
  | .numeralOne       => [.number, .name]
  | .singleton        => [.set, .singleton, .object, .identity]
  | .terminal         => [.category, .object, .identity]
  | .totality         => [.totality, .object]
  | .substance        => [.substance, .object]
  | .state            => [.state, .object]
  | .unityOfParts     => [.unityOfParts, .object, .relation]
  | .alephMark        => [.typeCarrier, .name, .object, .identity]
  | .trivialRelation  => [.relation, .typeCarrier, .name]
  | .directedOnBool   => [.difference, .relation, .typeCarrier, .name]

def minExposure : Nat := 2

theorem exposure_at_least (e : Encoding) : minExposure ≤ (exposed e).length := by
  cases e <;> decide

theorem exposure_attained :
    (exposed .numeralOne).length = minExposure ∧
    (exposed .totality).length = minExposure := by decide

theorem numerals_not_fixed :
    (fun _ : Fieldless => (0 : Nat)) ≠ (fun _ : Fieldless => (1 : Nat)) := by
  intro h; have := congrFun h {}; cases this

theorem reports_not_fixed :
    (fun _ : Fieldless => true) ≠ (fun _ : Fieldless => false) := by
  intro h; have := congrFun h {}; cases this

inductive Next where | stay | continueToMark deriving DecidableEq, Repr

theorem continuation_not_fixed :
    (fun _ : Fieldless => Next.stay) ≠ (fun _ : Fieldless => Next.continueToMark) := by
  intro h; have := congrFun h {}; cases this

end Fence

/-! ## 2. `AlephCore.Kernel` — The Descent Obstruction Calculus (IR-1) -/

namespace Kernel

universe u v w z

abbrev On (X : Type u) : Type u := X → X → Prop
abbrev Report (X : Type u) (R : Type v) := X → R
abbrev Demand (X : Type u) (Q : Type w) := X → Q

def Irrefl {X : Type u} (r : On X) : Prop := ∀ x, ¬ r x x
def Symm {X : Type u} (r : On X) : Prop := ∀ x y, r x y → r y x

theorem irrefl_witness_ne {X : Type u} {r : On X} (hi : Irrefl r) {a b : X}
    (hab : r a b) : a ≠ b := by
  intro e; subst e; exact hi a hab

theorem asymmetric_witness_ne {X : Type u} {r : On X} {a b : X}
    (fwd : r a b) (rev : ¬ r b a) : a ≠ b := by
  intro e; subst e; exact rev fwd

structure Witnessed (X : Type u) where
  r : On X
  irrefl : Irrefl r
  left : X
  right : X
  holds : r left right

theorem witnessed_ne {X : Type u} (w : Witnessed X) : w.left ≠ w.right :=
  irrefl_witness_ne w.irrefl w.holds

theorem subsingleton_irrefl_no_pair {X : Type u} [Subsingleton X]
    (r : On X) (hi : Irrefl r) : ¬ ∃ a b, r a b :=
  fun ⟨a, b, hab⟩ => irrefl_witness_ne hi hab (Subsingleton.elim a b)

theorem mark_no_witnessed : ¬ Nonempty (Witnessed Fence.Mark) :=
  fun ⟨w⟩ => subsingleton_irrefl_no_pair w.r w.irrefl ⟨w.left, w.right, w.holds⟩

/-- The T-shirt primitive: equal report, unequal demand (`Obstruction` / `Collision`). -/
def O {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) (a b : X) : Prop :=
  pi a = pi b ∧ need a ≠ need b

/-- Existence of a total decoder recovering `need` from `pi`. -/
def Factors {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) : Prop :=
  ∃ d : R → Q, ∀ x, d (pi x) = need x

/-- Kernel inclusion / retention / adequacy / resolution. -/
def FiberConstant {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) : Prop :=
  ∀ a b, pi a = pi b → need a = need b

abbrev Refines := @FiberConstant
abbrev Retains := @FiberConstant
abbrev ExistsPair {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) : Prop := ∃ a b, O pi need a b

/-- Data-bearing obstruction certificate. -/
structure Cert (X : Type u) (R : Type v) (Q : Type w) where
  pi : Report X R
  need : Demand X Q
  a : X
  b : X
  sameReport : pi a = pi b
  diffNeed : need a ≠ need b

theorem Cert.isO {X : Type u} {R : Type v} {Q : Type w} (c : Cert X R Q) :
    O c.pi c.need c.a c.b := ⟨c.sameReport, c.diffNeed⟩

/-- Law 1: A witnessed obstruction blocks every decoder. -/
theorem O_blocks_factors {X : Type u} {R : Type v} {Q : Type w}
    {pi : Report X R} {need : Demand X Q} {a b : X}
    (h : O pi need a b) : ¬ Factors pi need := by
  rintro ⟨d, hd⟩
  exact h.2 ((hd a).symm.trans ((congrArg d h.1).trans (hd b)))

theorem fiberConstant_of_factors {X : Type u} {R : Type v} {Q : Type w}
    {pi : Report X R} {need : Demand X Q} (h : Factors pi need) :
    FiberConstant pi need := by
  intro a b hab
  rcases h with ⟨d, hd⟩
  exact (hd a).symm.trans ((congrArg d hab).trans (hd b))

theorem O_irrefl {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) : Irrefl (O pi need) :=
  fun _ h => h.2 rfl

theorem O_symm {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) : Symm (O pi need) :=
  fun _ _ h => ⟨h.1.symm, fun e => h.2 e.symm⟩

def Cert.toWitnessed {X : Type u} {R : Type v} {Q : Type w} (c : Cert X R Q) :
    Witnessed X where
  r := O c.pi c.need
  irrefl := O_irrefl c.pi c.need
  left := c.a
  right := c.b
  holds := c.isO

/-- Law 2: Postprocessing a report cannot remove an obstruction. -/
theorem postprocess_preserves_O {X : Type u} {R : Type v} {Q : Type w} {T : Type z}
    {pi : Report X R} {need : Demand X Q} {a b : X}
    (h : O pi need a b) (g : R → T) : O (fun x => g (pi x)) need a b :=
  ⟨congrArg g h.1, h.2⟩

theorem postprocess_coarsens {X : Type u} {R : Type v} {T : Type z}
    (pi : Report X R) (g : R → T) : Refines pi (fun x => g (pi x)) :=
  fun _ _ h => congrArg g h

theorem O_persists_coarsening {X : Type u} {R : Type v} {S : Type w} {Q : Type z}
    {p : X → R} {q : X → S} {need : X → Q} (h : Refines p q) {a b : X}
    (ho : O p need a b) : O q need a b := ⟨h a b ho.1, ho.2⟩

/-- Law 3: Canonical minimal repair (`Joint`). -/
def Joint {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) : Report X (R × Q) :=
  fun x => (pi x, need x)

theorem joint_adequate {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) :
    Factors (Joint pi need) pi ∧ Factors (Joint pi need) need :=
  ⟨⟨Prod.fst, fun _ => rfl⟩, ⟨Prod.snd, fun _ => rfl⟩⟩

theorem joint_eq_iff {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) (a b : X) :
    Joint pi need a = Joint pi need b ↔ pi a = pi b ∧ need a = need b :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩

theorem joint_least {X : Type u} {R : Type v} {Q : Type w} {T : Type z}
    (pi : Report X R) (need : Demand X Q) (refined : Report X T)
    (hp : Refines refined pi) (hd : Refines refined need) :
    Refines refined (Joint pi need) :=
  fun a b h => (joint_eq_iff pi need a b).mpr ⟨hp a b h, hd a b h⟩

theorem joint_factors_least {X : Type u} {R : Type v} {Q : Type w} {T : Type z}
    (pi : Report X R) (need : Demand X Q) (refined : Report X T)
    (p : T → R) (d : T → Q)
    (hp : ∀ x, p (refined x) = pi x) (hd : ∀ x, d (refined x) = need x) :
    Factors refined (Joint pi need) :=
  ⟨fun t => (p t, d t), fun x => Prod.ext (hp x) (hd x)⟩

theorem strict_refinement_of_cert {X : Type u} {R : Type v} {Q : Type w}
    (c : Cert X R Q) :
    c.pi c.a = c.pi c.b ∧ Joint c.pi c.need c.a ≠ Joint c.pi c.need c.b :=
  ⟨c.sameReport, fun h => c.diffNeed (congrArg Prod.snd h)⟩

theorem joint_idempotent {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) (a b : X) :
    Joint (Joint pi need) need a = Joint (Joint pi need) need b ↔
    Joint pi need a = Joint pi need b :=
  ⟨fun h => congrArg Prod.fst h,
   fun h => Prod.ext h (congrArg (fun p : R × Q => p.2) h)⟩

/-- Law 4: Constructive descent to realized report fibers (zero `Classical.choice`). -/
def ReportKernel {X : Type u} {R : Type v} (pi : Report X R) : Setoid X where
  r a b := pi a = pi b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

abbrev RealizedFiber {X : Type u} {R : Type v} (pi : Report X R) :=
  Quotient (ReportKernel pi)

theorem realized_fiber_decode_iff {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) :
    Factors (fun a => Quotient.mk (ReportKernel pi) a) need ↔ FiberConstant pi need := by
  constructor
  · rintro ⟨d, hd⟩ a b hab
    exact (hd a).symm.trans ((congrArg d (Quotient.sound hab)).trans (hd b))
  · intro h
    exact ⟨Quotient.lift need (fun a b hab => h a b hab), fun _ => rfl⟩

/-- Kernel pattern normal form for decidable report codomains. -/
def kernelPattern {X : Type u} {R : Type v} [DecidableEq R] (pi : Report X R) :
    X → X → Bool := fun a b => decide (pi a = pi b)

theorem kernelPattern_eq_iff {X : Type u} {R : Type v} [DecidableEq R]
    (pi pi' : Report X R) :
    kernelPattern pi = kernelPattern pi' ↔ ∀ a b, pi a = pi b ↔ pi' a = pi' b := by
  constructor
  · intro h a b
    have hb := congrFun (congrFun h a) b
    dsimp only [kernelPattern] at hb
    by_cases hp : pi a = pi b
    · rw [decide_eq_true hp] at hb
      exact ⟨fun _ => of_decide_eq_true hb.symm, fun _ => hp⟩
    · have hf : decide (pi a = pi b) = false := by simp [hp]
      rw [hf] at hb
      have hp' : ¬ pi' a = pi' b := fun hc => by rw [decide_eq_true hc] at hb; cases hb
      exact ⟨fun hc => absurd hc hp, fun hc => absurd hc hp'⟩
  · intro h; funext a b; dsimp only [kernelPattern]
    by_cases hp : pi a = pi b
    · rw [decide_eq_true hp, decide_eq_true ((h a b).mp hp)]
    · have hp' : ¬ pi' a = pi' b := fun hc => hp ((h a b).mpr hc)
      simp [hp, hp']

/-- Relational generalization, pushforward, and need-apartness. -/
def RelWitness {X : Type u} {R : Type v} {Q : Type w}
    (rr : On R) (rq : On Q) (pi : Report X R) (need : Demand X Q) : On X :=
  fun a b => rr (pi a) (pi b) ∧ ¬ rq (need a) (need b)

theorem relWitness_blocks_decoder {X : Type u} {R : Type v} {Q : Type w}
    {rr : On R} {rq : On Q} {pi : Report X R} {need : Demand X Q} {a b : X}
    (h : RelWitness rr rq pi need a b) (d : R → Q)
    (resp : ∀ r s, rr r s → rq (d r) (d s)) : ¬ ∀ x, d (pi x) = need x := by
  intro rec; apply h.2; rw [← rec a, ← rec b]; exact resp _ _ h.1

def NeedApart {X : Type u} {Q : Type w} (need : Demand X Q) : On X :=
  fun x y => need x ≠ need y

def Push {X : Type u} {R : Type v} (r : On X) (f : X → R) : On R :=
  fun u v => ∃ a b, r a b ∧ f a = u ∧ f b = v

theorem push_irrefl_iff_no_O {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) :
    Irrefl (Push (NeedApart need) pi) ↔ ∀ a b, ¬ O pi need a b := by
  constructor
  · intro hi a b hc
    exact hi (pi a) ⟨a, b, hc.2, rfl, hc.1.symm⟩
  · intro hno x hx
    rcases hx with ⟨a, b, hab, ha, hb⟩
    exact hno a b ⟨ha.trans hb.symm, hab⟩

/-- Empty-source refusal: no `O` pair exists, yet no `Unit → Empty` decoder exists. -/
def emptyReport : Report Fence.EmptyCarrier Unit := fun e => nomatch e
def emptyAnswer : Demand Fence.EmptyCarrier Fence.EmptyCarrier := id

theorem empty_source_no_O_and_no_factors :
    (¬ ∃ a b, O emptyReport emptyAnswer a b) ∧ ¬ Factors emptyReport emptyAnswer :=
  ⟨Fence.empty_no_witness _, fun ⟨d, _⟩ => Fence.no_report_in_empty ⟨d, trivial⟩⟩

/-- Law 5a: Cotransitive apartness ↔ transitive indistinguishability. -/
theorem sharing {α : Type} (r : α → α → Bool) :
    (∀ x y z, r x z = true → r x y = true ∨ r y z = true) ↔
    (∀ x y z, r x y = false → r y z = false → r x z = false) := by
  constructor
  · intro h x y z hxy hyz
    cases hxz : r x z with
    | false => rfl
    | true =>
      cases h x y z hxz with
      | inl h' => exact Bool.noConfusion (hxy.symm.trans h')
      | inr h' => exact Bool.noConfusion (hyz.symm.trans h')
  · intro h x y z hxz
    cases hxy : r x y with
    | true => exact Or.inl rfl
    | false =>
      cases hyz : r y z with
      | true => exact Or.inr rfl
      | false => exact Bool.noConfusion ((h x y z hxy hyz).symm.trans hxz)

/-- Law 5b: EK collapse law. -/
theorem ek_collapse (L : Nat → Nat → Nat) (u v x : Nat)
    (left : L x u = 0) (right : L x v = 0)
    (ek : L u v ≤ L (L x u) (L x v)) (rev : L 0 0 ≤ L u v) :
    L u v = L 0 0 := by
  rw [left, right] at ek; exact Nat.le_antisymm ek rev

/- Law 5c: Constructive finite decoding (`Fin n`, `DecidableEq C`, zero `Classical.choice`). -/
variable {C : Type} [DecidableEq C]

def codeAt {n : Nat} (c : Fin n → C) (seed : C) (i : Nat) : C :=
  if h : i < n then c ⟨i, h⟩ else seed

def demandAt {n : Nat} (d : Fin n → Bool) (i : Nat) : Bool :=
  if h : i < n then d ⟨i, h⟩ else false

def scanFrom (c : Nat → C) (d : Nat → Bool) (y : C) (k n : Nat) : Bool :=
  if _ : k < n then if c k = y then d k else scanFrom c d y (k + 1) n else false
termination_by n - k

theorem scanFrom_found (c : Nat → C) (d : Nat → Bool) (k x n : Nat)
    (hkx : k ≤ x) (hx : x < n) (quiet : ∀ i, k ≤ i → i < x → ¬ c i = c x) :
    scanFrom c d (c x) k n = d x := by
  unfold scanFrom
  have hkn : k < n := Nat.lt_of_le_of_lt hkx hx
  simp only [hkn, dite_true]
  by_cases hk : k = x
  · subst hk; simp
  · have hlt : k < x := Nat.lt_of_le_of_ne hkx hk
    have hne : ¬ c k = c x := quiet k (Nat.le_refl _) hlt
    simp only [hne, ite_false]
    exact scanFrom_found c d (k + 1) x n (Nat.succ_le_of_lt hlt) hx
      (fun i hik hix => quiet i (Nat.le_trans (Nat.le_succ k) hik) hix)
termination_by x - k

def finDecode {n : Nat} (c : Fin n → C) (d : Fin n → Bool) (y : C) : Bool :=
  scanFrom (codeAt c y) (demandAt d) y 0 n

theorem every_binary_demand_factors_iff_injective {n : Nat} (c : Fin n → C) :
    (∀ d : Fin n → Bool, Factors c d) ↔ Function.Injective c := by
  constructor
  · intro allD x y same
    let d : Fin n → Bool := fun z => decide (z = x)
    obtain ⟨δ, ag⟩ := allD d
    have h1 : δ (c x) = true := by simpa [d] using ag x
    have h2 : δ (c y) = decide (y = x) := by simpa [d] using ag y
    have hyx : y = x := by
      have : true = decide (y = x) := by rw [← h1, ← h2]; exact congrArg δ same
      simpa using this
    exact hyx.symm
  · intro inj d
    refine ⟨finDecode c d, fun x => ?_⟩
    have seed : codeAt c (c x) x.val = c x := by simp [codeAt, x.isLt]
    have quiet : ∀ i, 0 ≤ i → i < x.val → ¬ codeAt c (c x) i = codeAt c (c x) x.val := by
      intro i _ hix sameC
      have iLt : i < n := Nat.lt_trans hix x.isLt
      have red : c ⟨i, iLt⟩ = c x := by simpa [codeAt, iLt, seed] using sameC
      exact Nat.ne_of_lt hix (congrArg Fin.val (inj red))
    have found := scanFrom_found (codeAt c (c x)) (demandAt d) 0 x.val n (Nat.zero_le _) x.isLt quiet
    have read : demandAt d x.val = d x := by simp [demandAt, x.isLt]
    simpa [finDecode, seed, read] using found

theorem binary_retains_iff_injective {X Y : Type} [DecidableEq X] (p : X → Y) :
    (∀ q : X → Bool, Retains p q) ↔ Function.Injective p := by
  constructor
  · intro h x y e; simpa using h (fun u => decide (x = u)) x y e
  · intro h q x y e; exact congrArg q (h e)

/-- Classical completion: quarantined so constructive proofs remain axiom-clean. -/

theorem total_factorization {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) :
    Factors pi need ↔ FiberConstant pi need ∧ ((∀ r, ∃ x, pi x = r) ∨ Nonempty Q) := by
  classical
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨fiberConstant_of_factors ⟨d, hd⟩, ?_⟩
    by_cases hq : Nonempty Q
    · exact Or.inr hq
    · exact Or.inl fun r => (hq ⟨d r⟩).elim
  · rintro ⟨hfc, hne⟩
    have g : ∀ r, ∃ q, ∀ x, pi x = r → need x = q := by
      intro r
      by_cases ex : ∃ x, pi x = r
      · obtain ⟨x, hx⟩ := ex
        exact ⟨need x, fun u hu => hfc u x (hu.trans hx.symm)⟩
      · obtain ⟨q⟩ := hne.resolve_left fun s => ex (s r)
        exact ⟨q, fun x hx => (ex ⟨x, hx⟩).elim⟩
    exact ⟨fun r => Classical.choose (g r),
           fun x => (Classical.choose_spec (g (pi x)) x rfl).symm⟩

theorem factors_iff_fiberConstant {X : Type u} {R : Type v} {Q : Type w} [Nonempty Q]
    (pi : Report X R) (need : Demand X Q) :
    Factors pi need ↔ FiberConstant pi need :=
  ⟨fun h => (total_factorization pi need).mp h |>.1,
   fun h => (total_factorization pi need).mpr ⟨h, Or.inr inferInstance⟩⟩

theorem no_O_iff_fiberConstant {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) :
    (∀ a b, ¬ O pi need a b) ↔ FiberConstant pi need := by
  classical
  constructor
  · intro h a b hab
    by_cases hn : need a = need b
    · exact hn
    · exact absurd ⟨hab, hn⟩ (h a b)
  · intro h a b ho; exact ho.2 (h a b ho.1)

theorem factors_congr_kernel {X : Type u} {R : Type v} {R' : Type z} {Q : Type w} [Nonempty Q]
    (need : Demand X Q) {pi : Report X R} {pi' : Report X R'}
    (h : ∀ a b, pi a = pi b ↔ pi' a = pi' b) :
    Factors pi need ↔ Factors pi' need := by
  rw [factors_iff_fiberConstant, factors_iff_fiberConstant]
  exact ⟨fun fc a b e => fc a b ((h a b).mpr e), fun fc a b e => fc a b ((h a b).mp e)⟩

theorem free_or_paid {X : Type u} {R : Type v} {Q : Type w} [Nonempty Q]
    (pi : Report X R) (need : Demand X Q) :
    Factors pi need ∨ ExistsPair pi need := by
  classical
  by_cases h : Factors pi need
  · exact Or.inl h
  · right
    refine Classical.byContradiction fun hno => h ?_
    exact (factors_iff_fiberConstant pi need).mpr
      ((no_O_iff_fiberConstant pi need).mp (fun a b ho => hno ⟨a, b, ho⟩))

end Kernel

/-! ## 3. `AlephCore.Dual` — Lift-Forget Normal Form & Additive Difference Layer (IR-2) -/

namespace Dual

open Kernel

universe u v w

/-! ### 3a. Free Lift-Forget Word Algebra -/
namespace Words
section LiftForget
variable {X : Type} (L F : X → X)

theorem inject (h : ∀ x, F (L x) = x) {x y : X} (e : L x = L y) : x = y :=
  (h x).symm.trans ((congrArg F e).trans (h y))

theorem invert (h : ∀ x, F (L x) = x) (i : ∀ a b, F a = F b → a = b) :
    ∀ y, L (F y) = y := fun y => i _ _ (h (F y))

theorem loss (h : ∀ x, F (L x) = x) (a : X) (g : ∀ x, L x ≠ a) :
    ∃ b, b ≠ a ∧ F b = F a := ⟨L (F a), g (F a), h (F a)⟩

def iter (f : X → X) (x : X) : Nat → X
  | 0 => x
  | n + 1 => f (iter f x n)

theorem infiniteOrbit (h : ∀ x, F (L x) = x) (a : X) (g : ∀ x, L x ≠ a)
    (m n : Nat) (e : iter L a m = iter L a n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact (g _ e.symm).elim
  | succ m ih =>
    cases n with
    | zero => exact (g _ e).elim
    | succ n => exact congrArg Nat.succ (ih n (inject L F h e))

inductive Op where | up | down
abbrev NF := Nat × Nat

def eval : List Op → X → X
  | [], x => x
  | .up :: w, x => L (eval w x)
  | .down :: w, x => F (eval w x)

def push : Op → NF → NF
  | .up, (m, n) => (m + 1, n)
  | .down, (0, n) => (0, n + 1)
  | .down, (m + 1, n) => (m, n)

def norm (w : List Op) : NF := w.foldr push (0, 0)
def read (x : X) (p : NF) : X := iter L (iter F x p.2) p.1

theorem sound (h : ∀ x, F (L x) = x) (w : List Op) (x : X) :
    eval L F w x = read L F x (norm w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change eval L F (a :: w) x = read L F x (push a (norm w))
    cases a with
    | up => exact congrArg L ih
    | down =>
      rw [eval, ih]
      obtain ⟨m, n⟩ := norm w
      cases m with
      | zero => rfl
      | succ m => exact h _

theorem freeEval (w : List Op) :
    eval (push .up) (push .down) w (0, 0) = norm w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> exact congrArg _ ih

theorem allModels (u v : List Op) :
    norm u = norm v ↔ ∀ (Y : Type) (l f : Y → Y), (∀ x, f (l x) = x) →
      ∀ x, eval l f u x = eval l f v x := by
  constructor
  · intro e Y l f h x; rw [sound l f h, sound l f h, e]
  · intro h
    exact (freeEval u).symm.trans
      ((h NF (push .up) (push .down) (fun _ => rfl) (0, 0)).trans (freeEval v))

theorem noCoarsest (q : Bool × NF → X)
    (identity : ∀ i j : Bool × NF, i.1 = j.1 → q i = q j)
    (swap : ∀ i j : Bool × NF,
      (i.1 ^^ decide ((i.2.1 + i.2.2) % 2 = 1)) =
      (j.1 ^^ decide ((j.2.1 + j.2.2) % 2 = 1)) → q i = q j) :
    q (false, 0, 0) = q (true, 0, 0) :=
  (identity (false, 0, 0) (false, 1, 0) rfl).trans (swap (false, 1, 0) (true, 0, 0) rfl)

inductive Term (X : Type) where
  | left | right | lit (x : X) | lift (t : Term X) | forget (t : Term X)

def value (x y : X) : Term X → X
  | .left => x | .right => y | .lit z => z
  | .lift t => L (value x y t) | .forget t => F (value x y t)

theorem unary (t : Term X) :
    (∀ x y z, value L F x y t = value L F x z t) ∨
    (∀ x y z, value L F y x t = value L F z x t) := by
  induction t with
  | left | lit => exact .inl fun _ _ _ => rfl
  | right => exact .inr fun _ _ _ => rfl
  | lift _ ih => exact ih.imp (fun h x y z => congrArg L (h x y z)) (fun h x y z => congrArg L (h x y z))
  | forget _ ih => exact ih.imp (fun h x y z => congrArg F (h x y z)) (fun h x y z => congrArg F (h x y z))

theorem noPair (t : Term X) (a b : X) (d : a ≠ b)
    (inj : ∀ x y u v, value L F x y t = value L F u v t → x = u ∧ y = v) : False := by
  cases unary L F t with
  | inl h => exact d (inj _ _ _ _ (h a a b)).2
  | inr h => exact d (inj _ _ _ _ (h a a b)).1

end LiftForget
end Words

/-! ### 3b. Difference Observer (`Observer`, `U`, `L`) -/

structure Observer (X : Type u) (A : Type v) where
  delta : X → X → A
  zero : A → Prop
  refl : ∀ x, zero (delta x x)
  symm : ∀ a b, zero (delta a b) → zero (delta b a)
  trans : ∀ a b c, zero (delta a b) → zero (delta b c) → zero (delta a c)

def Observer.ZeroRel {X : Type u} {A : Type v} (obs : Observer X A) : On X :=
  fun a b => obs.zero (obs.delta a b)

def Observer.zeroSetoid {X : Type u} {A : Type v} (obs : Observer X A) : Setoid X where
  r := obs.ZeroRel
  iseqv := ⟨obs.refl, fun h => obs.symm _ _ h, fun h₁ h₂ => obs.trans _ _ _ h₁ h₂⟩

/-- `U`: forget differences to the quotient class report. -/
def Observer.classReport {X : Type u} {A : Type v} (obs : Observer X A) :
    Report X (Quotient (obs.zeroSetoid)) :=
  fun x => Quotient.mk obs.zeroSetoid x

theorem Observer.classReport_decode_iff {X : Type u} {A : Type v} {Q : Type w}
    (obs : Observer X A) (need : Demand X Q) :
    Factors obs.classReport need ↔ ∀ a b, obs.ZeroRel a b → need a = need b := by
  constructor
  · rintro ⟨d, hd⟩ a b hab
    exact (hd a).symm.trans ((congrArg d (Quotient.sound hab)).trans (hd b))
  · intro h; exact ⟨Quotient.lift need (fun a b hab => h a b hab), fun _ => rfl⟩

/-- `L`: lift any report into a pair-difference observer. -/
def Observer.ofReport {X : Type u} {R : Type v} (pi : Report X R) : Observer X (R × R) where
  delta a b := (pi a, pi b)
  zero p := p.1 = p.2
  refl _ := rfl
  symm _ _ h := h.symm
  trans _ _ _ h₁ h₂ := h₁.trans h₂

theorem UL_factors {X : Type u} {R : Type v} {Q : Type w} [Nonempty Q]
    (pi : Report X R) (need : Demand X Q) :
    Factors pi need ↔ Factors (Observer.ofReport pi).classReport need := by
  rw [factors_iff_fiberConstant, Observer.classReport_decode_iff]; rfl

theorem LU_same_decode {X : Type u} {A : Type v} {Q : Type w}
    (obs obs' : Observer X A) (h : ∀ a b, obs.ZeroRel a b ↔ obs'.ZeroRel a b)
    (need : Demand X Q) :
    Factors obs.classReport need ↔ Factors obs'.classReport need := by
  rw [Observer.classReport_decode_iff, Observer.classReport_decode_iff]
  exact ⟨fun hc a b e => hc a b ((h a b).mpr e), fun hc a b e => hc a b ((h a b).mp e)⟩

def obsId : Observer Bool Int where
  delta a b := if a = b then 0 else 1
  zero z := z = 0
  refl _ := by simp
  symm a b h := by by_cases e : a = b <;> simp_all
  trans a b c h₁ h₂ := by
    by_cases e₁ : a = b
    · by_cases e₂ : b = c <;> simp_all
    · simp_all

def obsDouble : Observer Bool Int where
  delta a b := 2 * (if a = b then 0 else 1)
  zero z := z = 0
  refl _ := by simp
  symm a b h := by by_cases e : a = b <;> simp_all
  trans a b c h₁ h₂ := by
    by_cases e₁ : a = b
    · by_cases e₂ : b = c <;> simp_all
    · simp_all

theorem LU_not_injective :
    ∃ obs obs' : Observer Bool Int,
      (∀ a b, obs.ZeroRel a b ↔ obs'.ZeroRel a b) ∧ obs.delta ≠ obs'.delta := by
  refine ⟨obsId, obsDouble, ?_, ?_⟩
  · intro a b; by_cases e : a = b <;> simp [Observer.ZeroRel, obsId, obsDouble, e]
  · intro h; have := congrFun (congrFun h false) true; simp [obsId, obsDouble] at this

/-! ### 3c. Cycle Period, Anchoring, and the IR-1 vs. IR-2 Separation Witness -/

namespace Cycle
def src (e : Fin 3) : Fin 3 := e
def tgt : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩

abbrev C0 := Fin 3 → Int
abbrev C1 := Fin 3 → Int

def d0 (f : C0) : C1 := fun e => f (tgt e) - f (src e)
def d0twice (f : C0) : C1 := fun e => 2 * d0 f e
def period (g : C1) : Int := g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩
def IsExact (g : C1) : Prop := ∃ f : C0, d0 f = g

theorem period_comp_d0_zero (f : C0) : period (d0 f) = 0 := by
  dsimp [period, d0, src, tgt]; omega

theorem exact_iff_period_zero (g : C1) : IsExact g ↔ period g = 0 := by
  constructor
  · rintro ⟨f, rfl⟩; exact period_comp_d0_zero f
  · intro h
    let f : C0 := fun
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => g ⟨0, by decide⟩
      | ⟨2, _⟩ => g ⟨0, by decide⟩ + g ⟨1, by decide⟩
    refine ⟨f, funext fun e => ?_⟩
    match e with
    | ⟨0, _⟩ | ⟨1, _⟩ => dsimp [d0, src, tgt, f]; omega
    | ⟨2, _⟩ => dsimp [d0, src, tgt, f]; dsimp [period] at h; omega

def twistedOneCochain : C1 := fun e => if e.val = 0 then 1 else 0

theorem nonzero_period_not_exact :
    period twistedOneCochain ≠ 0 ∧ ¬ IsExact twistedOneCochain :=
  ⟨by decide, fun h => (by decide : period twistedOneCochain ≠ 0) ((exact_iff_period_zero _).mp h)⟩

structure GluingReceipt where
  localGreen : Bool
  globalBoundary : Int
  globallyGreen : Bool
  authority : AuthorityEffect
  deriving DecidableEq, Repr

def certifyGluing (g : C1) : GluingReceipt :=
  ⟨true, period g, decide (period g = 0), .none⟩

theorem globallyGreen_iff_exact (g : C1) :
    (certifyGluing g).globallyGreen = true ↔ IsExact g := by
  simpa only [certifyGluing, decide_eq_true_eq] using (exact_iff_period_zero g).symm

theorem d0_eq_iff_const_shift (f g : C0) :
    d0 f = d0 g ↔ ∃ c : Int, ∀ v : Fin 3, f v = g v + c := by
  constructor
  · intro h
    refine ⟨f ⟨0, by decide⟩ - g ⟨0, by decide⟩, fun v => ?_⟩
    have h0 := congrFun h ⟨0, by decide⟩
    have h1 := congrFun h ⟨1, by decide⟩
    have h2 := congrFun h ⟨2, by decide⟩
    dsimp only [d0, src, tgt] at h0 h1 h2
    match v with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => omega
  · rintro ⟨c, hc⟩; funext e; dsimp only [d0]; rw [hc (tgt e), hc (src e)]; omega

theorem unanchored_nonunique : ∃ f g : C0, d0 f = d0 g ∧ f ≠ g := by
  refine ⟨fun _ => 0, fun _ => 1, funext fun _ => by simp [d0], fun h => ?_⟩
  have := congrFun h ⟨0, by decide⟩; exact absurd this (by decide)

theorem anchor_unique (f g : C0) (hd : d0 f = d0 g)
    (h0 : f ⟨0, by decide⟩ = g ⟨0, by decide⟩) : f = g := by
  obtain ⟨c, hc⟩ := (d0_eq_iff_const_shift f g).mp hd
  have hcz : c = 0 := by have := hc ⟨0, by decide⟩; omega
  subst hcz; funext v; have := hc v; omega

theorem d0_d0twice_same_kernel (f g : C0) : d0 f = d0 g ↔ d0twice f = d0twice g := by
  constructor
  · intro h; funext e; dsimp only [d0twice]; rw [congrFun h e]
  · intro h; funext e; have he := congrFun h e; dsimp only [d0twice] at he; omega

def liftF : C0 := fun v => (v.val : Int)
def witnessG : C1 := d0 liftF

theorem witnessG_not_through_d0twice : ¬ ∃ f : C0, d0twice f = witnessG := by
  rintro ⟨f, hf⟩
  have h0 := congrFun hf ⟨0, by decide⟩
  dsimp only [d0twice, witnessG, d0, liftF, tgt, src] at h0; omega

/-- **The IR-1 / IR-2 Separation Theorem**: identical demand-side kernel content does not
determine additive point-lifting. -/
theorem ir1_does_not_determine_ir2 :
    (∀ need : C0 → Int, Factors d0 need ↔ Factors d0twice need) ∧
    (∃ g : C1, (∃ f : C0, d0 f = g) ∧ ¬ ∃ f : C0, d0twice f = g) :=
  ⟨fun need => factors_congr_kernel need d0_d0twice_same_kernel,
   ⟨witnessG, ⟨liftF, rfl⟩, witnessG_not_through_d0twice⟩⟩

end Cycle
end Dual
end AlephCore

/-! ## Axiom census (named subset; see header Terms) -/

#print axioms AlephCore.Kernel.O_blocks_factors
#print axioms AlephCore.Kernel.total_factorization
#print axioms AlephCore.Kernel.free_or_paid
