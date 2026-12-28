import Init.Grind
import Aleph.«0.4.4.0.97.PresentationDescent»
import Aleph.«1.1.0.0.28.FiniteHermitianization»
import WitnessedDifference.UniversalImageDescent
import WitnessedDifference.FaithfulRepresentation

namespace FiniteToContinuum.CyclotomicCharts

open Lean.Grind
set_option autoImplicit false

/-- An integral polynomial in one named scalar, using ring syntax. -/
inductive Term | int (a : Int) | var | add (a b : Term) | mul (a b : Term) | neg (a : Term)

section
variable {R S T : Type} [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def eval (x : R) : Term → R
  | .int k => (k:R)
  | .var => x
  | .add p q => eval x p + eval x q
  | .mul p q => eval x p * eval x q
  | .neg p => -eval x p

def sub (p : Term) : Term → Term
  | .int k => .int k
  | .var => p
  | .add a b => .add (sub p a) (sub p b)
  | .mul a b => .mul (sub p a) (sub p b)
  | .neg a => .neg (sub p a)

theorem eval_sub (p q : Term) (x : R) : eval x (sub p q) = eval (eval x p) q := by
  induction q <;> simp_all [sub,eval]

def power : Nat → Term
  | 0 => .int 1
  | n+1 => .mul (power n) .var

theorem eval_power (x : R) (n : Nat) : eval x (power n)=x^n := by
  induction n with
  | zero => simp only [power,eval,Semiring.pow_zero]; exact Ring.intCast_one
  | succ n ih => simp only [power,eval,ih,Semiring.pow_succ]

/-- Subring of the product of the copies of R indexed by the chosen embeddings.
The witness says that every coordinate is the same integral polynomial in the root. -/
def Chart (z : S → R) := { f : S → R // ∃ p, ∀ s, f s = eval (z s) p }

def repr (z : S → R) (p : Term) : Chart z := ⟨fun s => eval (z s) p,⟨p,fun _ => rfl⟩⟩

private theorem eqChart {z : S → R} {a b : Chart z} (e : ∀ s, a.val s=b.val s) : a=b :=
  Subtype.ext (funext e)

instance {z : S → R} : Add (Chart z) := ⟨fun a b => ⟨fun s => a.val s+b.val s,by
  obtain ⟨u,hu⟩ := a.property; obtain ⟨v,hv⟩ := b.property
  exact ⟨.add u v,fun s => by simp only [eval,hu,hv]⟩⟩⟩
instance {z : S → R} : Mul (Chart z) := ⟨fun a b => ⟨fun s => a.val s*b.val s,by
  obtain ⟨u,hu⟩ := a.property; obtain ⟨v,hv⟩ := b.property
  exact ⟨.mul u v,fun s => by simp only [eval,hu,hv]⟩⟩⟩
instance {z : S → R} : Neg (Chart z) := ⟨fun a => ⟨fun s => -a.val s,by
  obtain ⟨u,hu⟩ := a.property; exact ⟨.neg u,fun s => congrArg Neg.neg (hu s)⟩⟩⟩
instance {z : S → R} : Sub (Chart z) := ⟨fun a b => a + -b⟩

def natural (z : S → R) (n : Nat) : Chart z :=
  ⟨fun _ => (n:R),⟨.int (n:Int),fun _ => (Ring.intCast_natCast n).symm⟩⟩
instance {z : S → R} (n : Nat) : OfNat (Chart z) n := ⟨natural z n⟩
private def raised {z : S → R} (a : Chart z) : Nat → Chart z
  | 0 => 1
  | n+1 => raised a n * a

instance chartRing {z : S → R} : CommRing (Chart z) where
  natCast := ⟨natural z⟩
  intCast := ⟨fun i => repr z (.int i)⟩
  nsmul := ⟨fun n a => natural z n * a⟩
  zsmul := ⟨fun i a => repr z (.int i) * a⟩
  npow := ⟨raised⟩
  add_assoc a b c := eqChart (fun i => Semiring.add_assoc _ _ _)
  add_comm a b := eqChart (fun i => Semiring.add_comm _ _)
  add_zero a := eqChart (fun i => by change a.val i + ((0:Nat):R) = _; rw [Semiring.natCast_zero,Semiring.add_zero])
  neg_add_cancel a := eqChart (fun i => by change -a.val i+a.val i=((0:Nat):R); rw [Ring.neg_add_cancel,Semiring.natCast_zero])
  mul_assoc a b c := eqChart (fun i => Semiring.mul_assoc _ _ _)
  mul_comm a b := eqChart (fun i => CommSemiring.mul_comm _ _)
  mul_one a := eqChart (fun i => by change a.val i * ((1:Nat):R) = _; rw [Semiring.natCast_one,Semiring.mul_one])
  one_mul a := eqChart (fun i => by change ((1:Nat):R) * a.val i = _; rw [Semiring.natCast_one,Semiring.one_mul])
  left_distrib a b c := eqChart (fun i => Semiring.left_distrib _ _ _)
  right_distrib a b c := eqChart (fun i => Semiring.right_distrib _ _ _)
  zero_mul a := eqChart (fun i => by change ((0:Nat):R) * a.val i = ((0:Nat):R); rw [Semiring.natCast_zero,Semiring.zero_mul])
  mul_zero a := eqChart (fun i => by change a.val i * ((0:Nat):R) = ((0:Nat):R); rw [Semiring.natCast_zero,Semiring.mul_zero])
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := eqChart (fun _ => by change ((n+1:Nat):R)=(n:R)+((1:Nat):R); rw [Semiring.natCast_succ,Semiring.natCast_one])
  ofNat_eq_natCast _ := rfl
  sub_eq_add_neg _ _ := rfl
  intCast_neg i := eqChart (fun _ => Ring.intCast_neg i)
  intCast_ofNat n := eqChart (fun _ => Ring.intCast_natCast n)
  zsmul_natCast_eq_nsmul n a := eqChart (fun i => by change (((n:Int):R) * a.val i) = (n:R) * a.val i; rw [Ring.intCast_natCast])
  neg_zsmul k a := eqChart (fun i => by change (((-k:Int):R)*a.val i) = -( (k:R)*a.val i); rw [Ring.intCast_neg,Ring.neg_mul])

/-- Substitution along the map of embeddings, with an integral polynomial witness
for the image of the generator. The polynomial is never chosen from a quotient. -/
def pull {z : S → R} {w : T → R} (f : T → S) (p : Term)
    (root : ∀ i, z (f i) = eval (w i) p) (a : Chart z) : Chart w :=
  ⟨fun i => a.val (f i),by
    obtain ⟨q,hq⟩ := a.property
    exact ⟨sub p q,fun i => (hq _).trans (by rw [eval_sub,root])⟩⟩

theorem pull_ring {z : S → R} {w : T → R} (f : T → S) (p : Term)
    (root : ∀ i, z (f i)=eval (w i) p) :
    let F := pull f p root
    F 0=0 ∧ F 1=1 ∧ (∀ a b, F (a+b)=F a+F b) ∧
      (∀ a b, F (a*b)=F a*F b) ∧ ∀ a, F (-a)= -F a :=
  ⟨eqChart (fun _ => rfl),eqChart (fun _ => rfl),fun _ _ => eqChart (fun _ => rfl),
   fun _ _ => eqChart (fun _ => rfl),fun _ => eqChart (fun _ => rfl)⟩

theorem pull_injective {z : S → R} {w : T → R} (f : T → S) (p : Term)
    (root : ∀ i, z (f i)=eval (w i) p) (onto : ∀ j, ∃ i, f i=j)
    (a b : Chart z) (h : pull f p root a=pull f p root b) : a=b := by
  apply eqChart; intro j; obtain ⟨i,rfl⟩ := onto j
  exact congrArg (fun x : Chart w => x.val i) h


def Roots (R : Type) [CommRing R] (n : Nat) :=
  {x : R // ∀ k : Nat, x^k=1 ↔ n ∣ k}

abbrev Cyclotomic (R : Type) [CommRing R] (n : Nat) :=
  Chart (fun x : Roots R n => x.val)

private theorem powMul (x : R) (a b : Nat) : (x^a)^b=x^(a*b) := by
  induction b with
  | zero => simp only [Nat.mul_zero,Semiring.pow_zero]
  | succ b ih => rw [Semiring.pow_succ,ih,Nat.mul_succ,Semiring.pow_add]

def restrictRoot {n k : Nat} (hk : 0<k) (x : Roots R (k*n)) : Roots R n :=
  ⟨x.val^k,fun m => by rw [powMul,x.property,Nat.mul_dvd_mul_iff_left hk]⟩

def includeOrder (n k : Nat) (hk : 0<k) : Cyclotomic R n → Cyclotomic R (k*n) :=
  pull (restrictRoot hk) (power k) (fun i => (eval_power i.val k).symm)

theorem inclusion_injective (n k : Nat) (hk : 0<k)
    (liftRoot : ∀ y : Roots R n, ∃ x : Roots R (k*n), restrictRoot hk x=y)
    {a b : Cyclotomic R n} (h : includeOrder n k hk a=includeOrder n k hk b) : a=b :=
  pull_injective _ _ _ liftRoot a b h

def unitRoot {n a} (ha : Nat.Coprime n a) (x : Roots R n) : Roots R n :=
  ⟨x.val^a,fun k => by
    rw [powMul,x.property]
    exact ⟨ha.dvd_of_dvd_mul_left,fun h => Nat.dvd_trans h (Nat.dvd_mul_left k a)⟩⟩

def galois {n a} (ha : Nat.Coprime n a) : Cyclotomic R n → Cyclotomic R n :=
  pull (unitRoot ha) (power a) (fun i => (eval_power i.val a).symm)

private theorem inverseRoot {n a b k} (ha : Nat.Coprime n a) (hb : Nat.Coprime n b)
    (inv : b*a=1+n*k) (x : Roots R n) : unitRoot ha (unitRoot hb x)=x := by
  apply Subtype.ext
  change (x.val^b)^a=x.val
  rw [powMul,inv,Semiring.pow_add,Semiring.pow_one,←powMul,
    (x.property n).mpr (Nat.dvd_refl _),Semiring.one_pow,Semiring.mul_one]

theorem galois_inverse {n a b k} (ha : Nat.Coprime n a) (hb : Nat.Coprime n b)
    (inv : a*b=1+n*k) (z : Cyclotomic R n) :
    galois ha (galois hb z)=z ∧ galois hb (galois ha z)=z :=
  ⟨eqChart (fun x => congrArg z.val (inverseRoot hb ha inv x)),
   eqChart (fun x => congrArg z.val (inverseRoot ha hb ((Nat.mul_comm _ _).trans inv) x))⟩

theorem galois_inclusion {n k a} (hk : 0<k) (ha : Nat.Coprime n a)
    (hb : Nat.Coprime (k*n) a) (z : Cyclotomic R n) :
    galois hb (includeOrder n k hk z) = includeOrder n k hk (galois ha z) := by
  apply eqChart; intro x; apply congrArg z.val; apply Subtype.ext
  change (x.val^a)^k=(x.val^k)^a
  rw [powMul,powMul]
  exact congrArg (fun k : Nat => x.val^k) (Nat.mul_comm a k)

/-- Root relation for the real quadratic subring on the eighth-root chart. -/
def SquareTwo (R : Type) [CommRing R] := {x : R // x*x=2}
abbrev SqrtTwo (R : Type) [CommRing R] := Chart (fun x : SquareTwo R => x.val)
def realGenerator : Term := .add .var (power 7)
def realAtEight (h : ∀ x : Roots R 8, eval x.val realGenerator * eval x.val realGenerator=2) :
    Roots R 8 → SquareTwo R := fun x => ⟨_,h x⟩
def realInclusion (h : ∀ x : Roots R 8, eval x.val realGenerator * eval x.val realGenerator=2) :
    SqrtTwo R → Cyclotomic R 8 := pull (realAtEight h) realGenerator (fun _ => rfl)

def integerChart (z : S → R) (k : Int) : Chart z := repr z (.int k)

theorem integerChart_injective (z : S → R) (s : S)
    (charZero : ∀ i j : Int, (i:R)=(j:R) → i=j) (i j : Int)
    (h : integerChart z i=integerChart z j) : i=j :=
  charZero i j (congrArg (fun a : Chart z => a.val s) h)

/-- At a chosen exact phase, the chart evaluates in the common scalar host. -/
def atRoot {z : S → R} (i : S) (a : Chart z) := a.val i

theorem atRoot_ring {z : S → R} (i : S) :
    atRoot (z:=z) i 0=0 ∧ atRoot (z:=z) i 1=1 ∧
    (∀ a b : Chart z, atRoot i (a+b)=atRoot i a+atRoot i b) ∧
    ∀ a b : Chart z, atRoot i (a*b)=atRoot i a*atRoot i b :=
  ⟨Semiring.natCast_zero,Semiring.natCast_one,fun _ _ => rfl,fun _ _ => rfl⟩



local instance : Std.Associative ((·+·) : R → R → R) := ⟨Semiring.add_assoc⟩
local instance : Std.Commutative ((·+·) : R → R → R) := ⟨Semiring.add_comm⟩

private theorem minusOneOfSquare (domain : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (y : R) (sq : y*y=1) (ne : y≠1) : y= -1 := by
  have h : (y+1)*(y-1)=0 := by
    rw [Ring.sub_eq_add_neg,Semiring.right_distrib,Semiring.left_distrib,
      sq,Ring.mul_neg,Semiring.mul_one,Semiring.one_mul]
    calc
      _ = (1 + -(1:R)) + (-y+y) := by ac_rfl
      _ = _ := by rw [AddCommGroup.add_neg_cancel,Ring.neg_add_cancel,Semiring.add_zero]
  rcases domain _ _ h with h|h
  · apply (AddCommGroup.add_left_inj (1:R)).mp
    rw [h,Ring.neg_add_cancel]
  · exact False.elim (ne (AddCommGroup.sub_eq_zero_iff.mp h))

theorem fourth_of_eighth (domain : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (x : Roots R 8) : x.val^4= -1 := by
  apply minusOneOfSquare domain
  · rw [←Semiring.pow_add]; exact (x.property 8).mpr (Nat.dvd_refl _)
  · intro h; exact (by decide : ¬8 ∣ 4) ((x.property 4).mp h)

theorem sqrtTwo_relation (domain : ∀ a b : R, a*b=0 → a=0 ∨ b=0) (x : Roots R 8) :
    eval x.val realGenerator * eval x.val realGenerator=2 := by
  let u := x.val
  have eighth : u^8=1 := (x.property 8).mpr (Nat.dvd_refl _)
  have fourth : u^4= -1 := fourth_of_eighth domain x
  have fourteen : (u^14 : R)= -(u^2 : R) := by
    change u^(2+4+8) = _
    rw [Semiring.pow_add,eighth,Semiring.mul_one,Semiring.pow_add,fourth,Ring.mul_neg,Semiring.mul_one]
  simp only [realGenerator,eval,eval_power]
  change (u+u^7)*(u+u^7)=2
  rw [Semiring.right_distrib,Semiring.left_distrib,Semiring.left_distrib]
  have sq : u*u=u^2 := by rw [Semiring.pow_succ,Semiring.pow_one]
  have e : u^7*u=1 := (Semiring.pow_succ u 7).symm.trans eighth
  have f : u*u^7=1 := (CommRing.mul_comm _ _).trans e
  rw [sq,e,f,←Semiring.pow_add,fourteen]
  calc
    _ = (u^2 + -(u^2)) + ((1:R)+1) := by ac_rfl
    _ = _ := by rw [AddCommGroup.add_neg_cancel,AddCommMonoid.zero_add]; exact (Semiring.ofNat_succ 1).symm

/-- Every dyadic step is the divisibility inclusion with k=2. -/
def dyadic (n : Nat) : Cyclotomic R (2^n) → Cyclotomic R (2^(n+1)) := by
  rw [Nat.pow_succ,Nat.mul_comm]
  exact includeOrder (2^n) 2 (by decide)



open WitnessedDifference.FiniteHermitianization

/-- Host data for the chosen characteristic-zero field. The fraction equation
gives the image of each reduced rational denominator exactly. -/
structure RationalHost (R : Type) [CommRing R] where
  ofQ : Q → R
  injective : ∀ q r, ofQ q=ofQ r → q=r
  zero : ofQ 0=0
  one : ofQ 1=1
  add : ∀ q r, ofQ (q+r)=ofQ q+ofQ r
  mul : ∀ q r, ofQ (q*r)=ofQ q*ofQ r
  fraction : ∀ r : RawRat, (r.den.toNat:R)*ofQ (Q.mk r)=(r.num:R)

/-- Invert the ordinary positive denominators in the integral chart. -/
def Rationalized (z : S → R) :=
  { f : S → R // ∃ d : Nat, 0<d ∧ ∃ a : Chart z, ∀ s, (d:R)*f s=a.val s }

def toRationalized {z : S → R} (a : Chart z) : Rationalized z :=
  ⟨a.val,⟨1,by decide,a,fun s => by rw [Semiring.natCast_one,Semiring.one_mul]⟩⟩

def rationalInclusion (z : S → R) (h : RationalHost R) (q : Q) : Rationalized z :=
  ⟨fun _ => h.ofQ q,by
    induction q using Quotient.inductionOn with
    | _ r => exact ⟨r.den.toNat,by have := r.den_pos; omega,integerChart z r.num,fun _ => h.fraction r⟩⟩

theorem rational_injective (z : S → R) (i : S) (h : RationalHost R) (q r : Q)
    (eq : rationalInclusion z h q=rationalInclusion z h r) : q=r :=
  h.injective q r (congrArg (fun a : Rationalized z => a.val i) eq)

local instance : Std.Associative ((·*·) : R → R → R) := ⟨Semiring.mul_assoc⟩
local instance : Std.Commutative ((·*·) : R → R → R) := ⟨CommRing.mul_comm⟩

instance {z : S → R} : Add (Rationalized z) := ⟨fun f g => ⟨fun s => f.val s+g.val s,by
  obtain ⟨d,hd,a,ha⟩ := f.property
  obtain ⟨k,hk,b,hb⟩ := g.property
  refine ⟨d*k,Nat.mul_pos hd hk,natural z k * a + natural z d * b,?_⟩
  intro s; change ((d*k:Nat):R)*(f.val s+g.val s)=(k:R)*a.val s+(d:R)*b.val s
  rw [Semiring.natCast_mul,Semiring.left_distrib,←ha,←hb]; ac_rfl⟩⟩

instance {z : S → R} : Mul (Rationalized z) := ⟨fun f g => ⟨fun s => f.val s*g.val s,by
  obtain ⟨d,hd,a,ha⟩ := f.property
  obtain ⟨k,hk,b,hb⟩ := g.property
  refine ⟨d*k,Nat.mul_pos hd hk,a*b,?_⟩
  intro s; change ((d*k:Nat):R)*(f.val s*g.val s)=a.val s*b.val s
  rw [Semiring.natCast_mul,←ha,←hb]; ac_rfl⟩⟩

instance {z : S → R} : Neg (Rationalized z) := ⟨fun f => ⟨fun s => -f.val s,by
  obtain ⟨d,hd,a,ha⟩ := f.property
  exact ⟨d,hd,-a,fun s => by change (d:R)* -f.val s= -a.val s; rw [Ring.mul_neg,ha]⟩⟩⟩

theorem rational_maps (z : S → R) (h : RationalHost R) :
    (∀ q r, rationalInclusion z h (q+r)=rationalInclusion z h q+rationalInclusion z h r) ∧
    (∀ q r, rationalInclusion z h (q*r)=rationalInclusion z h q*rationalInclusion z h r) ∧
    (∀ a b : Chart z, toRationalized (a+b)=toRationalized a+toRationalized b) ∧
    ∀ a b : Chart z, toRationalized (a*b)=toRationalized a*toRationalized b :=
  ⟨fun q r => Subtype.ext (funext (fun _ => h.add q r)),fun q r => Subtype.ext (funext (fun _ => h.mul q r)),
   fun _ _ => Subtype.ext rfl,fun _ _ => Subtype.ext rfl⟩


open WitnessedDifference.UniversalImageDescent WitnessedDifference.FaithfulRepresentation
open OmegaCodex.Presentation

def sourceSystem {X Y : Type} (q : X → Y) (p : X → Prop) : System Y :=
  ⟨X,p,q⟩
def reportSystem {X Y : Type} (q : X → Y) (p : X → Prop) : System Y :=
  ⟨Y,allAlong q p,id⟩

private def reportTransport {X Y : Type} (q : X → Y) (p : X → Prop)
    (pick : Y → X) (sectionLaw : ∀ y, q (pick y)=y) (fibres : PropFiberConstant q p) :
    Transport (sourceSystem q p) (reportSystem q p) where
  back := pick
  forth := q
  back_valid y hy := hy _ (sectionLaw y)
  forth_valid x hx := ((allAlong_exact_iff q p).mpr fibres x).mpr hx
  back_answer y _ := sectionLaw y
  forth_answer _ _ := rfl

def chartPresentation {X C : Type} (act : C → X → X) (observe : X → Prop) :
    Presentation C Prop := ⟨X,act,observe⟩

/-- One shared map q controls sound certificate transport (DER-41), exact
predicate descent (DER-118), and all word emissions of presentations (DER-600).
The section is required for lifting a reported witness back to the source. -/
theorem common_readouts {X Y C : Type} (q : X → Y) (p : X → Prop)
    (pick : Y → X) (sectionLaw : ∀ y, q (pick y)=y) (fibres : PropFiberConstant q p)
    (sourceAct : C → X → X) (targetAct : C → Y → Y)
    (commute : ∀ c x, q (sourceAct c x)=targetAct c (q x)) (x : X) :
    (∀ good : Y → Prop, Sound good (sourceSystem q p) → Sound good (reportSystem q p)) ∧
    (∀ x, allAlong q p (q x) ↔ p x) ∧
    Same ⟨chartPresentation sourceAct p,x⟩
      ⟨chartPresentation targetAct (allAlong q p),q x⟩ := by
  have exactReport := (allAlong_exact_iff q p).mpr fibres
  refine ⟨fun _ sound => transported_sound sound (reportTransport q p pick sectionLaw fibres),
    exactReport,(same_iff _ _).mpr ?_⟩
  intro word
  change p (WitnessedDifference.BehavioralQuotient.run sourceAct word x) =
    allAlong q p (WitnessedDifference.BehavioralQuotient.run targetAct word (q x))
  have naturality (s : X) : q (WitnessedDifference.BehavioralQuotient.run sourceAct word s) =
      WitnessedDifference.BehavioralQuotient.run targetAct word (q s) := by
    induction word generalizing s with
    | nil => rfl
    | cons c w ih => exact (ih (sourceAct c s)).trans (congrArg _ (commute c s))
  rw [←naturality x]
  exact propext (exactReport _).symm


/-- Integral polynomial contexts on the state of a scalar chart. -/
def context {z : S → R} (p : Term) (x : Chart z) : Chart z :=
  ⟨fun s => eval (x.val s) p,by
    obtain ⟨q,hq⟩ := x.property
    exact ⟨sub q p,fun s => (congrArg (fun v => eval v p) (hq s)).trans (eval_sub q p (z s)).symm⟩⟩

theorem galois_readouts {n a b k} (ha : Nat.Coprime n a) (hb : Nat.Coprime n b)
    (inv : a*b=1+n*k) (p : Cyclotomic R n → Prop) (x : Cyclotomic R n) :
    let F := galois (R:=R) ha
    (∀ good, Sound good (sourceSystem F p) → Sound good (reportSystem F p)) ∧
    (∀ y, allAlong F p (F y) ↔ p y) ∧
    Same ⟨chartPresentation context p,x⟩
      ⟨chartPresentation context (allAlong F p),F x⟩ := by
  apply common_readouts _ _ (galois hb) (fun y => (galois_inverse ha hb inv y).1)
  · intro y z eq
    have h := congrArg (galois hb) eq
    rw [(galois_inverse ha hb inv y).2,(galois_inverse ha hb inv z).2] at h
    exact h ▸ Iff.rfl
  · intro _ _; exact eqChart (fun _ => rfl)

end
end FiniteToContinuum.CyclotomicCharts
