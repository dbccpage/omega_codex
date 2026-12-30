import Gln.GaussianModel.Arakelov.MatrixModules.RowFiniteMatrices
import Gln.GaussianModel.Arakelov.GradedModules.Defs
import Gln.GaussianModel.MaassForms.AdicConstants.Defs
import Mathlib.RingTheory.Congruence.Hom

noncomputable section
namespace Arakelov
open Filter Function
open Maass (Scale)
open GaussianFoundations (Site)
variable {τ : Scale}

section
variable {A V W : τ → Type} {P Q : (∀ i, A i) → Prop} {x y : ∀ i, A i}

def Each (P : (∀ i, A i) → Prop) (a : ∀ i, V i → A i) : Prop := ∀ x : ∀ i, A i, (∀ᶠ i in τ.𝒰, ∃ u, a i u = x i) → P x

def Entries (P : (∀ i, A i) → Prop) (a : ∀ i, Matrix (V i) (W i) (A i)) : Prop := ∀ x : ∀ i, A i, (∀ᶠ i in τ.𝒰, ∃ u v, a i u v = x i) → P x

variable [∀ i, AddCommGroup (A i)]

class SumClosed (P : (∀ i, A i) → Prop) : Prop where
  congr : ∀ {x y}, P x → (∀ᶠ i in τ.𝒰, x i = y i) → P y
  neg : ∀ {x}, P x → P fun i => -x i
  long_sum : ∀ {V : τ → Type} [∀ i, Fintype (V i)] {x : ∀ i, V i → A i}, τ.Poly (fun i => Fintype.card (V i)) → Each P x → P fun i => ∑ u, x i u

namespace SumClosed
variable [SumClosed P]

theorem zero : P fun _ => 0 := long_sum (V := fun _ => Fin 0) (x := fun _ _ => 0) (.const _) fun _ h => h.exists.elim (by simp)

theorem sum {x : ∀ i, V i → A i} {s : ∀ i, Finset (V i)} (p : τ.Poly fun i => (s i).card)
    (h : ∀ y : ∀ i, A i, (∀ᶠ i in τ.𝒰, ∃ u ∈ s i, x i u = y i) → P y) : P fun i => ∑ u ∈ s i, x i u := by
  simpa only [Finset.sum_coe_sort] using long_sum (P := P) (V := (s ·)) (x := fun i u => x i u) (by simpa) fun y k => h y (by simpa using k)

theorem finite_sum {ι : Type} {s : Finset ι} {x : ι → ∀ i, A i} (h : ∀ j ∈ s, P (x j)) : P fun i => ∑ j ∈ s, x j i :=
  sum (V := fun _ => ι) (.const _) fun _ k => have ⟨j, m, e⟩ := (Ultrafilter.eventually_exists_mem_iff s.finite_toSet).1 k; congr (h j m) e

theorem add (h : P x) (k : P y) : P fun i => x i + y i := by
  simpa using finite_sum (P := P) (s := .univ) (x := ![x, y]) (by simp [Fin.forall_fin_two, *])

theorem sub (h : P x) (k : P y) : P fun i => x i - y i := by simpa [sub_eq_add_neg] using add h (neg k)

theorem ite {c : τ → Prop} [DecidablePred c] (h : (∀ᶠ i in τ.𝒰, c i) → P x) : P fun i => if c i then x i else 0 :=
  (τ.𝒰.em c).elim (fun k => congr (h k) (k.mono (by simp +contextual))) fun k => congr zero (k.mono (by simp +contextual))

end SumClosed
end

variable {A B G : Type} [CommRing A] [CommRing B] [AddCommGroup G] {P Q R : (τ → A) → Prop} {P' : (τ → B) → Prop}

class RingClosed (P : (τ → A) → Prop) : Prop extends SumClosed P where
  one : P fun _ => 1
  mul : ∀ {x y}, P x → P y → P fun i => x i * y i

variable (τ G A) in
structure Forms where
  deg : G → (τ → A) → Prop
  [closed (a) : SumClosed (deg a)]
  one : deg 0 fun _ => 1
  mul {a b x y} : deg a x → deg b y → deg (a + b) fun i => x i * y i

attribute [instance] Forms.closed

variable (A) in
abbrev Stage (i : τ) := Rows (Site → Fin (τ.N i)) A

structure Sized (P : (τ → A) → Prop) (S : Finset Site) (x : ∀ i : τ, Stage A i) : Prop where
  lies : ∀ᶠ i in τ.𝒰, x i ∈ Rows.lying (S : Set Site)
  entry (p q : ∀ i, Site → Fin (τ.N i)) : P fun i => (x i).row (p i) (q i)

theorem eventually_forall {V : τ → Type} {C : τ → Type} [∀ i, Nonempty (C i)] {a : ∀ i, V i → C i} {p : ∀ i, C i → Prop}
    (h : Each (fun x => ∀ᶠ i in τ.𝒰, p i (x i)) a) : ∀ᶠ i in τ.𝒰, ∀ u, p i (a i u) := by
  by_contra n
  obtain ⟨x, k⟩ := (skolem (P := fun i (c : C i) => (∃ u, a i u = c) ∧ ¬p i c)).1 ((Ultrafilter.eventually_not.2 n).mono (by simp))
  exact ((h x (k.mono fun _ => And.left)).and k).exists.elim fun _ h => h.2.2 h.1

namespace Sized
variable {S T : Finset Site} {x y : ∀ i : τ, Stage A i}

instance [SumClosed P] : SumClosed (Sized P S) where
  congr h e := ⟨h.1.mp (e.mono fun _ e => e ▸ id), fun p q => SumClosed.congr (h.2 p q) (e.mono fun _ e => by rw [e])⟩
  neg h := ⟨h.1.mono fun _ => neg_mem, fun p q => SumClosed.neg (h.2 p q)⟩
  long_sum {V _ x} l h := by
    refine ⟨(eventually_forall (a := x) (p := fun i (f : Stage A i) => f ∈ Rows.lying (S : Set Site)) fun y k => (h y k).1).mono fun _ k => sum_mem fun _ _ => k _, fun p q => ?_⟩
    simp only [Rows.sum_row, Finsupp.finsetSum_apply]
    refine SumClosed.long_sum l fun y k => ?_
    obtain ⟨z, k⟩ := (skolem (P := fun i (z : Stage A i) => (∃ u, x i u = z) ∧ z.row (p i) (q i) = y i)).1 (k.mono (by simp))
    exact SumClosed.congr ((h z (k.mono fun _ => And.left)).2 p q) (k.mono fun _ => And.right)

theorem mono (h : Sized P S x) (l : S ⊆ T) : Sized P T x := ⟨h.1.mono fun _ k => Rows.on_mono k l, h.2⟩

theorem mul [SumClosed R] (h : Sized P S x) (k : Sized Q S y) (m : ∀ {u v}, P u → Q v → R fun i => u i * v i) : Sized R S fun i => x i * y i := by
  refine ⟨(h.1.and k.1).mono fun _ h => mul_mem h.1 h.2, fun p q => ?_⟩
  simp only [Rows.mul_apply _ _ _ _ le_rfl]
  refine SumClosed.sum ⟨S.card, h.1.mono fun i m => by simpa using Rows.card_support_le m (p i)⟩ fun z e => ?_
  have (i : τ) : Nonempty _ := ⟨p i⟩
  obtain ⟨r, e⟩ := skolem.1 e
  exact SumClosed.congr (m (h.2 p r) (k.2 r q)) (e.mono fun _ => And.right)

theorem scalar [SumClosed P] {a : τ → A} (h : P a) : Sized P S fun i => Rows.scalar (a i) := ⟨.of_forall fun _ => Rows.scalar_on _, fun p q => by
  classical
  simpa only [Rows.scalar_row, Finsupp.single_apply] using SumClosed.ite fun _ => h⟩

theorem shift [SumClosed P] (h : Sized P S x) (e : Site ↪ Site) : Sized P (S.map e) fun i => Rows.shift e (x i) :=
  ⟨h.1.mono fun _ k => by simpa using Rows.shift_on k e, fun p q => by
    classical
    simp only [Rows.shift, Rows.Lens.hom_apply]; exact @SumClosed.ite _ _ P _ _ _ _ (_) fun _ => h.2 (p · ∘ e) (q · ∘ e)⟩

theorem map (h : Sized P S x) (φ : τ → A →+ B) (m : ∀ {u}, P u → P' fun i => φ i (u i)) : Sized P' S fun i => Rows.map (φ i) (x i) :=
  ⟨h.1.mono fun _ k => Rows.map_on k _, fun p q => m (h.2 p q)⟩

end Sized

variable (τ A) in
def Legs.con : RingCon (∀ i : τ, Stage A i) where
  r x y := ∀ᶠ i in τ.𝒰, x i = y i
  iseqv := ⟨by simp, fun h => h.mono fun _ => .symm, fun h k => (h.and k).mono fun _ h => h.1.trans h.2⟩
  add' h k := (h.and k).mono (by simp +contextual)
  mul' h k := (h.and k).mono (by simp +contextual)

variable (τ A) in
def Legs : Type := (Legs.con τ A).Quotient

namespace Legs
variable {S T : Set Site} {f g : Legs τ A}

instance instRing : Ring (Legs τ A) := inferInstanceAs (Ring (con τ A).Quotient)

def mk : (∀ i : τ, Stage A i) →+* Legs τ A := (con τ A).mk'
theorem mk_eq {x y : ∀ i : τ, Stage A i} : mk x = mk y ↔ ∀ᶠ i in τ.𝒰, x i = y i := (con τ A).eq
@[elab_as_elim, induction_eliminator] theorem ind {p : Legs τ A → Prop} (mk : ∀ x, p (mk x)) (f) : p f := Quotient.ind mk f
theorem mk_congr {x y : ∀ i : τ, Stage A i} (h : ∀ i, x i = y i) : mk x = mk y := congrArg _ (funext h)

def lift (φ : ∀ i : τ, Stage A i → Stage B i) : Legs τ A → Legs τ B :=
  Quotient.lift (fun x => mk fun i => φ i (x i)) fun _ _ h => mk_eq.2 (Eventually.mono h fun _ => congrArg _)
theorem lift_mk (φ : ∀ i : τ, Stage A i → Stage B i) (x) : lift φ (mk x) = mk fun i => φ i (x i) := rfl

def liftAdd (φ : ∀ i : τ, Stage A i →+ Stage B i) : Legs τ A →+ Legs τ B :=
  .mk' (lift (φ ·)) (ind fun _ => ind fun _ => mk_congr fun _ => map_add ..)

def liftRing (φ : ∀ i : τ, Stage A i →+* Stage B i) : Legs τ A →+* Legs τ B where
  __ := liftAdd fun i => (φ i).toAddMonoidHom
  map_one' := mk_congr fun i => map_one (φ i)
  map_mul' := ind fun _ => ind fun _ => mk_congr fun i => map_mul (φ i) ..

def const : (τ → A) →+* Legs τ A := mk.comp (.pi fun i => Rows.scalar.comp (Pi.evalRingHom _ i))
def shift (e : Site ↪ Site) : Legs τ A →+* Legs τ A := liftRing fun _ => Rows.shift e
def map (φ : τ → A →+ B) : Legs τ A →+ Legs τ B := liftAdd fun i => Rows.map (φ i)
def mapRing (φ : τ → A →+* B) : Legs τ A →+* Legs τ B := liftRing fun i => Rows.mapRing (φ i)

theorem const_eq (a : τ → A) : const a = mk fun i => Rows.scalar (a i) := rfl
theorem shift_mk (e) (x : ∀ i : τ, Stage A i) : shift e (mk x) = mk fun i => Rows.shift e (x i) := rfl
theorem map_mk (φ : τ → A →+ B) (x) : map φ (mk x) = mk fun i => Rows.map (φ i) (x i) := rfl
theorem mapRing_eq (φ : τ → A →+* B) (f) : mapRing φ f = map (fun i => (φ i).toAddMonoidHom) f := rfl

theorem const_congr {a b : τ → A} (h : ∀ᶠ i in τ.𝒰, a i = b i) : const a = const b := mk_eq.2 (h.mono fun _ => congrArg Rows.scalar)
theorem commute_const (a : τ → A) (f : Legs τ A) : Commute (const a) f := f.ind fun _ => mk_congr fun _ => Rows.commute_scalar ..
@[simp] theorem shift_const (e) (a : τ → A) : shift e (const a) = const a := mk_congr fun _ => Rows.shift_scalar ..
@[simp] theorem shift_refl : shift (.refl _) f = f := f.ind fun _ => mk_congr fun _ => Rows.shift_refl _
theorem shift_shift (e e') (f : Legs τ A) : shift e (shift e' f) = shift (e'.trans e) f := f.ind fun _ => mk_congr fun _ => Rows.shift_shift ..
theorem map_shift (φ : τ → A →+ B) (e f) : map φ (shift e f) = shift e (map φ f) := f.ind fun _ => mk_congr fun _ => Rows.map_shift ..
@[simp] theorem map_const (φ : τ → A →+ B) (a) : map φ (const a) = const fun i => φ i (a i) := mk_congr fun _ => Rows.map_scalar ..
@[simp] theorem mapRing_const (φ : τ → A →+* B) (a) : mapRing φ (const a) = const fun i => φ i (a i) := map_const (fun i => (φ i).toAddMonoidHom) a

variable [SumClosed P] [SumClosed Q] [SumClosed R] [SumClosed P']

variable (P) in
def sized (S : Set Site := .univ) : AddSubgroup (Legs τ A) where
  carrier := {f | ∃ (T : Finset Site) (x : _), ↑T ⊆ S ∧ Sized P T x ∧ mk x = f}
  zero_mem' := ⟨∅, _, by simp, SumClosed.zero, rfl⟩
  neg_mem' := fun ⟨T, _, l, h, e⟩ => ⟨T, _, l, SumClosed.neg h, e ▸ rfl⟩
  add_mem' := fun ⟨T, _, l, h, e⟩ ⟨T', _, l', h', e'⟩ => open scoped Classical in
    ⟨T ∪ T', _, by simp [l, l'], SumClosed.add (h.mono Finset.subset_union_left) (h'.mono Finset.subset_union_right), e ▸ e' ▸ rfl⟩

theorem sized_mono (h : f ∈ sized P S) (l : S ⊆ T := by simp) : f ∈ sized P T := let ⟨U, x, k, h⟩ := h; ⟨U, x, k.trans l, h⟩
theorem sized_imp (h : f ∈ sized P S) (m : ∀ {u}, P u → Q u) : f ∈ sized Q S := let ⟨U, x, k, h, e⟩ := h; ⟨U, x, k, ⟨h.1, fun p q => m (h.2 p q)⟩, e⟩

protected theorem mul_mem (h : f ∈ sized P S) (k : g ∈ sized Q S) (m : ∀ {u v}, P u → Q v → R fun i => u i * v i) : f * g ∈ sized R S := by
  classical
  obtain ⟨⟨T, _, l, h, rfl⟩, T', _, l', h', rfl⟩ := h, k
  exact ⟨T ∪ T', _, by simp [l, l'], (h.mono Finset.subset_union_left).mul (h'.mono Finset.subset_union_right) m, rfl⟩

theorem const_mem {a : τ → A} (h : P a) : const a ∈ sized P S := ⟨∅, _, by simp, .scalar h, rfl⟩

theorem shift_mem (h : f ∈ sized P S) (e : Site ↪ Site) (l : ∀ s ∈ S, e s ∈ T := by simp) : shift e f ∈ sized P T := by
  obtain ⟨U, x, k, h, rfl⟩ := h; exact ⟨_, _, by simpa [Set.subset_def] using fun s m => l s (k m), h.shift e, rfl⟩

theorem map_mem (h : f ∈ sized P S) (φ : τ → A →+ B) (m : ∀ {u}, P u → P' fun i => φ i (u i)) : map φ f ∈ sized P' S := by
  obtain ⟨U, x, k, h, rfl⟩ := h; exact ⟨U, _, k, h.map φ m, rfl⟩

protected theorem commute (h : f ∈ sized P S) (k : g ∈ sized Q T) (d : Disjoint S T) : Commute f g := by
  obtain ⟨⟨_, _, l, h, rfl⟩, _, _, l', h', rfl⟩ := h, k
  exact mk_eq.2 ((h.1.and h'.1).mono fun _ h => Rows.commute_on h.1 h.2 (d.mono l l'))

theorem commute_shift {e e' : Site ↪ Site} (d : ∀ s t, e s ≠ e' t) (f g : Legs τ A) : Commute (shift e f) (shift e' g) :=
  f.ind fun _ => g.ind fun _ => mk_congr fun _ => Rows.commute_shift d ..

theorem shift_congr (h : f ∈ sized P S) {e e' : Site ↪ Site} (k : S.EqOn e e') : shift e f = shift e' f := by
  obtain ⟨_, _, l, h, rfl⟩ := h; exact mk_eq.2 (h.1.mono fun _ h => Rows.shift_congr h (k.mono l))

theorem exists_finset (h : f ∈ sized P S) : ∃ T : Finset Site, ↑T ⊆ S ∧ f ∈ sized P T := let ⟨T, x, l, h⟩ := h; ⟨T, l, T, x, le_rfl, h⟩

end Legs

def Legs.ring (P : (τ → A) → Prop) [RingClosed P] : Subring (Legs τ A) where
  __ := Legs.sized P
  one_mem' := map_one (const (τ := τ) (A := A)) ▸ const_mem (P := P) (S := .univ) RingClosed.one
  mul_mem' h k := Legs.mul_mem (R := P) h k RingClosed.mul

def Forms.graded (C : Forms τ A G) (S : Set Site := .univ) : Graded G (Legs τ A) where
  deg a := Legs.sized (C.deg a) S
  one_mem := map_one (Legs.const (τ := τ) (A := A)) ▸ Legs.const_mem C.one
  mul_mem' h k := Legs.mul_mem h k C.mul

end Arakelov
