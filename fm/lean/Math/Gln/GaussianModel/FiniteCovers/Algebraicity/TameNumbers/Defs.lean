import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Arithmetic
import Gln.GaussianModel.FiniteCovers.Algebraicity.Existence.RootsStatement

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter

def Index.Seq (I : Index) (J : I → Type) : Type := ∀ i, J i

class Plots (I : outParam Index) (X : Type*) where
  IsPlot {J : I → Type} : (I.Seq J → X) → Prop
  const {J : I → Type} (x : X) : IsPlot fun _ : I.Seq J => x
  comp {J J' : I → Type} {p : I.Seq J → X} {q : I.Seq J' → I.Seq J} (φ : ∀ i, J' i → J i) :
    (∀ j : I.Seq J', ∀ᶠ i in I.𝒰, q j i = φ i (j i)) → IsPlot p → IsPlot fun j => p (q j)

export Plots (IsPlot)

variable {I : Index} {X Y : Type*} [Plots I X] [Plots I Y]

@[fun_prop] structure Internal (f : X → Y) : Prop where
  plot {J : I → Type} {p : I.Seq J → X} : IsPlot p → IsPlot fun j => f (p j)

@[instance_reducible] def Plots.induced {Z : Type*} (f : Z → X) : Plots I Z where
  IsPlot p := IsPlot fun j => f (p j)
  const x := Plots.const (f x)
  comp {_ _ p _} φ := Plots.comp (p := fun j => f (p j)) φ

instance {A : I → Type} : Plots I (I.Seq A) where
  IsPlot {J} p := ∃ g : ∀ i, J i → A i, ∀ j : I.Seq J, ∀ᶠ i in I.𝒰, p j i = g i (j i)
  const x := ⟨fun i _ => x i, fun _ => .of_forall fun _ => rfl⟩
  comp {_ _ _ q} φ e := fun ⟨g, h⟩ => ⟨fun i j => g i (φ i j), fun j => ((h (q j)).and (e j)).mono fun i k => k.1.trans (congrArg (g i) k.2)⟩

instance : Plots I I.K where
  IsPlot {J} p := ∃ g : ∀ i, J i → ℝ, ∀ j : I.Seq J, I.IsTameRepresentative (fun i => g i (j i)) (p j)
  const x := ⟨fun i _ => x.out i, fun _ => x.is_out⟩
  comp {_ _ _ q} φ e := fun ⟨g, h⟩ => ⟨fun i j => g i (φ i j), fun j => (h (q j)).congr ((e j).mono fun i => congrArg (g i))⟩

instance : Plots I (X × Y) where
  IsPlot p := (IsPlot fun j => (p j).1) ∧ IsPlot fun j => (p j).2
  const x := ⟨Plots.const x.1, Plots.const x.2⟩
  comp {_ _ p _} φ e h := ⟨Plots.comp (p := fun j => (p j).1) φ e h.1, Plots.comp (p := fun j => (p j).2) φ e h.2⟩

instance {P : X → Prop} : Plots I (Subtype P) := .induced Subtype.val

@[fun_prop] structure Exact (f : X → I.K) : Prop where
  out : Internal (Y := I.Seq fun _ => ℝ) fun x => (f x).out

@[fun_prop] structure InternalSet (P : X → Prop) : Prop where
  plot {J : I → Type} {p : I.Seq J → X} : IsPlot p → ∃ Q : ∀ i, J i → Prop, ∀ j : I.Seq J, P (p j) ↔ ∀ᶠ i in I.𝒰, Q i (j i)

namespace Index
variable (I)

def nats : Subsemiring I.K where
  carrier := {a | ∃ n : I → ℕ, I.IsTameRepresentative (fun i => n i) a}
  zero_mem' := ⟨0, by simpa using I.is_zero⟩
  one_mem' := ⟨1, by simpa using I.is_one⟩
  add_mem' := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by simpa using a.add b⟩
  mul_mem' := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m * n, by simpa using a.mul b⟩

def N : Type := I.nats

instance : CommSemiring I.N := inferInstanceAs (CommSemiring I.nats)
instance : LinearOrder I.N := inferInstanceAs (LinearOrder I.nats)
instance : IsStrictOrderedRing I.N := inferInstanceAs (IsStrictOrderedRing I.nats)

variable {I}

@[coe] def N.val (n : I.N) : I.K := Subtype.val n
instance : CoeOut I.N I.K := ⟨N.val⟩
instance : Plots I I.N := .induced N.val

def N.out (n : I.N) : I → ℕ := Exists.choose (Subtype.property n)
theorem N.is_out (n : I.N) : I.IsTameRepresentative (fun i => n.out i) n.val := Exists.choose_spec (Subtype.property n)

variable (I)

def Short (N : I → ℤ) : Prop := I.Tame fun i => Real.log (N i) / I.U i

theorem short_const (k : ℤ) : I.Short fun _ => k := (I.tame_const _).div_U.tame

section
variable {I} {u v : I → ℤ}

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.log_int_le {a b : ℤ} (h : |a| ≤ |b|) : Real.log a ≤ Real.log b := by
  rcases eq_or_ne a 0 with rfl | n
  · simpa using Real.log_intCast_nonneg b
  · rw [← Real.log_abs a, ← Real.log_abs b]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.log_int_mul_le (a b : ℤ) : Real.log (a * b : ℤ) ≤ Real.log a + Real.log b := by
  rcases eq_or_ne (a * b) 0 with e | n
  · simpa [e] using add_nonneg (Real.log_intCast_nonneg a) (Real.log_intCast_nonneg b)
  · rw [Int.cast_mul, Real.log_mul] <;> simp_all

theorem Short.of_log_le {t : I → ℝ} (h : I.Tame t) (le : ∀ᶠ i in I.𝒰, Real.log (u i) / I.U i ≤ t i) : I.Short u :=
  h.of_le (le.mono fun i k => (abs_of_nonneg (div_nonneg (Real.log_intCast_nonneg _) (I.U_pos i).le)).trans_le k)

theorem Short.mono (h : I.Short u) (le : ∀ᶠ i in I.𝒰, |v i| ≤ |u i|) : I.Short v :=
  .of_log_le h (le.mono fun i k => div_le_div_of_nonneg_right (log_int_le k) (I.U_pos i).le)

theorem Short.mul (h : I.Short u) (k : I.Short v) : I.Short fun i => u i * v i :=
  .of_log_le (Tame.add h k) <| .of_forall fun i =>
    (div_le_div_of_nonneg_right (log_int_mul_le _ _) (I.U_pos i).le).trans_eq (add_div _ _ _)

theorem Short.add (h : I.Short u) (k : I.Short v) : I.Short fun i => u i + v i := by
  have : ∀ᶠ i in I.𝒰, |u i + v i| ≤ |2 * u i| ∨ |u i + v i| ≤ |2 * v i| := .of_forall fun i => by grind
  exact (Ultrafilter.eventually_or.1 this).elim ((I.short_const 2).mul h).mono ((I.short_const 2).mul k).mono

theorem Short.neg (h : I.Short u) : I.Short fun i => -u i := h.mono (by simp)

end

def internalIntegers : Subring (Germ (I.𝒰 : Filter I) ℤ) where
  carrier := {a | ∃ N : I → ℤ, ↑N = a ∧ I.Short N}
  zero_mem' := ⟨0, rfl, I.short_const 0⟩
  one_mem' := ⟨1, rfl, I.short_const 1⟩
  add_mem' := by rintro _ _ ⟨u, rfl, h⟩ ⟨v, rfl, k⟩; exact ⟨u + v, rfl, h.add k⟩
  mul_mem' := by rintro _ _ ⟨u, rfl, h⟩ ⟨v, rfl, k⟩; exact ⟨u * v, rfl, h.mul k⟩
  neg_mem' := by rintro _ ⟨u, rfl, h⟩; exact ⟨-u, rfl, h.neg⟩

def Z : Type := I.internalIntegers

instance : CommRing I.Z := inferInstanceAs (CommRing I.internalIntegers)

variable {I}

def Z.out (N : I.Z) : I → ℤ := Exists.choose (Subtype.property N)
instance : Plots I I.Z := .induced (X := I.Seq fun _ => ℤ) Z.out

open Classical in
def Z.mk (N : I → ℤ) : I.Z := if h : I.Short N then (⟨N, N, rfl, h⟩ : I.internalIntegers) else 0

theorem Z.coe_out (N : I.Z) : (N.out : Germ (I.𝒰 : Filter I) ℤ) = Subtype.val N := (Exists.choose_spec (Subtype.property N)).1

theorem Z.out_mk {N : I → ℤ} (h : I.Short N) : ∀ᶠ i in I.𝒰, (Z.mk N).out i = N i :=
  Germ.coe_eq.1 ((Z.mk N).coe_out.trans (congrArg Subtype.val (show Z.mk N = (⟨N, N, rfl, h⟩ : I.internalIntegers) from dite_eq_left h)))

def Z.size (N : I.Z) : I.K := I.st fun i => Real.log (N.out i) / I.U i

@[ext] structure P (I : Index) where
  val : I.Z
  prime : ∀ᶠ i in I.𝒰, (val.out i).toNat.Prime
  tame : I.Tame fun i => Real.log (val.out i).toNat

instance : Plots I I.P := .induced P.val

def P.out (p : I.P) (i : I) : ℕ := (p.val.out i).toNat
def P.log (p : I.P) : I.K := I.st fun i => Real.log (p.out i)

def P.of (p : I → ℕ) (prime : ∀ᶠ i in I.𝒰, (p i).Prime) (tame : I.Tame fun i => Real.log (p i)) : I.P :=
  have e := Z.out_mk (N := fun i => p i) (by simpa [Short] using tame.div_U.tame)
  ⟨.mk fun i => p i, (e.and prime).mono fun _ h => by simp [h], tame.mono (e.mono fun _ h => by simp [h])⟩

def P.pow (p : I.P) (θ : I.K) : I.Z := .mk fun i => p.out i ^ ⌊θ.out i * I.U i⌋₊

def P.Has (p : I.P) (Q : ℕ → Prop) : Prop := ∀ᶠ i in I.𝒰, Q (p.out i)

end Index

structure Family (X : Type*) [Plots I X] where
  J : I → Type
  [fintype : ∀ i, Fintype (J i)]
  [nonempty : ∀ i, Nonempty (J i)]
  val : I.Seq J → X
  plot : IsPlot val

attribute [instance] Family.fintype Family.nonempty

instance : Membership X (Family X) := ⟨fun s x => ∃ j, s.val j = x⟩

open Classical in
def Family.mean (s : Family X) (f : X → I.K) : I.K :=
  if h : IsPlot fun j => f (s.val j) then I.st fun i => (∑ j, Exists.choose h i j) / Fintype.card (s.J i) else 0

def Family.Most (s : Family X) (ε : I.K) (P : X → Prop) : Prop := ∃ t : ∀ i, Finset (s.J i),
  I.st (fun i => (t i).card / Fintype.card (s.J i)) ≤ ε ∧ ∀ j : I.Seq s.J, (∀ᶠ i in I.𝒰, j i ∉ t i) → P (s.val j)

theorem Index.N.tame_of_le (n : I.N) {k : I → ℕ} (h : ∀ᶠ i in I.𝒰, k i ≤ n.out i) : I.Tame fun i => k i :=
  n.is_out.tame.mono (by simpa using h)

def Index.N.range (n : I.N) : Family I.N where
  J i := Fin (n.out i - 1 + 1)
  val j := (⟨I.st fun i => (j i : ℕ), _, (n.tame_of_le (.of_forall fun i => by omega)).is⟩ : I.nats)
  plot := ⟨fun _ j => (j : ℕ), fun j => (n.tame_of_le (k := fun i => j i) (.of_forall fun i => by omega)).is⟩

def Index.N.sum (n : I.N) (f : I.N → I.K) : I.K := n.val * n.range.mean f

theorem Index.mem_window {p : ℕ} {L : ℝ} : p ∈ window L ↔ p.Prime ∧ L ≤ Real.log p ∧ Real.log p ≤ L + 1 / 2 := by
  rw [window, Finset.mem_filter, and_comm, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity)]
  refine and_congr_right fun h => ?_
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 h.pos
  rw [Real.le_log_iff_exp_le pos, Real.log_le_iff_le_exp pos, Real.exp_add, mul_comm]

structure PrimeSet (I : Index) where
  set : I → Finset ℕ
  nonempty (i) : (set i).Nonempty
  prime (i) : ∀ p ∈ set i, p.Prime
  tame (p : I → ℕ) : (∀ i, p i ∈ set i) → I.Tame fun i => Real.log (p i)

namespace PrimeSet

instance : Plots I (PrimeSet I) := .induced (X := I.Seq fun _ => Finset ℕ) set
instance : Membership I.P (PrimeSet I) := ⟨fun s p => ∀ᶠ i in I.𝒰, p.out i ∈ s.set i⟩

def family (s : PrimeSet I) : Family I.P where
  J i := s.set i
  nonempty i := (s.nonempty i).to_subtype
  val j := .of (fun i => j i) (.of_forall fun i => s.prime i _ (j i).2) (s.tame _ fun i => (j i).2)
  plot := ⟨fun _ j => j.1, fun j => Index.Z.out_mk (by simpa [Index.Short] using (s.tame _ fun i => (j i).2).div_U.tame)⟩

def logCard (s : PrimeSet I) : I.K := I.st fun i => Real.log (s.set i).card
def IsSparsePrimeSet (s : PrimeSet I) : Prop := I.Tame fun i => (s.set i).card

open Classical in
def window (L : I.K) : PrimeSet I where
  set i := if (DivisibilityMarkings.window (L.out i)).Nonempty then DivisibilityMarkings.window (L.out i) else {2}
  nonempty i := by split_ifs <;> simp [*]
  prime i p h := by
    split_ifs at h
    exacts [(Index.mem_window.1 h).1, Finset.mem_singleton.1 h ▸ Nat.prime_two]
  tame p h := (L.is_out.tame.abs.add (I.tame_const 1)).of_le <| .of_forall fun i => by
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    specialize h i
    split_ifs at h
    · linarith [(Index.mem_window.1 h).2.2, le_abs_self (L.out i)]
    · rw [Finset.mem_singleton.1 h, Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9, abs_nonneg (L.out i)]

end PrimeSet
end FiniteCoverTheory.DivisibilityMarkings
