import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Tactic

namespace Arakelov
open Finset Filter Function Matrix
open scoped Kronecker
variable {R R' I J α : Type} [CommRing R] [CommRing R']

inductive HasGeneratedWeightLeCost (S : Set R) : R → ℕ → Prop
  | zero : HasGeneratedWeightLeCost S 0 0
  | one : HasGeneratedWeightLeCost S 1 1
  | mem {f} : f ∈ S → HasGeneratedWeightLeCost S f 2
  | neg {f n} : HasGeneratedWeightLeCost S f n → HasGeneratedWeightLeCost S (-f) n
  | add {f g m n} : HasGeneratedWeightLeCost S f m → HasGeneratedWeightLeCost S g n → HasGeneratedWeightLeCost S (f + g) (m + n)
  | mul {f g m n} : HasGeneratedWeightLeCost S f m → HasGeneratedWeightLeCost S g n → HasGeneratedWeightLeCost S (f * g) (m * n)
  | le {f m n} : HasGeneratedWeightLeCost S f m → m ≤ n → HasGeneratedWeightLeCost S f n

namespace HasGeneratedWeightLeCost
variable {S : Set R} {T : Set R'} {f g : R} {m n : ℕ}

theorem sub (h : HasGeneratedWeightLeCost S f m) (k : HasGeneratedWeightLeCost S g n) : HasGeneratedWeightLeCost S (f - g) (m + n) := sub_eq_add_neg f g ▸ h.add k.neg

theorem sum {s : Finset α} {f : α → R} {n : α → ℕ} (h : ∀ a ∈ s, HasGeneratedWeightLeCost S (f a) (n a)) : HasGeneratedWeightLeCost S (∑ a ∈ s, f a) (∑ a ∈ s, n a) :=
  by induction s using Finset.cons_induction with
  | empty => exact zero
  | cons a s _ ih => rw [sum_cons, sum_cons]; exact (h a (by simp)).add (ih fun b m => h b (by simp [m]))

theorem prod {s : Finset α} {f : α → R} {n : α → ℕ} (h : ∀ a ∈ s, HasGeneratedWeightLeCost S (f a) (n a)) : HasGeneratedWeightLeCost S (∏ a ∈ s, f a) (∏ a ∈ s, n a) :=
  by induction s using Finset.cons_induction with
  | empty => exact one
  | cons a s _ ih => rw [prod_cons, prod_cons]; exact (h a (by simp)).mul (ih fun b m => h b (by simp [m]))

theorem pow (h : HasGeneratedWeightLeCost S f m) (n : ℕ) : HasGeneratedWeightLeCost S (f ^ n) (m ^ n) := by simpa using prod (s := range n) fun _ _ => h

theorem natCast (n : ℕ) : HasGeneratedWeightLeCost S n n := by simpa using sum (S := S) (s := range n) fun _ _ => one

theorem intCast (n : ℤ) : HasGeneratedWeightLeCost S n n.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using natCast n
  · simpa using (natCast n).neg

theorem map (h : HasGeneratedWeightLeCost S f n) (φ : R →+* R') {c : ℕ} (k : ∀ s ∈ S, HasGeneratedWeightLeCost T (φ s) (2 ^ (c + 1))) : HasGeneratedWeightLeCost T (φ f) (n ^ (c + 1)) := by
  induction h with
  | zero => simpa using zero
  | one => simpa using one
  | mem h => exact k _ h
  | neg _ ih => simpa using ih.neg
  | add _ _ a b => rw [map_add]; exact (a.add b).le (pow_add_pow_le (by simp) (by simp) (by simp))
  | mul _ _ a b => rw [map_mul, mul_pow]; exact a.mul b
  | le _ l a => exact a.le (by gcongr)

theorem image (h : HasGeneratedWeightLeCost S f n) (φ : R →+* R') (k : ∀ s ∈ S, φ s ∈ T) : HasGeneratedWeightLeCost T (φ f) n := by simpa using h.map φ (c := 0) fun s m => mem (k s m)

theorem mono {T} (h : HasGeneratedWeightLeCost S f n) (l : S ⊆ T) : HasGeneratedWeightLeCost T f n := h.image (.id _) l

theorem lift {f : R'} (φ : R →+* R') (h : HasGeneratedWeightLeCost (φ '' S) f n) : ∃ g, HasGeneratedWeightLeCost S g n ∧ φ g = f := by
  induction h with
  | zero => exact ⟨0, zero, by simp⟩
  | one => exact ⟨1, one, by simp⟩
  | mem h => exact h.imp fun _ h => ⟨mem h.1, h.2⟩
  | neg _ a => obtain ⟨_, a, rfl⟩ := a; exact ⟨_, a.neg, by simp⟩
  | add _ _ a b => obtain ⟨_, a, rfl⟩ := a; obtain ⟨_, b, rfl⟩ := b; exact ⟨_, a.add b, by simp⟩
  | mul _ _ a b => obtain ⟨_, a, rfl⟩ := a; obtain ⟨_, b, rfl⟩ := b; exact ⟨_, a.mul b, by simp⟩
  | le _ l a => exact a.imp fun _ h => ⟨h.1.le l, h.2⟩

theorem of_mem_closure (h : f ∈ Subring.closure S) : ∃ n, HasGeneratedWeightLeCost S f n := by
  induction h using Subring.closure_induction with
  | mem _ h => exact ⟨_, mem h⟩
  | zero => exact ⟨_, zero⟩
  | one => exact ⟨_, one⟩
  | add _ _ _ _ a b => exact ⟨_, a.choose_spec.add b.choose_spec⟩
  | neg _ _ a => exact ⟨_, a.choose_spec.neg⟩
  | mul _ _ _ _ a b => exact ⟨_, a.choose_spec.mul b.choose_spec⟩

end HasGeneratedWeightLeCost

variable {U V W V' W' : I → Type} {u u' : I → ℕ}

def DigitsOn (u : I → ℕ) (F : I → Set R) : Prop := ∃ (S : Finset R) (C : ℕ), ∀ i, ∀ f ∈ F i, HasGeneratedWeightLeCost S f (C ^ (u i + 1))

def Digits (u : I → ℕ) (f : I → R) : Prop := DigitsOn u fun i => {f i}

def Digits₁ (u : I → ℕ) (f : ∀ i, V i → R) : Prop := DigitsOn u fun i => .range (f i)

def Digits₂ (u : I → ℕ) (f : ∀ i, Matrix (V i) (W i) R) : Prop := DigitsOn u fun i => {x | ∃ v w, f i v w = x}

def HasFewDigits (u : I → ℕ) (n : I → ℕ) : Prop := ∃ C, ∀ i, n i ≤ C ^ (u i + 1)

def Short (u : I → ℕ) (n : I → ℕ) : Prop := ∃ C, ∀ i, n i ≤ C * (u i + 1)

namespace Short
variable {m n : I → ℕ}
theorem refl : Short u u := ⟨1, by simp⟩
theorem const (c : ℕ) : Short u fun _ => c := ⟨c, fun _ => Nat.le_mul_of_pos_right _ (by simp)⟩
theorem mono (h : Short u n) (l : ∀ i, m i ≤ n i) : Short u m := h.imp fun _ h i => (l i).trans (h i)
theorem add : Short u m → Short u n → Short u fun i => m i + n i | ⟨a, h⟩, ⟨b, k⟩ => ⟨a + b, fun i => add_mul a b _ ▸ add_le_add (h i) (k i)⟩
theorem mul (c : ℕ) : Short u n → Short u fun i => c * n i | ⟨a, h⟩ => ⟨c * a, fun i => mul_assoc c a _ ▸ Nat.mul_le_mul_left c (h i)⟩
theorem times (c : ℕ) : Short u fun i => c * u i := refl.mul c
theorem trans (h : Short u m) : Short m n → Short u n | ⟨c, k⟩ => ((h.add (const 1)).mul c).mono k
theorem comp (h : Short u n) (e : J → I) : Short (u <| e ·) (n <| e ·) := h.imp fun _ h _ => h _
end Short

namespace HasFewDigits
variable {m n : I → ℕ}
theorem mono (h : HasFewDigits u n) (l : ∀ i, m i ≤ n i) : HasFewDigits u m := h.imp fun _ h i => (l i).trans (h i)
theorem const (c : ℕ) : HasFewDigits u fun _ => c := ⟨c, fun _ => Nat.le_self_pow (by simp) _⟩
theorem mul : HasFewDigits u m → HasFewDigits u n → HasFewDigits u fun i => m i * n i | ⟨a, h⟩, ⟨b, k⟩ => ⟨a * b, fun i => mul_pow a b _ ▸ Nat.mul_le_mul (h i) (k i)⟩
theorem add : HasFewDigits u m → HasFewDigits u n → HasFewDigits u fun i => m i + n i
  | ⟨a, h⟩, ⟨b, k⟩ => ⟨a + b, fun i => (add_le_add (h i) (k i)).trans (pow_add_pow_le (by simp) (by simp) (by simp))⟩
theorem pow (h : HasFewDigits u n) (c : ℕ) : HasFewDigits u fun i => n i ^ c := by
  induction c with | zero => exact const 1 | succ c ih => exact ih.mul h
theorem _root_.Arakelov.Short.pow (c : ℕ) : Short u n → HasFewDigits u fun i => c ^ n i
  | ⟨a, h⟩ => ⟨(c + 1) ^ a, fun i => pow_mul (c + 1) a _ ▸ (Nat.pow_le_pow_left (by simp) _).trans (Nat.pow_le_pow_right (by simp) (h i))⟩
theorem _root_.Arakelov.Short.hasFewDigits_of_short (h : Short u n) : HasFewDigits u n := (h.pow 2).mono fun _ => Nat.lt_two_pow_self.le
theorem unit (h : HasFewDigits u n) (l : Short u' u) : HasFewDigits u' n := have ⟨c, h⟩ := h; ((l.add (.const 1)).pow c).mono h
theorem comp (h : HasFewDigits u n) (e : J → I) : HasFewDigits (u <| e ·) (n <| e ·) := h.imp fun _ h _ => h _
end HasFewDigits

namespace DigitsOn
variable {F G : I → Set R}

theorem cost_digitsOn_of_hasFewDigits {S : Set R} {n} (fin : S.Finite) (few : HasFewDigits u n) (h : ∀ i, ∀ f ∈ F i, HasGeneratedWeightLeCost S f (n i)) : DigitsOn u F :=
  have ⟨C, l⟩ := few; ⟨fin.toFinset, C, fun i f m => by simpa using (h i f m).le (l i)⟩

theorem cost (h : DigitsOn u F) : ∃ (S : Set R) (n : _), S.Finite ∧ HasFewDigits u n ∧ ∀ i, ∀ f ∈ F i, HasGeneratedWeightLeCost S f (n i) :=
  have ⟨S, C, h⟩ := h; ⟨S, _, S.finite_toSet, ⟨C, fun _ => le_rfl⟩, h⟩

theorem mono (h : DigitsOn u F) (l : ∀ i, G i ⊆ F i) : DigitsOn u G := have ⟨S, C, h⟩ := h; ⟨S, C, fun i f m => h i f (l i m)⟩

theorem comp (h : DigitsOn u F) (e : J → I) : DigitsOn (u <| e ·) (F <| e ·) := have ⟨S, C, h⟩ := h; ⟨S, C, fun _ => h _⟩

theorem unit (h : DigitsOn u F) (l : Short u' u) : DigitsOn u' F := have ⟨_, _, a, b, h⟩ := h.cost; cost_digitsOn_of_hasFewDigits a (b.unit l) h

theorem union (h : DigitsOn u F) (k : DigitsOn u G) : DigitsOn u fun i => F i ∪ G i :=
  have ⟨_, _, a, b, h⟩ := h.cost; have ⟨_, _, a', b', k⟩ := k.cost
  cost_digitsOn_of_hasFewDigits (a.union a') (b.add b') fun i f m => m.elim (fun m => ((h i f m).mono (by simp)).le (by simp)) fun m => ((k i f m).mono (by simp)).le (by simp)

theorem finite {S : Set R} (h : S.Finite) : DigitsOn u fun _ => S := cost_digitsOn_of_hasFewDigits h (.const 2) fun _ _ => .mem

theorem iUnion [Finite α] {F : α → I → Set R} (h : ∀ a, DigitsOn u (F a)) : DigitsOn u fun i => ⋃ a, F a i := by
  classical
  have := Fintype.ofFinite α
  have (s : Finset α) : DigitsOn u fun i => ⋃ a ∈ s, F a i := by
    induction s using Finset.induction_on with
    | empty => simpa using finite Set.finite_empty
    | insert a s _ ih => simpa using (h a).union ih
  simpa using this univ

theorem image (h : DigitsOn u F) (φ : R →+* R') : DigitsOn u fun i => φ '' F i :=
  have ⟨_, _, a, b, h⟩ := h.cost; cost_digitsOn_of_hasFewDigits (a.image φ) b fun i => Set.forall_mem_image.2 fun f m => (h i f m).image φ fun _ => Set.mem_image_of_mem _

theorem lift {F : I → Set R'} (h : DigitsOn u F) {φ : R →+* R'} (onto : Surjective φ) : ∃ G, DigitsOn u G ∧ ∀ i, F i ⊆ φ '' G i := by
  obtain ⟨S, n, a, b, h⟩ := h.cost
  exact ⟨fun i => {f | HasGeneratedWeightLeCost (surjInv onto '' S) f (n i)}, cost_digitsOn_of_hasFewDigits (a.image _) b fun _ _ => id,
    fun i f m => HasGeneratedWeightLeCost.lift φ (by simpa [Set.image_image, surjInv_eq] using h i f m)⟩

theorem sums (h : DigitsOn u F) (k : DigitsOn u G) {n} (few : HasFewDigits u n) {H : I → Set R}
    (e : ∀ i, ∀ x ∈ H i, ∃ (α : Type) (s : Finset α) (f g : α → R), #s ≤ n i ∧ (∀ a ∈ s, f a ∈ F i ∧ g a ∈ G i) ∧ x = ∑ a ∈ s, f a * g a) : DigitsOn u H := by
  obtain ⟨S, m, a, b, h⟩ := (h.union k).cost
  refine cost_digitsOn_of_hasFewDigits a (few.mul (b.mul b)) fun i x hx => ?_
  obtain ⟨α, s, f, g, l, p, rfl⟩ := e i x hx
  exact (HasGeneratedWeightLeCost.sum fun a z => (h i _ (.inl (p a z).1)).mul (h i _ (.inr (p a z).2))).le (by simp; gcongr)

theorem seq (h : DigitsOn u F) (e : J → I) {f : J → R} (m : ∀ j, f j ∈ F (e j)) : Digits (u <| e ·) f := (h.comp e).mono (by simpa)

theorem of_seq (h : Digits (I := Σ i, F i) (u ·.1) (·.2.1)) : DigitsOn u F := have ⟨S, C, h⟩ := h; ⟨S, C, fun i f m => h ⟨i, f, m⟩ f rfl⟩

end DigitsOn

theorem digits₁_iff {f : ∀ i, V i → R} : Digits₁ u f ↔ Digits (I := Σ i, V i) (u ·.1) fun p => f p.1 p.2 := by simp [Digits₁, Digits, DigitsOn, Sigma.forall]

theorem digits₂_iff {f : ∀ i, Matrix (V i) (W i) R} : Digits₂ u f ↔ Digits (I := Σ i, V i × W i) (u ·.1) fun p => f p.1 p.2.1 p.2.2 := by
  refine exists₂_congr fun S C => ⟨fun h p x e => h _ _ ⟨_, _, e.symm⟩, fun h i x ⟨v, w, e⟩ => h ⟨i, v, w⟩ _ e.symm⟩

namespace Digits
variable {f g : I → R} {n : I → ℕ}

theorem cost_digits_of_hasFewDigits {S : Set R} (fin : S.Finite) (few : HasFewDigits u n) (h : ∀ i, HasGeneratedWeightLeCost S (f i) (n i)) : Digits u f := DigitsOn.cost_digitsOn_of_hasFewDigits fin few (by simpa)
theorem cost (h : Digits u f) : ∃ (S : Set R) (n : _), S.Finite ∧ HasFewDigits u n ∧ ∀ i, HasGeneratedWeightLeCost S (f i) (n i) := by simpa using DigitsOn.cost h
theorem congr (h : Digits u f) (e : ∀ i, f i = g i) : Digits u g := funext e ▸ h
theorem comp (h : Digits u f) (e : J → I) : Digits (u <| e ·) (f <| e ·) := DigitsOn.comp h e
theorem unit (h : Digits u f) (l : Short u' u) : Digits u' f := DigitsOn.unit h l
theorem const (c : R) : Digits u fun _ => c := DigitsOn.finite (by simp)
theorem finite [Finite α] (c : α → R) (e : I → α) : Digits u (c <| e ·) := (DigitsOn.finite (u := u) (Set.finite_range c)).seq id (by simp)
theorem cases [Finite α] {f : α → I → R} (h : ∀ a, Digits u (f a)) (e : I → α) : Digits u fun i => f (e i) i := (DigitsOn.iUnion h).seq id (by simp)
theorem natCast (h : HasFewDigits u n) : Digits u fun i => (n i : R) := cost_digits_of_hasFewDigits Set.finite_empty h fun _ => .natCast _
theorem intCast {n : I → ℤ} (h : HasFewDigits u (n · |>.natAbs)) : Digits u fun i => (n i : R) := cost_digits_of_hasFewDigits Set.finite_empty h fun _ => .intCast _
theorem neg (h : Digits u f) : Digits u fun i => -f i := have ⟨_, _, a, b, h⟩ := h.cost; cost_digits_of_hasFewDigits a b fun i => (h i).neg
theorem map {F : Type} [FunLike F R R'] [RingHomClass F R R'] (h : Digits u f) (φ : F) : Digits u fun i => φ (f i) := (h.image (φ : R →+* R')).seq id (by simp)

theorem add (h : Digits u f) (k : Digits u g) : Digits u fun i => f i + g i :=
  have ⟨_, _, a, b, h⟩ := (h.union k).cost; cost_digits_of_hasFewDigits a (b.add b) fun i => (h i _ (.inl rfl)).add (h i _ (.inr rfl))

theorem mul (h : Digits u f) (k : Digits u g) : Digits u fun i => f i * g i :=
  have ⟨_, _, a, b, h⟩ := (h.union k).cost; cost_digits_of_hasFewDigits a (b.mul b) fun i => (h i _ (.inl rfl)).mul (h i _ (.inr rfl))

theorem sub (h : Digits u f) (k : Digits u g) : Digits u fun i => f i - g i := (h.add k.neg).congr fun _ => by ring

theorem ite {p : I → Prop} [DecidablePred p] (h : Digits u f) (k : Digits u g) : Digits u fun i => if p i then f i else g i :=
  (h.union k).seq id fun i => by split <;> simp

theorem pow (h : Digits u f) (c : ℕ) : Digits u fun i => f i ^ c := have ⟨_, _, a, b, h⟩ := h.cost; cost_digits_of_hasFewDigits a (b.pow c) fun i => (h i).pow c

theorem prod {u' : J → ℕ} {f : J → R} (h : Digits u' f) {s : ∀ i, Finset (V i)} (e : ∀ i, V i → J) (l : Short u fun i => ∑ v ∈ s i, (u' (e i v) + 1)) :
    Digits u fun i => ∏ v ∈ s i, f (e i v) :=
  have ⟨S, C, h⟩ := h; cost_digits_of_hasFewDigits S.finite_toSet (l.pow C) fun i => prod_pow_eq_pow_sum (s i) _ C ▸ HasGeneratedWeightLeCost.prod fun _ _ => h _ _ rfl

theorem powers [Finite α] (c : α → R) (e : I → α) (l : Short u n) : Digits u fun i => c (e i) ^ n i :=
  cost_digits_of_hasFewDigits (Set.finite_range c) (l.pow 2) fun _ => (HasGeneratedWeightLeCost.mem (by simp)).pow _

theorem power (c : R) (l : Short u n) : Digits u fun i => c ^ n i := powers (fun _ : Unit => c) (fun _ => ()) l

theorem sum {s : ∀ i, Finset (V i)} {f : ∀ i, V i → R} (h : Digits (I := Σ i, s i) (u ·.1) fun p => f p.1 p.2) (few : HasFewDigits u fun i => #(s i)) :
    Digits u fun i => ∑ v ∈ s i, f i v :=
  have ⟨S, C, h⟩ := h
  cost_digits_of_hasFewDigits S.finite_toSet (few.mul ⟨C, fun _ => le_rfl⟩) fun i => by simpa using HasGeneratedWeightLeCost.sum (S := S) (s := s i) (f := f i) (n := fun _ => C ^ (u i + 1)) fun v m => h ⟨i, v, m⟩ _ rfl

theorem finset_sum {s : Finset α} {f : α → I → R} (h : ∀ a ∈ s, Digits u (f a)) : Digits u fun i => ∑ a ∈ s, f a i := by
  simpa [← Finset.sum_apply] using sum_induction f (Digits u) (fun _ _ => add) (const 0) h

theorem finset_prod {s : Finset α} {f : α → I → R} (h : ∀ a ∈ s, Digits u (f a)) : Digits u fun i => ∏ a ∈ s, f a i := by
  simpa [← Finset.prod_apply] using prod_induction f (Digits u) (fun _ _ => mul) (const 1) h

end Digits

theorem Digits₁.seq {f : ∀ i, V i → R} (h : Digits₁ u f) (e : J → I) (v : ∀ j, V (e j)) : Digits (u <| e ·) fun j => f (e j) (v j) :=
  DigitsOn.seq h e fun _ => ⟨_, rfl⟩

theorem Digits₂.seq {f : ∀ i, Matrix (V i) (W i) R} (h : Digits₂ u f) (e : J → I) (v : ∀ j, V (e j)) (w : ∀ j, W (e j)) :
    Digits (u <| e ·) fun j => f (e j) (v j) (w j) := DigitsOn.seq h e fun _ => ⟨_, _, rfl⟩

end Arakelov
