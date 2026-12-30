import Gln.GaussianModel.AllRanks.LabelsAndSlopes.SupportedClasses
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Product
import Gln.GaussianModel.AllRanks.Limit.PlaceSymmetries

noncomputable section

namespace Grand.Series

open Limit Label Finset

variable {n : ℕ} [HasField n] {P : Type} [Setting n P] {E E' : P → ℝ} {w w' D D' : P → ℂ} {c u x v y u' x' v' y' : Class P} {α : Type*}

def avoid (E : P → ℝ) : Ideal (Class P) where
  carrier := {c | LivesOn c {p | E p ≠ 0 → z p = 0}}
  zero_mem' _ _ := zero_mul _
  add_mem' := LivesOn.add
  smul_mem' x _ h := LivesOn.mul_left h x

theorem avoid_mono (h : ∀ p, z p ≠ 0 → E p = 0 → E' p = 0) : avoid E ≤ avoid E' := fun _ l =>
  LivesOn.mono l fun p a e => by_contra fun n => n (a (mt (h p n) e))

theorem cls_mem_avoid {𝕜 : Type} [RCLike 𝕜] {δ : P → 𝕜} (h : ∀ p, E p ≠ 0 → z p ≠ 0 → δ p = 0) : cls δ ∈ avoid E :=
  (livesOn_cls δ).mono fun p a e => by_contra fun n => a (h p e n)

theorem z_mem_avoid (E : P → ℝ) : cls (z : P → ℝ) ∈ avoid E := by
  have := cls_mem_avoid (E := E) (δ := fun p => (chain p).zp 2) fun p _ => (mul_eq_zero.1 ((chain p).z_mul_fibreWeight 2)).resolve_left
  rw [class_fibreWeight two_ne_zero] at this
  have n : (Real.log (2 : ℕ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  exact inv_smul_smul₀ n (cls (z : P → ℝ)) ▸ LivesOn.smul this _

theorem mem_avoid (h : ∀ p, E p ≠ 0 → z p = 0) (c : Class P) : c ∈ avoid E := (LivesOn.univ c).mono fun p _ => h p

def Acts (E : P → ℝ) (w : P → ℂ) : Prop := ∀ ⦃D : P → ℂ⦄, Supported E D → Supported E (w * D)

theorem Acts.one : Acts E 1 := fun _ h => by simpa
theorem Acts.mul (h : Acts E w) (h' : Acts E w') : Acts E (w * w') := fun D s => mul_assoc w w' D ▸ h (h' s)
theorem Acts.prod {s : Finset α} {w : α → P → ℂ} (h : ∀ a ∈ s, Acts E (w a)) : Acts E (∏ a ∈ s, w a) := prod_induction _ _ (fun _ _ => .mul) .one h

structure Slant (E : P → ℝ) (w : P → ℂ) (u x : Class P) : Prop where
  acts : Acts E w
  eq : ∀ {c Z} {D : P → ℂ}, LivesOn c Z → Supported E D → (∀ p ∈ Z, D p ≠ 0 → z p = 0) → c * cls D * u = c * cls (w * D) * x

namespace Slant

theorem one : Slant E 1 u u := ⟨.one, by simp⟩

theorem mul (h : Slant E w u x) (h' : Slant E w' v y) : Slant E (w * w') (u * v) (x * y) :=
  ⟨h.acts.mul h'.acts, fun l s a => by
    rw [mul_assoc w]
    linear_combination u * h'.eq l s a + y * h.eq l (h'.acts s) fun p m n => a p m (right_ne_zero_of_mul n)⟩

theorem prod {s : Finset α} {w : α → P → ℂ} {u x : α → Class P} (h : ∀ a ∈ s, Slant E (w a) (u a) (x a)) :
    Slant E (∏ a ∈ s, w a) (∏ a ∈ s, u a) (∏ a ∈ s, x a) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons a s n ih => simpa only [prod_cons] using (h a (mem_cons_self ..)).mul (ih fun b m => h b (mem_cons_of_mem m))

theorem kill (h : Slant E w u x) (a : c ∈ avoid E) (s : Supported E D) : c * cls D * u = c * cls (w * D) * x :=
  h.eq a s fun _ m n => m (mt s.eq_zero n)

theorem congr (h : Slant E w u x) (s : Supported E D) (s' : Supported E D') (e : ∀ p, z p ≠ 0 → D p = D' p) :
    cls D * u - cls (w * D) * x = cls D' * u - cls (w * D') * x := by
  have := h.eq (.univ 1) (s.sub s') fun p _ n => by_contra fun q => n (sub_eq_zero.2 (e p q))
  rw [cls_sub s.tame s'.tame, show (w * fun p => D p - D' p) = fun p => (w * D) p - (w * D') p from mul_sub w D D',
    cls_sub (h.acts s).tame (h.acts s').tame] at this
  linear_combination this

end Slant

structure Shift (E : P → ℝ) (w : P → ℂ) (u x u' x' : Class P) : Prop extends Slant E w u x where
  mem : x' - x ∈ avoid E
  sub : ∀ {D : P → ℂ}, Supported E D → cls D * (u' - u) = cls (w * D) * (x' - x)

theorem Slant.shift (h : Slant E w u x) : Shift E w u x u x := ⟨h, by simp, by simp⟩

theorem Shift.mul (h : Shift E w u x u' x') (h' : Shift E w' v y v' y') : Shift E (w * w') (u * v) (x * y) (u' * v') (x' * y') := by
  refine ⟨h.1.mul h'.1, Ideal.mul_sub_mul_mem _ h.mem h'.mem, fun {D} s => ?_⟩
  have a := h'.kill h.mem (h.acts s)
  rw [mul_left_comm w'] at a
  rw [mul_assoc w]
  linear_combination u' * h'.sub s + v * h.sub s + (y' - y) * h.sub (h'.acts s) + a + h.kill h'.mem (h'.acts s)

theorem Shift.prod {s : Finset α} {w : α → P → ℂ} {u x u' x' : α → Class P} (h : ∀ a ∈ s, Shift E (w a) (u a) (x a) (u' a) (x' a)) :
    Shift E (∏ a ∈ s, w a) (∏ a ∈ s, u a) (∏ a ∈ s, x a) (∏ a ∈ s, u' a) (∏ a ∈ s, x' a) := by
  induction s using Finset.cons_induction with
  | empty => exact Slant.one.shift
  | cons a s n ih => simpa only [prod_cons] using (h a (mem_cons_self ..)).mul (ih fun b m => h b (mem_cons_of_mem m))

theorem supported_mono (h : Supported E D) (p : ∀ p, 0 ≤ E p) (l : ∀ p, E p ≤ E' p) : Supported E' D :=
  ⟨h.tame, h.le.elim fun M b => ⟨|M|, fun q => (b q).trans (mul_le_mul (le_abs_self M) (l q) (p q) (abs_nonneg M))⟩⟩

theorem supported_sum {s : Finset α} {D : α → P → ℂ} (h : ∀ a ∈ s, Supported E (D a)) : Supported E (∑ a ∈ s, D a) :=
  sum_induction _ (Supported E) (fun _ _ => .add) ⟨.zero, 0, by simp⟩ h

theorem cls_sum' {s : Finset α} {D : α → P → ℂ} (h : ∀ a ∈ s, Tame (D a)) : cls (∑ a ∈ s, D a) = ∑ a ∈ s, cls (D a) := by
  rw [← cls_sum h, sum_fn]

structure Parts (E : P → ℝ) (D : P → ℂ) (s : Finset α) (E' : α → P → ℝ) (D' : α → P → ℂ) : Prop where
  whole : Supported E D
  part : ∀ a ∈ s, Supported (E' a) (D' a)
  inside : ∀ a ∈ s, Supported E (D' a)
  sum : ∀ p, z p ≠ 0 → D p = (∑ a ∈ s, D' a) p

namespace Parts

variable {s : Finset α} {E' : α → P → ℝ} {D' F' : α → P → ℂ} {F : P → ℂ}

theorem mul (h : Parts E D s E' D') (l : Acts E w) (l' : ∀ a ∈ s, Acts (E' a) w) : Parts E (w * D) s E' fun a => w * D' a :=
  ⟨l h.whole, fun a m => l' a m (h.part a m), fun a m => l (h.inside a m), fun p n => by rw [← mul_sum, Pi.mul_apply, h.sum p n]; rfl⟩

theorem mem_avoid (h : Parts E D s E' D') (E₁ : P → ℝ) : cls D - ∑ a ∈ s, cls (D' a) ∈ avoid E₁ := by
  rw [← cls_sum' fun a m => (h.part a m).tame, ← cls_sub h.whole.tame (supported_sum h.inside).tame]
  exact cls_mem_avoid fun p _ n => sub_eq_zero.2 (h.sum p n)

theorem sub_eq (h : Parts E D s E' D') (k : Parts E F s E' F') (e : ∀ p, z p = 0 → D p = F p) (e' : ∀ a ∈ s, ∀ p, z p = 0 → D' a p = F' a p) :
    cls D - cls F = ∑ a ∈ s, (cls (D' a) - cls (F' a)) := by
  rw [sum_sub_distrib, ← cls_sum' fun a m => (h.part a m).tame, ← cls_sum' fun a m => (k.part a m).tame, ← cls_sub h.whole.tame k.whole.tame,
    ← cls_sub (supported_sum h.inside).tame (supported_sum k.inside).tame]
  refine cls_congr fun p => ?_
  by_cases n : z p = 0
  · rw [e p n, Finset.sum_apply, Finset.sum_apply, sum_congr rfl fun a m => e' a m p n, sub_self, sub_self]
  · rw [h.sum p n, k.sum p n]

theorem level {u' x' : α → Class P} (h : Parts E D s E' D') (k : Parts E F s E' F') (l : Slant E w u x) (sh : ∀ a ∈ s, Shift (E' a) w u x (u' a) (x' a))
    (e : ∀ p, z p = 0 → w p * D p = F p) (e' : ∀ a ∈ s, ∀ p, z p = 0 → w p * D' a p = F' a p) :
    ∑ a ∈ s, (cls (D' a) * u' a - cls (F' a) * x' a) = cls D * u - cls F * x := by
  have one (a) (m : a ∈ s) : cls (D' a) * u' a - cls (F' a) * x' a = cls (D' a) * u - cls (F' a) * x := by
    have t := (sh a m).acts (h.part a m)
    have := LivesOn.congr (sh a m).mem t.tame (k.part a m).tame fun p q => by
      by_cases n : E' a p = 0
      · rw [t.eq_zero n, (k.part a m).eq_zero n]
      · exact e' a m p (q n)
    linear_combination (sh a m).sub (h.part a m) + this
  have a := l.congr h.whole (supported_sum h.inside) h.sum
  have b := (h.mul l.acts fun a m => (sh a m).acts).sub_eq k e e'
  rw [mul_sum, cls_sum' fun a m => (h.part a m).tame, cls_sum' fun a m => (l.acts (h.inside a m)).tame] at a
  rw [sum_sub_distrib] at b
  rw [sum_congr rfl one, sum_sub_distrib, ← sum_mul, ← sum_mul]
  linear_combination -a - x * b

end Parts

section Flux

variable {A : Type*} [CommRing A] {k : ℕ}

def cutAt (j : ℤ) (i i' : Fin k) : ℤ := if i' < i then j + 1 else j

def telescope (j : ℤ) (e : Fin k → A) (u : ℤ → Fin k → A) : A := ∑ i, e i * ∏ i' ∈ univ.erase i, u (cutAt j i i') i'

theorem telescope_succ (j : ℤ) (e : Fin (k + 1) → A) (u : ℤ → Fin (k + 1) → A) : telescope j e u =
    telescope j (fun i : Fin k => e i.castSucc) (fun j i => u j i.castSucc) * u j (.last k) + e (.last k) * ∏ i : Fin k, u (j + 1) i.castSucc := by
  simp [telescope, ← filter_ne', prod_filter, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, sum_mul, mul_assoc, cutAt, (Fin.castSucc_ne_last _).symm,
    (Fin.le_last _).not_gt]

theorem telescope_sub (j : ℤ) (u : ℤ → Fin k → A) : telescope j (fun i => u (j + 1) i - u j i) u = ∏ i, u (j + 1) i - ∏ i, u j i := by
  induction k with
  | zero => simp [telescope]
  | succ k ih => rw [telescope_succ, ih fun j i => u j i.castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]; ring

theorem telescope_const (j : ℤ) (x : ℤ → A) : telescope (k := k) j 1 (fun j _ => x j) = ∑ i ∈ range k, x (j + 1) ^ i * x j ^ (k - 1 - i) := by
  induction k with
  | zero => simp [telescope]
  | succ k ih =>
    rw [telescope_succ, Nat.add_sub_cancel, geom_sum₂_succ_eq, ← ih]
    simp [add_comm, mul_comm, Pi.one_def]

end Flux

end Grand.Series
