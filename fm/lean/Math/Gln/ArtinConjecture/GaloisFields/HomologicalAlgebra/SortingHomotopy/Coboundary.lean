import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Complex.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SortingHomotopyCoboundary
variable {Z : Type}

def ev {k : ℕ} (c : (Fin k → Z) →₀ ℤ) (f : (Fin k → Z) → ℂ) : ℂ := Finsupp.linearCombination ℤ f c

def lift {k k' : ℕ} (F : (Fin k → Z) → (Fin k' → Z) →₀ ℤ) (y : (Fin k → Z) →₀ ℤ) : (Fin k' → Z) →₀ ℤ :=
  Finsupp.linearCombination ℤ F y

def dl {k : ℕ} (f : (Fin k → Z) → ℂ) (x : Fin (k + 1) → Z) : ℂ :=
  ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * f (x ∘ i.succAbove)

def SupportSatisfies {k : ℕ} (P : (Fin k → Z) → Prop) (c : (Fin k → Z) →₀ ℤ) : Prop := ∀ t ∈ c.support, P t

theorem ev_eq {k : ℕ} (c : (Fin k → Z) →₀ ℤ) (f : (Fin k → Z) → ℂ) :
    ev c f = ∑ t ∈ c.support, (c t : ℂ) * f t := by
  unfold ev
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [zsmul_eq_mul]

theorem ev_add {k : ℕ} (c d : (Fin k → Z) →₀ ℤ) (f : (Fin k → Z) → ℂ) : ev (c + d) f = ev c f + ev d f := by
  unfold ev; rw [map_add]

theorem ev_sub {k : ℕ} (c d : (Fin k → Z) →₀ ℤ) (f : (Fin k → Z) → ℂ) : ev (c - d) f = ev c f - ev d f := by
  unfold ev; rw [map_sub]

theorem ev_zero {k : ℕ} (f : (Fin k → Z) → ℂ) : ev (0 : (Fin k → Z) →₀ ℤ) f = 0 := by
  unfold ev; rw [map_zero]

theorem ev_zsmul {k : ℕ} (n : ℤ) (c : (Fin k → Z) →₀ ℤ) (f : (Fin k → Z) → ℂ) : ev (n • c) f = (n : ℂ) * ev c f := by
  unfold ev; rw [map_zsmul, zsmul_eq_mul]

theorem ev_sum {k : ℕ} {ι : Type} (s : Finset ι) (c : ι → (Fin k → Z) →₀ ℤ) (f : (Fin k → Z) → ℂ) :
    ev (∑ i ∈ s, c i) f = ∑ i ∈ s, ev (c i) f := by
  unfold ev; rw [map_sum]

theorem ev_single {k : ℕ} (t : Fin k → Z) (f : (Fin k → Z) → ℂ) : ev (Finsupp.single t (1 : ℤ)) f = f t := by
  unfold ev; rw [Finsupp.linearCombination_single, one_smul]

theorem ev_lift {k k' : ℕ} (F : (Fin k → Z) → (Fin k' → Z) →₀ ℤ) (y : (Fin k → Z) →₀ ℤ) (f : (Fin k' → Z) → ℂ) :
    ev (lift F y) f = ev y (fun t => ev (F t) f) := by
  rw [ev_eq y]
  unfold lift
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ev_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ev_zsmul]

theorem ev_congr {k : ℕ} (c : (Fin k → Z) →₀ ℤ) (f g : (Fin k → Z) → ℂ) (h : ∀ t ∈ c.support, f t = g t) :
    ev c f = ev c g := by
  rw [ev_eq, ev_eq]
  exact Finset.sum_congr rfl fun t ht => by rw [h t ht]

theorem chainEval_add_fun {k : ℕ} (c : (Fin k → Z) →₀ ℤ) (f g : (Fin k → Z) → ℂ) :
    ev c (fun t => f t + g t) = ev c f + ev c g := by
  rw [ev_eq, ev_eq, ev_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem chainEval_sub_fun {k : ℕ} (c : (Fin k → Z) →₀ ℤ) (f g : (Fin k → Z) → ℂ) :
    ev c (fun t => f t - g t) = ev c f - ev c g := by
  rw [ev_eq, ev_eq, ev_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem carr_mono₂ {k : ℕ} {P Q : (Fin k → Z) → Prop} {c : (Fin k → Z) →₀ ℤ} (h : ∀ t, P t → Q t) (hc : SupportSatisfies P c) :
    SupportSatisfies Q c := fun t ht => h t (hc t ht)

theorem carr_zero₂ {k : ℕ} (P : (Fin k → Z) → Prop) : SupportSatisfies P (0 : (Fin k → Z) →₀ ℤ) := by
  intro t ht; simp at ht

theorem carr_single₂ {k : ℕ} {P : (Fin k → Z) → Prop} {t : Fin k → Z} (n : ℤ) (h : P t) :
    SupportSatisfies P (Finsupp.single t n) := by
  intro s hs
  have := Finsupp.support_single_subset hs
  rw [Finset.mem_singleton] at this
  rw [this]; exact h

theorem carr_add₂ {k : ℕ} {P : (Fin k → Z) → Prop} {c d : (Fin k → Z) →₀ ℤ} (hc : SupportSatisfies P c) (hd : SupportSatisfies P d) :
    SupportSatisfies P (c + d) := by
  intro t ht
  rcases Finset.mem_union.1 (Finsupp.support_add ht) with h | h
  exacts [hc t h, hd t h]

theorem carr_zsmul₂ {k : ℕ} {P : (Fin k → Z) → Prop} {c : (Fin k → Z) →₀ ℤ} (n : ℤ) (hc : SupportSatisfies P c) :
    SupportSatisfies P (n • c) := fun t ht => hc t (Finsupp.support_smul ht)

theorem carr_neg₂ {k : ℕ} {P : (Fin k → Z) → Prop} {c : (Fin k → Z) →₀ ℤ} (hc : SupportSatisfies P c) : SupportSatisfies P (-c) := by
  intro t ht; rw [Finsupp.support_neg] at ht; exact hc t ht

theorem carr_sub₂ {k : ℕ} {P : (Fin k → Z) → Prop} {c d : (Fin k → Z) →₀ ℤ} (hc : SupportSatisfies P c) (hd : SupportSatisfies P d) :
    SupportSatisfies P (c - d) := by
  rw [sub_eq_add_neg]; exact carr_add₂ hc (carr_neg₂ hd)

theorem carr_sum₂ {k : ℕ} {ι : Type} {P : (Fin k → Z) → Prop} (s : Finset ι) (c : ι → (Fin k → Z) →₀ ℤ)
    (h : ∀ i ∈ s, SupportSatisfies P (c i)) : SupportSatisfies P (∑ i ∈ s, c i) := by
  intro t ht
  rcases Finset.mem_biUnion.1 (Finsupp.support_finsetSum ht) with ⟨i, hi, ht'⟩
  exact h i hi t ht'

theorem carr_lift₂ {k k' : ℕ} {P : (Fin k' → Z) → Prop} (F : (Fin k → Z) → (Fin k' → Z) →₀ ℤ)
    (y : (Fin k → Z) →₀ ℤ) (h : ∀ t ∈ y.support, SupportSatisfies P (F t)) : SupportSatisfies P (lift F y) := by
  unfold lift
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact carr_sum₂ _ _ fun t ht => carr_zsmul₂ _ (h t ht)

theorem face_cons_zero {k : ℕ} (c : Z) (t : Fin (k + 1) → Z) :
    (Fin.cons c t : Fin (k + 2) → Z) ∘ (0 : Fin (k + 2)).succAbove = t := by
  funext j; simp [Fin.succAbove_zero]

theorem face_cons_succ {k : ℕ} (c : Z) (t : Fin (k + 1) → Z) (i : Fin (k + 1)) :
    (Fin.cons c t : Fin (k + 2) → Z) ∘ i.succ.succAbove = Fin.cons c (t ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem dl_cons_cone_identity {k : ℕ} (f : (Fin (k + 1) → Z) → ℂ) (c : Z) (t : Fin (k + 1) → Z) :
    dl f (Fin.cons c t) = f t - dl (fun s => f (Fin.cons c s)) t := by
  unfold dl
  rw [Fin.sum_univ_succ, face_cons_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, face_cons_succ, pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sign_swap {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (-1 : ℂ) ^ (i.succAbove j).val * (-1 : ℂ) ^ (j.predAbove i).val = -((-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val) := by
  rcases Fin.lt_or_le j.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have hi : i.val = (i.pred (Fin.ne_zero_of_lt h)).val + 1 := by simp; have := Fin.pos_of_ne_zero (Fin.ne_zero_of_lt h); omega
    rw [hi, Fin.val_castSucc]; ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    simp only [Fin.val_succ, Fin.coe_castPred]; ring

theorem coboundary_coboundary₂ {k : ℕ} (G : (Fin k → Z) → ℂ) (x : Fin (k + 2) → Z) : dl (dl G) x = 0 := by
  unfold dl
  simp only [Finset.mul_sum]
  rw [← Finset.sum_product']
  set g : Fin (k + 2) × Fin (k + 1) → ℂ := fun p =>
    (-1 : ℂ) ^ p.1.val * ((-1 : ℂ) ^ p.2.val * G ((x ∘ p.1.succAbove) ∘ p.2.succAbove)) with hg
  have inv : Function.Involutive (fun p : Fin (k + 2) × Fin (k + 1) => (p.1.succAbove p.2, p.2.predAbove p.1)) := by
    intro p
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  have hS : ∑ p : Fin (k + 2) × Fin (k + 1), g p = ∑ p : Fin (k + 2) × Fin (k + 1), g (p.1.succAbove p.2, p.2.predAbove p.1) :=
    (Fintype.sum_equiv inv.toPerm _ _ (fun _ => rfl)).symm
  have hneg : ∀ p : Fin (k + 2) × Fin (k + 1), g (p.1.succAbove p.2, p.2.predAbove p.1) = - g p := by
    intro p
    simp only [hg]
    have e : ((x ∘ (p.1.succAbove p.2).succAbove) ∘ (p.2.predAbove p.1).succAbove) = (x ∘ p.1.succAbove) ∘ p.2.succAbove := by
      funext a; simp only [Function.comp_apply, Fin.succAbove_succAbove_succAbove_predAbove]
    rw [e, ← mul_assoc, sign_swap, ← mul_assoc]; ring
  simp only [hneg, Finset.sum_neg_distrib] at hS
  rw [Finset.univ_product_univ]
  show ∑ p : Fin (k + 2) × Fin (k + 1), g p = 0
  linear_combination hS / 2

end ArtinGaloisProofs.SortingHomotopyCoboundary
