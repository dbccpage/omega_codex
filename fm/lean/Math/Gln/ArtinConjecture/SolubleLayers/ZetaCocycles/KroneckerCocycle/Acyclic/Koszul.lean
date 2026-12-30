import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
open Set Module
open scoped Real ComplexOrder NNReal
namespace ArtinSoluble.Z.K.CechAcyclicity
variable {I I' A : Type} [CommRing A] {θ : I → A} {C C' : List I → A} {s : List I}

def koszulCoboundary (θ : I → A) (C : List I → A) : List I → A
  | [] => 0
  | i :: s => θ i * C s - koszulCoboundary θ (fun t => C (i :: t)) s

theorem koszulCoboundary_prod_mul : koszulCoboundary θ (fun t => (t.map θ).prod * C t) s = (s.map θ).prod * cob C s := by
  induction s generalizing C with
  | nil => simp [koszulCoboundary]
  | cons i s ih =>
    simp only [koszulCoboundary, cob_cons, List.map_cons, List.prod_cons, mul_assoc, mul_left_comm (θ i), ih, cob_mul]; ring

theorem cob_prod {w : I → A} {a : A} (h : ∀ i ∈ s, w i * θ i = a) :
    a * cob (fun t => (t.map w).prod * C t) s = (s.map w).prod * koszulCoboundary θ C s := by
  induction s generalizing C with
  | nil => simp [koszulCoboundary]
  | cons i s ih =>
    simp only [koszulCoboundary, cob_cons, List.map_cons, List.prod_cons, mul_assoc, cob_mul]
    linear_combination -w i * ih (C := fun t => C (i :: t)) (fun j hj => h j (.tail _ hj)) - (s.map w).prod * C s * h i (.head _)

theorem koszulCoboundary_sum [Fintype I'] (a : I' → A) (C : I' → List I → A) :
    koszulCoboundary θ (fun t => ∑ j, a j * C j t) s = ∑ j, a j * koszulCoboundary θ (C j) s := by
  induction s generalizing C with
  | nil => simp [koszulCoboundary]
  | cons i s ih => simp only [koszulCoboundary, ih, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]

variable [Fintype I] {g : I' → I → A} {t : List I'}

def lin (g : I' → I → A) (C : List I → A) : List I' → A
  | [] => C []
  | j :: t => ∑ i, g j i * lin g (fun s => C (i :: s)) t

theorem lin_sub (a : A) : lin g (fun s => a * C s - C' s) t = a * lin g C t - lin g C' t := by
  induction t generalizing C C' with
  | nil => rfl
  | cons j t ih => simp only [lin, ih, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]

theorem lin_zero (h : ∀ s, s.length = t.length → C s = 0) : lin g C t = 0 := by
  induction t generalizing C with
  | nil => exact h _ rfl
  | cons j t ih => exact Finset.sum_eq_zero fun i _ => by rw [ih fun s e => h _ (by simp [e]), mul_zero]

theorem koszulCoboundary_linear_change : koszulCoboundary (fun j => ∑ i, g j i * θ i) (lin g C) t = lin g (koszulCoboundary θ C) t := by
  induction t generalizing C with
  | nil => rfl
  | cons j t ih => simp only [koszulCoboundary, lin, koszulCoboundary_sum, ih, lin_sub, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]

theorem lin_map {P : Type} (e : P → I') (t : List P) : lin g C (t.map e) = lin (fun j => g (e j)) C t := by
  induction t generalizing C with
  | nil => rfl
  | cons j t ih => simp only [List.map_cons, lin, ih]

theorem lin_diag [DecidableEq I] : lin (fun j i => if j = i then θ i else 0) C s = (s.map θ).prod * C s := by
  induction s generalizing C with
  | nil => simp [lin]
  | cons j t ih => simp [lin, ih, mul_assoc]

theorem lin_apply {T : Type} (g : I' → I → T → A) (C : List I → T → A) (z : T) :
    lin g C t z = lin (fun j i => g j i z) (fun s => C s z) t := by
  induction t generalizing C with
  | nil => rfl
  | cons j t ih => simp [lin, ih]

theorem lin_mem (S : ℕ → AddSubmonoid A) (hg : ∀ j i n, ∀ a ∈ S n, g j i * a ∈ S (n + 1))
    (h : ∀ s, s.length = t.length → C s ∈ S 0) : lin g C t ∈ S t.length := by
  induction t generalizing C with
  | nil => exact h _ rfl
  | cons j t ih => exact sum_mem fun i _ => hg _ _ _ _ (ih fun s e => h _ (by simp [e]))

end ArtinSoluble.Z.K.CechAcyclicity
