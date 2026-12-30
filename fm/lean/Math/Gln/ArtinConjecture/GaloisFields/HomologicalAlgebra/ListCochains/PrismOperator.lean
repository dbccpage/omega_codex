import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LabelsAndPoints
variable {α V W : Type*} [AddCommGroup V] [AddCommGroup W]

def dl : (List α → V) → List α → V
  | _, [] => 0
  | g, x :: s => g s - dl (fun t => g (x :: t)) s

def pr (P : α → α) : (List α → V) → List α → V
  | _, [] => 0
  | f, x :: s => f (x :: P x :: s.map P) - pr P (fun t => f (x :: t)) s

theorem listCoboundary_sub (s : List α) : ∀ f g : List α → V, dl (fun t => f t - g t) s = dl f s - dl g s := by
  induction s with
  | nil => intro f g; simp [dl]
  | cons x s ih => intro f g; simp only [dl, ih]; abel

theorem listPrism_sub (P : α → α) (s : List α) : ∀ f g : List α → V, pr P (fun t => f t - g t) s = pr P f s - pr P g s := by
  induction s with
  | nil => intro f g; simp [pr]
  | cons x s ih => intro f g; simp only [pr, ih]; abel

theorem listCoboundary_map (P : α → α) (s : List α) : ∀ g : List α → V, dl g (s.map P) = dl (fun t => g (t.map P)) s := by
  induction s with
  | nil => intro g; simp [dl]
  | cons x s ih => intro g; simp only [List.map_cons, dl, ih]

theorem htpy (P : α → α) (s : List α) :
    ∀ f : List α → V, pr P (dl f) s + dl (pr P f) s = f (s.map P) - f s := by
  induction s with
  | nil => intro f; simp [pr, dl]
  | cons x s ih =>
    intro f
    simp only [pr, dl, listCoboundary_sub, listPrism_sub, listCoboundary_map, List.map_cons]
    have h := ih (fun t => f (x :: t))
    beta_reduce at h
    linear_combination (norm := abel) h

theorem listPrism_eq_zero (P : α → α) (S : α → Prop) (s : List α) : ∀ f : List α → V, (∀ e ∈ s, S e ∧ S (P e)) →
    (∀ t, t.length = s.length + 1 → (∀ e ∈ t, S e) → f t = 0) → pr P f s = 0 := by
  induction s with
  | nil => intro f _ _; simp [pr]
  | cons x s ih =>
    intro f hs hf
    obtain ⟨⟨hx, hPx⟩, hs⟩ := List.forall_mem_cons.1 hs
    rw [pr, hf _ (by simp) (by simpa [List.forall_mem_cons, hx, hPx] using fun e he => (hs e he).2),
      ih _ hs fun t ht hm => hf _ (by simp [ht]) (List.forall_mem_cons.2 ⟨hx, hm⟩), sub_zero]

theorem listPrism_map (P P' A : α → α) (M : V →+ W) (S : α → Prop) (s : List α) :
    ∀ (f : List α → V) (f' : List α → W), (∀ e ∈ s, S e ∧ S (P e) ∧ P' (A e) = A (P e)) →
    (∀ t : List α, (∀ e ∈ t, S e) → f' (t.map A) = M (f t)) → pr P' f' (s.map A) = M (pr P f s) := by
  induction s with
  | nil => intro f f' _ _; simp [pr]
  | cons x s ih =>
    intro f f' hs hf
    obtain ⟨⟨hx, hPx, he⟩, hs⟩ := List.forall_mem_cons.1 hs
    have h1 : (s.map A).map P' = (s.map P).map A := by
      rw [List.map_map, List.map_map]; exact List.map_congr_left fun e hm => (hs e hm).2.2
    rw [List.map_cons, pr, pr, map_sub, he, h1,
      ih (fun t => f (x :: t)) (fun t => f' (A x :: t)) hs fun t ht => hf (x :: t) (List.forall_mem_cons.2 ⟨hx, ht⟩),
      ← hf _ (by
        simpa [List.forall_mem_cons, hx, hPx] using fun e he => (hs e he).2.1)]
    rfl

theorem listCoboundary_ofFn {R : Type*} [Ring R] [Module R V] : ∀ (m : ℕ) (g : List α → V) (y : Fin (m + 1) → α),
    dl g (List.ofFn y) = ∑ i : Fin (m + 1), ((-1 : R) ^ i.val) • g (List.ofFn (y ∘ i.succAbove))
  | 0, g, y => by simp [dl, List.ofFn_succ]
  | m + 1, g, y => by
    rw [Fin.sum_univ_succ (n := m + 1), List.ofFn_succ, dl, listCoboundary_ofFn (R := R) m]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.val_succ, pow_succ]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_neg, mul_one, neg_smul]
    congr 3
    rw [List.ofFn_succ]
    simp [Function.comp_def]

end ArtinGaloisProofs.LabelsAndPoints
