import Gln.GaussianModel.Foundations.LinearAlgebra.Lattice
import Mathlib.Tactic

namespace FiniteCoverTheory.Shadows.Products
open GaussianFoundations Finset
variable {α ι : Type*} [DecidableEq ι] {p : ℝ} {φ ψ : Finset ι → ℝ} {s : List ι}

def mean (p : ℝ) : List ι → (Finset ι → ℝ) → ℝ
  | [], φ => φ ∅
  | l :: s, φ => mean p s fun T => (1 - p) * φ T + p * φ (insert l T)

theorem mean_const (c : ℝ) : mean p s (fun _ => c) = c := by
  induction s with
  | nil => rfl
  | cons l s ih => simpa only [mean, ← add_mul, sub_add_cancel, one_mul] using ih

theorem mean_add (a b : ℝ) : mean p s (fun T => a * φ T + b * ψ T) = a * mean p s φ + b * mean p s ψ := by
  induction s generalizing φ ψ with
  | nil => rfl
  | cons l s ih => rw [mean, mean, mean, ← ih]; congr; ext; ring

theorem mean_mono (p0 : 0 ≤ p) (p1 : p ≤ 1) (h : ∀ T ⊆ s.toFinset, φ T ≤ ψ T) : mean p s φ ≤ mean p s ψ := by
  induction s generalizing φ ψ with
  | nil => exact h _ (empty_subset _)
  | cons l s ih =>
    rw [List.toFinset_cons] at h
    exact ih fun T t => add_le_add (mul_le_mul_of_nonneg_left (h _ (t.trans (subset_insert ..))) (sub_nonneg.2 p1))
      (mul_le_mul_of_nonneg_left (h _ (insert_subset_insert _ t)) p0)

variable [Lattice α] [OrderBot α] [RankLattice α] {P : α → Prop} {f : α → ℝ} {g : ι → α → ℝ} {c : ι → ℝ} {m η : ℝ}

def Submodular (P : α → Prop) (f : α → ℝ) : Prop := ∀ ⦃X Y⦄, P X → P Y → P (X ⊔ Y) ∧ P (X ⊓ Y) ∧ f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y

variable (p0 : 0 ≤ p) (p1 : p ≤ 1) (rise : ∀ l ⦃X Y⦄, P X → P Y → X ≤ Y → g l Y - g l X ∈ Set.Icc 0 (c l * (rk Y - rk X)))
include p0 p1 rise

theorem le_mean {κ : ℝ} (k : 0 ≤ κ) (n : s.Nodup) (sub : ∀ T ⊆ s.toFinset, Submodular P fun X => f X + ∑ l ∈ T, g l X)
    (h : ∀ w X, P X → m - κ * w ^ 2 ≤ f X + p * ∑ l ∈ s.toFinset, g l X - w * rk X) (w : ℝ) {X : Finset ι → α} (x : ∀ T ⊆ s.toFinset, P (X T)) :
    m - κ * (w ^ 2 + ∑ l ∈ s.toFinset, c l ^ 2) ≤ mean p s fun T => f (X T) + ∑ l ∈ T, g l (X T) - w * rk (X T) := by
  induction s generalizing f w X with
  | nil => simpa [mean] using h w _ (x ∅ (empty_subset _))
  | cons l s ih =>
    obtain ⟨new, n⟩ := List.nodup_cons.1 n
    rw [← List.mem_toFinset] at new
    simp only [List.toFinset_cons, sum_insert new] at sub h x ⊢
    have q := sub_nonneg.2 p1
    have ins {T} (t : T ⊆ s.toFinset) (Y) : ∑ i ∈ insert l T, g i Y = g l Y + ∑ i ∈ T, g i Y := sum_insert fun h => new (t h)
    let Φ T Y := f Y + ∑ i ∈ T, g i Y - w * rk Y
    have nest : ∀ T ⊆ s.toFinset, ∃ A B, P A ∧ P B ∧ B ≤ A ∧ Φ T A ≤ Φ T (X T) ∧
        Φ T B + g l B ≤ Φ T (X (insert l T)) + g l (X (insert l T)) := fun T t => by
      have a := x T (t.trans (subset_insert ..))
      have b := x _ (insert_subset_insert l t)
      obtain ⟨u, i, e⟩ := sub T (t.trans (subset_insert ..)) a b
      by_cases k : Φ T (X T ⊔ X (insert l T)) ≤ Φ T (X T)
      · exact ⟨_, _, u, b, le_sup_right, k, le_rfl⟩
      · refine ⟨_, _, a, i, inf_le_left, le_rfl, ?_⟩
        simp only [Φ] at k ⊢
        linarith [(rise l i b inf_le_right).1, congrArg (w * ·) (rk_sup_add_inf (X T) (X (insert l T)))]
    choose! A B a b le eA eB using nest
    have ih := @ih (fun X => f X + p * g l X) n (fun T t X Y a b => by
      obtain ⟨u, i, e⟩ := sub T (t.trans (subset_insert ..)) a b
      have e' := (sub _ (insert_subset_insert l t) a b).2.2
      simp only [ins t] at e e'
      exact ⟨u, i, by linarith [mul_le_mul_of_nonneg_left e q, mul_le_mul_of_nonneg_left e' p0]⟩) fun w X a => by linarith [h w X a]
    have key := add_le_add (mul_le_mul_of_nonneg_left (ih (w + p * c l) a) q) (mul_le_mul_of_nonneg_left (ih (w - (1 - p) * c l) b) p0)
    rw [← mean_add] at key
    refine le_trans ?_ (key.trans (mean_mono p0 p1 fun T t => ?_))
    · linarith [show 0 ≤ κ * c l ^ 2 * ((1 - p) + p ^ 2) by positivity]
    · simp only [ins t, Φ] at eA eB ⊢
      linarith [mul_le_mul_of_nonneg_left (eA T t) q, mul_le_mul_of_nonneg_left (eB T t) p0,
        mul_le_mul_of_nonneg_left (rise l (b T t) (a T t) (le T t)).2 (mul_nonneg p0 q)]

theorem exists_thin [Fintype ι] (pos : 0 < η) (sub : ∀ T : Finset ι, Submodular P fun X => f X + ∑ l ∈ T, g l X)
    (h : ∀ X, P X → m ≤ f X + p * ∑ l, g l X) (r : ∀ X : α, rk X ≤ 1) (small : ∑ l, c l ^ 2 ≤ η ^ 2) :
    ∃ T : Finset ι, ∀ X, P X → m - 2 * η ≤ f X + ∑ l ∈ T, g l X := by
  by_contra! k
  choose X x k using k
  have e : η⁻¹ * η ^ 2 = η := by field_simp
  have key := le_mean (m := m - η / 4) p0 p1 rise (inv_nonneg.2 pos.le) (univ : Finset ι).nodup_toList (fun T _ => sub T) (fun w X x => ?_) 0 fun T _ => x T
  · have := key.trans ((mean_mono p0 p1 fun T _ => by simpa using (k T).le).trans (mean_const (m - 2 * η)).le)
    rw [toList_toFinset] at this
    linarith [mul_le_mul_of_nonneg_left small (inv_nonneg.2 pos.le)]
  · have a : 0 ≤ η⁻¹ * (w - η * rk X / 2) ^ 2 := by positivity
    have b : η⁻¹ * (w - η * rk X / 2) ^ 2 = η⁻¹ * w ^ 2 - w * rk X + η * rk X ^ 2 / 4 := by field_simp; ring
    rw [toList_toFinset]
    linarith [h X x, mul_le_of_le_one_right pos.le (pow_le_one₀ (n := 2) (rk_nonneg X) (r X))]

end FiniteCoverTheory.Shadows.Products
