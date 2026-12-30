import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Algebra.BigOperators.Field

namespace GaussianCohomology.Formula
open Filter Finset
open scoped Pointwise
variable {P Ψ Λ σ : Type} {c : ℝ}

theorem exists_weights [Fintype P] {K : Set (P → ℝ)} (cv : Convex ℝ K) (ne : K.Nonempty) (h : ∀ v ∈ K, ∃ p, v p ≤ c) :
    ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧ ∑ p, w p = 1 ∧ ∀ v ∈ K, ∑ p, w p * v p ≤ c := by
  classical
  obtain ⟨f, u, lt, ge⟩ := geometric_hahn_banach_open (s := Set.univ.pi fun _ : P => Set.Ioi c) (convex_pi fun _ _ => convex_Ioi c)
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi) cv (Set.disjoint_left.2 fun v a b => let ⟨p, l⟩ := h v b; l.not_gt (a p trivial))
  obtain ⟨w, e⟩ : ∃ w : P → ℝ, ∀ v, f v = -∑ p, w p * v p := ⟨fun p => -f _, fun v => (f.toLinearMap.pi_apply_eq_sum_univ v).trans
    ((sum_congr rfl fun p _ => mul_comm (v p) (f fun j => if p = j then 1 else 0)).trans (by simp only [neg_mul, sum_neg_distrib, neg_neg]; rfl))⟩
  have le (v : P → ℝ) (l : ∀ p, c ≤ v p) : f v ≤ u := closure_minimal (t := {v | f v ≤ u}) (fun v m => (lt v m).le) (isClosed_le f.continuous continuous_const)
    (by rw [closure_pi_set]; exact fun p _ => by simpa using l p)
  obtain ⟨v, m⟩ := ne
  have pos (p) : 0 ≤ w p := by
    by_contra! n
    have l := le (fun q => c + if q = p then (u + 1 - f fun _ => c) / -w p else 0) fun q => le_add_of_nonneg_right <|
      ite_nonneg (div_nonneg (by linarith [le _ fun _ => le_rfl]) (by linarith)) le_rfl
    simp [e, mul_add, sum_add_distrib, div_neg, mul_div_cancel₀ _ n.ne] at l
    linarith
  have big : 0 < ∑ p, w p := (sum_nonneg fun p _ => pos p).lt_of_ne' fun z => by
    have := (lt (fun _ => c + 1) (by simp)).trans_le (ge v m)
    simp [e, (Fintype.sum_eq_zero_iff_of_nonneg pos).1 z] at this
  refine ⟨fun p => w p / ∑ p, w p, fun p => div_nonneg (pos p) big.le, by rw [← sum_div, div_self big.ne'], fun v m => ?_⟩
  have := (le _ fun _ => le_rfl).trans (ge v m)
  simp only [div_mul_eq_mul_div, ← sum_div, div_le_iff₀' big]
  simpa [e, sum_mul] using this

theorem minimax [Fintype σ] [Nonempty Λ] (h : σ → Ψ → Λ → ℝ) (c0 : 0 ≤ c)
    (ours : ∀ ψ ψ' t, 0 ≤ t → t ≤ 1 → ∃ φ, ∀ s l, h s φ l ≤ t * h s ψ l + (1 - t) * h s ψ' l)
    (theirs : ∀ (P : Finset Ψ) s l l' t, 0 ≤ t → t ≤ 1 → ∃ m, ∀ ψ ∈ P, t * h s ψ l + (1 - t) * h s ψ l' ≤ h s ψ m)
    (point : ∀ (I : Type) (U : Ultrafilter I) (l : σ → I → Λ), ∃ ψ, ∀ s, ∀ᶠ i in U, h s ψ (l s i) ≤ c) : ∃ ψ, ∀ s l, h s ψ l ≤ Fintype.card σ * c := by
  classical
  obtain ⟨P, fin⟩ : ∃ P : Finset Ψ, ∀ l : σ → Λ, ∃ ψ ∈ P, ∀ s, h s ψ (l s) ≤ c := by
    by_contra! n
    choose l n using n
    obtain ⟨ψ, k⟩ := point _ (.of atTop) fun s P => l P s
    obtain ⟨P, k, m⟩ := ((eventually_all.2 k).and ((eventually_ge_atTop {ψ}).filter_mono (Ultrafilter.of_le _))).exists
    exact let ⟨s, l⟩ := n P ψ (by simpa using m); l.not_ge (k s)
  let K (s) : Set (P → ℝ) := {v | ∃ l, ∀ p, v p ≤ h s p l}
  have cv (s) : Convex ℝ (K s) := fun v ⟨l, a⟩ v' ⟨l', b⟩ t t' p q e => (theirs P s l l' t p (by linarith)).imp fun m k ψ => le_trans (by
    rw [← e, add_sub_cancel_left]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; gcongr; exacts [a ψ, b ψ]) (k ψ ψ.2)
  have zero (s) : 0 ∈ convexHull ℝ (insert 0 (K s)) := subset_convexHull _ _ (.inl rfl)
  obtain ⟨w, pos, one, k⟩ := exists_weights (c := Fintype.card σ * c) (K := ∑ s, convexHull ℝ (insert 0 (K s))) (convex_sum _ fun _ _ => convex_convexHull ..)
    ⟨_, Set.finsetSum_mem_finsetSum _ _ _ fun s _ => zero s⟩ fun v mem => by
      obtain ⟨v, m, rfl⟩ := (Set.mem_fintype_sum _ _).1 mem
      have this (s) : ∃ l, ∀ p : P, h s p l ≤ c → v s p ≤ c := by
        have m := m s
        rw [convexHull_insert (s := K s) ⟨_, Classical.arbitrary Λ, fun _ => le_rfl⟩, (cv s).convexHull_eq] at m
        obtain ⟨_, rfl, u, ⟨l, k⟩, t, t', a, b, e, q⟩ := mem_convexJoin.1 m
        exact ⟨l, fun p l => by simp [← q]; nlinarith [(k p).trans l]⟩
      choose l k using this
      obtain ⟨ψ, m, l⟩ := fin l
      exact ⟨⟨ψ, m⟩, by simpa using sum_le_sum (s := univ) fun s _ => k s ⟨ψ, m⟩ (l s)⟩
  have cv' : Convex ℝ {v : σ → Λ → ℝ | ∃ ψ, ∀ s l, h s ψ l ≤ v s l} := fun v ⟨ψ, a⟩ v' ⟨ψ', b⟩ t t' p q e => (ours ψ ψ' t p (by linarith)).imp fun φ k s l =>
    (k s l).trans (by rw [← e, add_sub_cancel_left]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; gcongr; exacts [a s l, b s l])
  refine (cv'.sum_mem (z := fun (p : P) s l => h s p l) (fun p _ => pos p) one fun p _ => ⟨p, fun _ _ => le_rfl⟩).imp fun ψ a s l => (a s l).trans ?_
  simpa using k (fun p => h s p l) ((Set.mem_fintype_sum _ _).2 ⟨Pi.single s fun p => h s p l, fun r => by
    obtain rfl | n := eq_or_ne r s
    exacts [subset_convexHull _ _ (.inr ⟨l, by simp⟩), by simpa [n] using zero r], by simp⟩)

end GaussianCohomology.Formula
