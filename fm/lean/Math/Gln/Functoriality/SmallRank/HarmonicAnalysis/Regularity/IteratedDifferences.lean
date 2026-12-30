import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.IteratedDifferences
import Mathlib.Algebra.BigOperators.Intervals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BlockUnipotentRadical
open EisensteinContinuation.K (IteratedDifference₅)
theorem iteratedDiff_finset_sum {α ι : Type} (l : List (α → α)) (s : Finset ι) (f : ι → α → ℂ) (x : α) :
    IteratedDifference₅ l (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, IteratedDifference₅ l (f i) x := by
  induction l generalizing x with
  | nil => rfl
  | cons t l ih => simp only [IteratedDifference₅, ih, Finset.sum_sub_distrib]
theorem iteratedDiff_append {α : Type} (p q : List (α → α)) (f : α → ℂ) : IteratedDifference₅ (p ++ q) f = IteratedDifference₅ p (IteratedDifference₅ q f) := by
  induction p with
  | nil => rfl
  | cons t p ih => funext x; simp only [List.cons_append, IteratedDifference₅, ih]
section grp
variable {G : Type} [Group G]
abbrev sm (l : List G) : List (G → G) := l.map fun y u => u * y
theorem iteratedDiff_mul_left (L : List G) (ψ : G → ℂ) (u v : G) :
    IteratedDifference₅ (sm L) (fun y => ψ (u * y)) v = IteratedDifference₅ (sm L) ψ (u * v) := by
  induction L generalizing v with
  | nil => rfl
  | cons y L ih => simp only [List.map_cons, IteratedDifference₅, ih, mul_assoc]
theorem iteratedDiff_mul_right_eq_conj (p : List G) (w : G) (ξ : G → ℂ) (u : G) :
    IteratedDifference₅ (sm p) (fun x => ξ (x * w)) u = IteratedDifference₅ (sm (p.map fun y => w⁻¹ * y * w)) ξ (u * w) := by
  induction p generalizing u with
  | nil => rfl
  | cons y p ih =>
    simp only [List.map_cons, IteratedDifference₅, ih]
    congr 2
    simp only [mul_assoc, mul_inv_cancel_left]
theorem iteratedDiff_cons_eq_sum_range (w : ℕ → G) (N : ℕ) {y : G} (h0 : w 0 = 1) (hN : w N = y) (L : List G) (χ : G → ℂ) (u : G) :
    IteratedDifference₅ (sm (y :: L)) χ u = ∑ i ∈ Finset.range N, IteratedDifference₅ (sm ((w i)⁻¹ * w (i + 1) :: L)) χ (u * w i) := by
  simp only [List.map_cons, IteratedDifference₅]
  have := Finset.sum_range_sub (fun i => IteratedDifference₅ (sm L) χ (u * w i)) N
  simp only [hN, h0, mul_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, mul_inv_cancel_left]
theorem sub_bound (ψ : G → ℂ) (T : List G) (Ac : ℕ → Set G) (W Ct : Set G) (U : ℕ → Set G) (N J : ℕ) (A0 : ℝ)
    (hconj : ∀ r w z, w ∈ W → z ∈ Ac (r + 1) → w⁻¹ * z * w ∈ Ac r)
    (hch : ∀ y ∈ Ct, ∃ w : ℕ → G, w 0 = 1 ∧ w N = y ∧ ∀ i < N, w i ∈ W ∧ ∀ r ≤ J, (w i)⁻¹ * w (i + 1) ∈ Ac r)
    (hU : ∀ m < J, ∀ u w, u ∈ U m → w ∈ W → u * w ∈ U (m + 1))
    (base : ∀ p : List G, p.length = J → (∀ y ∈ p, y ∈ Ac 0) → ∀ u ∈ U J, ‖IteratedDifference₅ (sm (p ++ T)) ψ u‖ ≤ A0) :
    ∀ (l p : List G) (u : G), p.length + l.length = J → (∀ y ∈ l, y ∈ Ct) → (∀ y ∈ p, y ∈ Ac l.length) →
      u ∈ U p.length → ‖IteratedDifference₅ (sm (p ++ l ++ T)) ψ u‖ ≤ (N : ℝ) ^ l.length * A0 := by
  intro l
  induction l with
  | nil =>
    intro p u h1 _ h2 h3
    simp only [List.length_nil, add_zero] at h1 h2
    simpa using base p h1 h2 u (h1 ▸ h3)
  | cons y l ih =>
    intro p u h1 h2 h3 h4
    obtain ⟨w, w0, wN, hw⟩ := hch y (h2 y (by simp))
    simp only [List.length_cons] at h1 h3 ⊢
    have e : IteratedDifference₅ (sm (p ++ y :: l ++ T)) ψ u = ∑ i ∈ Finset.range N,
        IteratedDifference₅ (sm ((p.map fun x => (w i)⁻¹ * x * w i) ++ [(w i)⁻¹ * w (i + 1)] ++ l ++ T)) ψ (u * w i) := by
      have a : sm (p ++ y :: l ++ T) = sm p ++ sm (y :: (l ++ T)) := by simp
      rw [a, iteratedDiff_append]
      have b : IteratedDifference₅ (sm (y :: (l ++ T))) ψ = fun x => ∑ i ∈ Finset.range N,
          IteratedDifference₅ (sm ((w i)⁻¹ * w (i + 1) :: (l ++ T))) ψ (x * w i) := funext fun x => iteratedDiff_cons_eq_sum_range w N w0 wN _ ψ x
      rw [b, iteratedDiff_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iteratedDiff_mul_right_eq_conj]
      have c : sm ((p.map fun x => (w i)⁻¹ * x * w i) ++ [(w i)⁻¹ * w (i + 1)] ++ l ++ T) =
          sm (p.map fun x => (w i)⁻¹ * x * w i) ++ sm ((w i)⁻¹ * w (i + 1) :: (l ++ T)) := by simp
      rw [c, iteratedDiff_append]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.range N, ‖IteratedDifference₅ (sm ((p.map fun x => (w i)⁻¹ * x * w i) ++ [(w i)⁻¹ * w (i + 1)] ++ l ++ T)) ψ (u * w i)‖ ≤
        (N : ℝ) ^ l.length * A0 := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      refine ih _ _ (by simp; omega) (fun x hx => h2 x (by simp [hx])) (fun x hx => ?_) ?_
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
          exact hconj _ _ _ (hw i hi').1 (h3 x' hx')
        · rw [List.mem_singleton.1 hx]
          exact (hw i hi').2 _ (by omega)
      · have := hU _ (by omega) _ _ h4 (hw i hi').1
        simpa using this
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans_eq ?_
    simp [pow_succ]
    ring
end grp
end TwistedTraceFormula.S.BlockUnipotentRadical
