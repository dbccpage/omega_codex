import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.SeriesAndEntireFunctions

open Filter Complex Set
open scoped ComplexConjugate Classical NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductShiftBound

theorem psum {α : Type} (s t : Multiset α) (f g : α → ℂ) :
    (s.map f).sum * (t.map g).sum = ((s ×ˢ t).map fun x => f x.1 * g x.2).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, ← ih, Multiset.map_cons, Multiset.sum_cons, add_mul,
      Multiset.map_map, ← Multiset.sum_map_mul_left]
    rfl

theorem poleOn_congr {ι : Type} (Q : ι → ℝ) (I : Set ℝ) (f g : ι → ℂ) (a : ℂ) (h : GeneralLinearForms.DirichletAnalysis.PoleOn Q I f a)
    (e : ∀ p, f p = g p) : GeneralLinearForms.DirichletAnalysis.PoleOn Q I g a := by
  have : f = g := funext e
  rw [← this]
  exact h

def Nf {κ : Type} (E : κ → κ → Prop) (Y : ℝ) (x : (ℝ × κ) × (ℝ × κ)) : ℕ :=
  if x.1.1 + x.2.1 - 2 * Y < 0 then 0 else if E x.1.2 x.2.2 then 1 else 0

theorem pairs {ι κ : Type} (Q : ι → ℝ) (hP : GeneralLinearForms.DirichletAnalysis.DirichletSeriesPoleRules Q) (W : ι → ℝ) (U : κ → ι → ℂ) (E : κ → κ → Prop)
    (h1 : ∀ e e', GeneralLinearForms.DirichletAnalysis.PoleOn Q (Ici 1) (fun p => U e p * conj (U e' p) * W p) (if E e e' then 1 else 0))
    (m : Multiset (ℝ × κ)) (Y : ℝ) (hmax : ∀ x ∈ m, x.1 ≤ Y) (x : (ℝ × κ) × (ℝ × κ)) (hx : x ∈ m ×ˢ m) :
    GeneralLinearForms.DirichletAnalysis.PoleOn Q (Ici 1)
      (fun p => ((Q p ^ (x.1.1 + x.2.1 - 2 * Y) : ℝ) : ℂ) * (U x.1.2 p * conj (U x.2.2 p) * W p)) (Nf E Y x : ℂ) := by
  rw [Multiset.mem_product] at hx
  have hle : x.1.1 + x.2.1 - 2 * Y ≤ 0 := by
    have := hmax _ hx.1
    have := hmax _ hx.2
    linarith
  by_cases hneg : x.1.1 + x.2.1 - 2 * Y < 0
  · have := hP.down _ _ (-(x.1.1 + x.2.1 - 2 * Y)) (by linarith) (h1 x.1.2 x.2.2)
    simp only [neg_neg] at this
    simpa [Nf, hneg] using this
  · have h0 : x.1.1 + x.2.1 - 2 * Y = 0 := by linarith
    have := h1 x.1.2 x.2.2
    simp only [h0, Real.rpow_zero, ofReal_one, one_mul]
    by_cases hE : E x.1.2 x.2.2
    · simpa [Nf, hneg, hE] using this
    · simpa [Nf, hneg, hE] using this

end GeneralLinearForms.Proofs₂.EulerProductShiftBound
