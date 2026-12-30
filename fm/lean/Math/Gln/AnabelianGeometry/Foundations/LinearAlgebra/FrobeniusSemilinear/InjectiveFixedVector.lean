import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearAlgebra.SemilinearFixedVectors.Polynomials
import Gln.AnabelianGeometry.Foundations.Curves.LinearAlgebra.SemilinearFixedVectors.CyclicChain
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FrobeniusSemilinear.ChainPolynomialRoots

noncomputable section

namespace PadicSections
namespace G

theorem exists_ne_zero_fixed_of_semilinear_injective (q : ℕ) {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [IsAlgClosed k] (hq0 : (q : k) = 0) (hq2 : 2 ≤ q) (ph : W →+ W)
    (hinj : Function.Injective ph) (hsl : ∀ (c : k) (v : W), ph (c • v) = c ^ q • ph v)
    (v : W) (hv : v ≠ 0) : ∃ u : W, u ≠ 0 ∧ ph u = u := by
  obtain ⟨m, a, hrel, hli⟩ := PadicSections.K.exists_first_relation_iterate (k := k) (⇑ph) v hv
  obtain ⟨e, he⟩ : ∃ e : ℕ → W, ∀ i, e i = (⇑ph)^[i] v := ⟨_, fun _ => rfl⟩
  simp only [← he] at hrel hli
  have hes : ∀ i, ph (e i) = e (i+1) := by
    intro i; rw [he, he, Function.iterate_succ_apply']
  have ha0 : a 0 ≠ 0 := by
    intro ha0
    have hb : ∀ i, ∃ z : k, z ^ q = a (i+1) := fun i => IsAlgClosed.exists_pow_nat_eq _ (by omega)
    choose b hb using hb
    have h1 : ph (∑ i ∈ Finset.range m, b i • e i) = ph (e m) := by
      rw [map_sum, hes m, ← hrel, Finset.sum_range_succ', ha0, zero_smul, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsl, hes, hb]
    have h2 := hinj h1
    have := hli (fun i => if i = m then (-1 : k) else b i) (by
      rw [Finset.sum_range_succ, if_pos (rfl : m = m), ← h2, neg_one_smul, ← sub_eq_add_neg,
        sub_eq_zero]
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_neg (by rw [Finset.mem_range] at hi; omega)]) m (by omega)
    simp at this
  obtain ⟨x, hx0, hxm⟩ := exists_ne_zero_eval_cyclicChainPolynomial_eq_self q hq0 hq2 a ha0 m
  obtain ⟨xs, hxs⟩ : ∃ xs : ℕ → k, ∀ i, xs i = (PadicSections.K.cyclicChainPolynomial q a i).eval x := ⟨_, fun _ => rfl⟩
  have hxm' : xs m = x := by rw [hxs, hxm]
  have xs0 : xs 0 = a 0 * x ^ q := by rw [hxs, PadicSections.K.eval_cyclicChainPolynomial_zero]
  have xsS : ∀ i, xs (i+1) = xs i ^ q + a (i+1) * x ^ q := by
    intro i; rw [hxs, hxs, PadicSections.K.eval_succ]
  refine ⟨∑ i ∈ Finset.range (m+1), xs i • e i, ?_, ?_⟩
  · intro h0
    exact hx0 (by rw [← hxm']; exact hli xs h0 m (by omega))
  · have hphu : ph (∑ i ∈ Finset.range (m+1), xs i • e i) =
        ∑ i ∈ Finset.range m, xs i ^ q • e (i+1) + x ^ q • e (m+1) := by
      rw [map_sum, Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; rw [hsl, hes]
      · rw [hsl, hes, hxm']
    have hu : ∑ i ∈ Finset.range (m+1), xs i • e i =
        ∑ i ∈ Finset.range m, xs i ^ q • e (i+1) +
          (∑ i ∈ Finset.range m, (a (i+1) * x ^ q) • e (i+1) + (a 0 * x ^ q) • e 0) := by
      rw [Finset.sum_range_succ', ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro i _
        rw [xsS, add_smul]
      · rw [xs0]
    have hr : x ^ q • e (m+1) =
        ∑ i ∈ Finset.range m, (a (i+1) * x ^ q) • e (i+1) + (a 0 * x ^ q) • e 0 := by
      rw [← hrel, Finset.smul_sum, Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl; intro i _; rw [smul_smul, mul_comm]
      · rw [smul_smul, mul_comm]
    rw [hphu, hu, hr]

end G
end PadicSections
