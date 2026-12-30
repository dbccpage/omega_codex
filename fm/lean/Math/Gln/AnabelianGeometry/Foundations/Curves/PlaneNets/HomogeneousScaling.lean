import Gln.AnabelianGeometry.Foundations.Curves.Nets.Defs

open MvPolynomial

namespace PadicSections
namespace G

theorem mvPolynomial_eval_aeval {k : Type} [Field k] {σ τ : Type} (f : MvPolynomial σ k)
    (g : σ → MvPolynomial τ k) (v : τ → k) :
    eval v (aeval g f) = eval (fun i => eval v (g i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

theorem eval_sumElim_smul_of_isBihomogeneousForm {k : Type} [Field k] (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : IsBihomogeneousForm H) :
    ∃ a b : ℕ, ∀ (c c' : k) (u w : Fin 3 → k),
      eval (Sum.elim (c • u) (c' • w)) H = c ^ a * c' ^ b * eval (Sum.elim u w) H := by
  obtain ⟨a, b, hab⟩ := hH
  refine ⟨a, b, fun c c' u w => ?_⟩
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  obtain ⟨h1, h2⟩ := hab d hd
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, h1, h2]
  ring

theorem eval_smul_eq_pow_mul_of_isHomogeneous {k : Type} [Field k] (F : MvPolynomial (Fin 3) k) (d : ℕ)
    (hF : F.IsHomogeneous d) (c : k) (v : Fin 3 → k) :
    eval (c • v) F = c ^ d * eval v F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have h0 := hF (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h0
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : (∑ i, m i) = d := by
    rw [← h0]
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => by simpa using hi)).symm
  rw [this]; ring

end G
end PadicSections
