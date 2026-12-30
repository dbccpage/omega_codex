import Gln.AnabelianGeometry.Foundations.Curves.Nets.Defs

namespace PadicSections
namespace G

open MvPolynomial

theorem exists_eval_sumElim_smul_eq_pow_mul {k : Type} [Field k] (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : IsBihomogeneousForm H) :
    ∃ A B : ℕ, ∀ (c d : k) (v w : Fin 3 → k),
      eval (Sum.elim (c • v) (d • w)) H = c ^ A * d ^ B * eval (Sum.elim v w) H := by
  obtain ⟨A, B, hAB⟩ := hH
  refine ⟨A, B, fun c d v w => ?_⟩
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  obtain ⟨h1, h2⟩ := hAB m hm
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1, h2]
  ring

theorem eval_sumElim_smul_eq_zero_iff {k : Type} [Field k] (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : IsBihomogeneousForm H)
    (c d : k) (hc : c ≠ 0) (hd : d ≠ 0) (v w : Fin 3 → k) :
    eval (Sum.elim (c • v) (d • w)) H = 0 ↔ eval (Sum.elim v w) H = 0 := by
  obtain ⟨A, B, hs⟩ := exists_eval_sumElim_smul_eq_pow_mul H hH
  rw [hs c d v w]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))
    · exact h
  · intro h
    rw [h, mul_zero]

theorem exists_projectivization_rep_mk_eq_smul {k : Type} [Field k] (v : Fin 3 → k) (hv : v ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ (Projectivization.mk k v hv).rep = c • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := k) v hv
  exact ⟨a, a.ne_zero, by rw [← ha, Units.smul_def]⟩

theorem productFormVanishesAt_mk_iff {k : Type} [Field k] (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : IsBihomogeneousForm H)
    (v w : Fin 3 → k) (hv : v ≠ 0) (hw : w ≠ 0) :
    ProductFormVanishesAt H (Projectivization.mk k v hv) (Projectivization.mk k w hw) ↔
      eval (Sum.elim v w) H = 0 := by
  obtain ⟨c, hc, hcv⟩ := exists_projectivization_rep_mk_eq_smul v hv
  obtain ⟨d, hd, hdw⟩ := exists_projectivization_rep_mk_eq_smul w hw
  unfold ProductFormVanishesAt
  rw [hcv, hdw]
  exact eval_sumElim_smul_eq_zero_iff H hH c d hc hd v w

theorem eq_zero_of_smul_add_smul_of_not_multiple {k : Type} [Field k] (u v : Fin 3 → k) (hu : u ≠ 0)
    (hv : ∀ t : k, v ≠ t • u) (x y : k) (h : x • u + y • v = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    rw [zero_smul, add_zero, smul_eq_zero] at h
    exact ⟨h.resolve_right hu, rfl⟩
  · exfalso
    apply hv (-(x / y))
    funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    field_simp
    linear_combination this

end G
end PadicSections
