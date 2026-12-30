import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.BihomogeneousPrime

namespace PadicSections
namespace G

theorem homogeneousEvalSmul_holds (k : Type) [Field k] : HomogeneousEvalSmul k := by
  intro F d hF c v
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i, m i = d := by
    rw [hF.degree_eq_sum_deg_support hm]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem bihomog_eval_smul {k : Type} [Field k] {h : MvPolynomial (Fin 3 ⊕ Fin 3) k} (hh : IsBihomogeneousForm h) :
    ∃ a b : ℕ, ∀ (c : k) (x y : Fin 3 → k),
      MvPolynomial.eval (Sum.elim (c • x) y) h = c ^ a * MvPolynomial.eval (Sum.elim x y) h ∧
      MvPolynomial.eval (Sum.elim x (c • y)) h = c ^ b * MvPolynomial.eval (Sum.elim x y) h := by
  obtain ⟨a, b, hab⟩ := hh
  refine ⟨a, b, fun c x y => ⟨?_, ?_⟩⟩ <;>
  · rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (hab m hm).1, (hab m hm).2]
    ring

theorem bihom_zero_l {k : Type} [Field k] {h : MvPolynomial (Fin 3 ⊕ Fin 3) k}
    (hh : IsBihomogeneousForm h) (c : k) (hc : c ≠ 0) (x y : Fin 3 → k) :
    MvPolynomial.eval (Sum.elim (c • x) y) h = 0 ↔ MvPolynomial.eval (Sum.elim x y) h = 0 := by
  obtain ⟨a, b, hs⟩ := bihomog_eval_smul hh
  rw [(hs c x y).1, mul_eq_zero]
  exact ⟨fun h => h.resolve_left (pow_ne_zero _ hc), fun h => Or.inr h⟩

theorem bihom_zero_r {k : Type} [Field k] {h : MvPolynomial (Fin 3 ⊕ Fin 3) k}
    (hh : IsBihomogeneousForm h) (c : k) (hc : c ≠ 0) (x y : Fin 3 → k) :
    MvPolynomial.eval (Sum.elim x (c • y)) h = 0 ↔ MvPolynomial.eval (Sum.elim x y) h = 0 := by
  obtain ⟨a, b, hs⟩ := bihomog_eval_smul hh
  rw [(hs c x y).2, mul_eq_zero]
  exact ⟨fun h => h.resolve_left (pow_ne_zero _ hc), fun h => Or.inr h⟩

theorem exists_basis_pair_ker_linearForm {k : Type} [Field k] (l : Module.Dual k (Fin 3 → k)) (hl : l ≠ 0) :
    ∃ u v : Fin 3 → k, l u = 0 ∧ l v = 0 ∧ (∀ s t : k, s • u + t • v = 0 → s = 0 ∧ t = 0) ∧
      ∀ w, l w = 0 → ∃ s t : k, w = s • u + t • v := by
  have hr : LinearMap.range l = ⊤ := by
    obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
      by_contra h
      simp only [ne_eq, not_exists, not_not] at h
      exact hl (LinearMap.ext h)
    rw [eq_top_iff]
    rintro c -
    exact ⟨(c / l v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hk : Module.finrank k (LinearMap.ker l) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker l
    rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this
    omega
  let B := Module.finBasisOfFinrankEq k (LinearMap.ker l) hk
  refine ⟨B 0, B 1, (B 0).2, (B 1).2, ?_, ?_⟩
  · intro s t hst
    have h0 := Fintype.linearIndependent_iff.1 B.linearIndependent ![s, t]
      (by
        rw [Fin.sum_univ_two]
        exact Subtype.ext (by simpa using hst))
    exact ⟨by simpa using h0 0, by simpa using h0 1⟩
  · intro w hw
    refine ⟨B.repr ⟨w, hw⟩ 0, B.repr ⟨w, hw⟩ 1, ?_⟩
    have := congrArg Subtype.val (B.sum_repr ⟨w, hw⟩)
    rw [Fin.sum_univ_two] at this
    simpa using this.symm

theorem exists_polynomial_eval_eq_eval_line {k : Type} [Field k] {ι : Type} (F : MvPolynomial ι k) (x y : ι → k) :
    ∃ q : Polynomial k, ∀ t, q.eval t = MvPolynomial.eval (x + t • y) F := by
  refine ⟨MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) F,
    fun t => ?_⟩
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

theorem eval_line_eq_zero_of_infinite_zeros {k : Type} [Field k] {ι : Type} (F : MvPolynomial ι k) (x y : ι → k)
    (h : {t : k | MvPolynomial.eval (x + t • y) F = 0}.Infinite) :
    ∀ t : k, MvPolynomial.eval (x + t • y) F = 0 := by
  obtain ⟨q, hq⟩ := exists_polynomial_eval_eq_eval_line F x y
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
    (h.mono fun t ht => by simp [Polynomial.IsRoot, hq, ht.out])
  intro t
  rw [← hq, hq0, Polynomial.eval_zero]

theorem eq_of_projectivization_mk_add_smul_eq {k : Type} [Field k] (u v : Fin 3 → k)
    (hind : ∀ s t : k, s • u + t • v = 0 → s = 0 ∧ t = 0) (t t' : k)
    (ht : u + t • v ≠ 0) (ht' : u + t' • v ≠ 0)
    (h : Projectivization.mk k (u + t • v) ht = Projectivization.mk k (u + t' • v) ht') :
    t = t' := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff k _ _ ht ht').1 h
  rw [Units.smul_def, smul_add, smul_smul] at hc
  have e : ((c : k) - 1) • u + ((c : k) * t' - t) • v = 0 := by
    calc ((c : k) - 1) • u + ((c : k) * t' - t) • v
        = ((c : k) • u + ((c : k) * t') • v) - (u + t • v) := by
          simp only [sub_smul, one_smul]; abel
      _ = 0 := by rw [hc, sub_self]
  obtain ⟨h1, h2⟩ := hind _ _ e
  have hc1 : (c : k) = 1 := sub_eq_zero.1 h1
  rw [hc1, one_mul] at h2
  exact (sub_eq_zero.1 h2).symm

theorem add_smul_ne_zero_of_independent {k : Type} [Field k] (u v : Fin 3 → k)
    (hind : ∀ s t : k, s • u + t • v = 0 → s = 0 ∧ t = 0) (t : k) : u + t • v ≠ 0 := by
  intro h
  exact one_ne_zero (hind 1 t (by simpa using h)).1

theorem linePointsInfinite_holds (k : Type) [Field k] [IsAlgClosed k] : LinePointsInfinite k := by
  intro l hl
  obtain ⟨u, v, hu, hv, hind, -⟩ := exists_basis_pair_ker_linearForm l hl
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : k => Projectivization.mk k (u + t • v) (add_smul_ne_zero_of_independent u v hind t)) ?_ ?_
  · intro t t' htt
    exact eq_of_projectivization_mk_add_smul_eq u v hind t t' _ _ htt
  · intro t
    show l (Projectivization.mk k _ _).rep = 0
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := k) (u + t • v) (add_smul_ne_zero_of_independent u v hind t)
    rw [← ha, Units.smul_def, map_smul, map_add, map_smul, hu, hv]
    simp

end G
end PadicSections
