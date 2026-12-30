import Mathlib
namespace PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
open MvPolynomial
variable {E : Type} [Field E]
theorem exists_matrix_poly_eval_eq_symmetric_eval_roots (n : ℕ) (p : MvPolynomial (Fin n) E) (hp : p.IsSymmetric) :
    ∃ F : MvPolynomial (Fin n × Fin n) E, ∀ (g : Matrix (Fin n) (Fin n) E) (β : Fin n → E),
      g.charpoly.roots = Finset.univ.val.map β → eval (fun x => g x.1 x.2) F = eval β p := by
  obtain ⟨q, hq⟩ := (esymmAlgHom_fin_bijective E n).2 ⟨p, hp⟩
  have hq := congrArg Subtype.val hq
  rw [esymmAlgHom_apply] at hq
  refine ⟨aeval (fun i : Fin n => (-1) ^ ((i : ℕ) + 1) *
    (Matrix.of fun u v => (X (u, v) : MvPolynomial (Fin n × Fin n) E)).charpoly.coeff (n - (i + 1))) q,
    fun g β h => ?_⟩
  rw [show p = _ from hq.symm, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simp only [RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  have e : (Matrix.of fun u v => (X (u, v) : MvPolynomial (Fin n × Fin n) E)).map
      (eval fun x => g x.1 x.2) = g := by ext; simp
  have h1 := Polynomial.coeff_eq_esymm_roots_of_card (p := g.charpoly) (by simp [h])
    (k := n - (i + 1)) (by simp)
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, g.charpoly_monic.leadingCoeff, h,
    Nat.sub_sub_self i.2] at h1
  rw [aeval_esymm_eq_multiset_esymm, map_mul, aeval_eq_eval, ← Polynomial.coeff_map,
    ← Matrix.charpoly_map, e, h1, one_mul, ← mul_assoc]
  simp [← mul_pow]

theorem eval_eq_sum_perm_eval {N : ℕ} (d : Fin N → ℕ) (Q : MvPolynomial ((i : Fin N) × Fin (d i)) E) :
    ∃ F : MvPolynomial ((i : Fin N) × Fin (d i) × Fin (d i)) E,
      ∀ (g : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E) (β : (i : Fin N) → Fin (d i) → E),
      (∀ i, (g i).charpoly.roots = Finset.univ.val.map (β i)) →
      eval (fun x => g x.1 x.2.1 x.2.2) F =
        ∑ σ : (i : Fin N) → Equiv.Perm (Fin (d i)), eval (fun x => β x.1 (σ x.1 x.2)) Q := by
  induction Q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨F, hF⟩ := hp
    obtain ⟨G, hG⟩ := hq
    exact ⟨F + G, fun g β h => by simp only [map_add, hF g β h, hG g β h, Finset.sum_add_distrib]⟩
  | monomial m c =>
    choose F hF using fun i => exists_matrix_poly_eval_eq_symmetric_eval_roots (E := E) (d i)
      (∑ τ : Equiv.Perm (Fin (d i)), ∏ a, X (τ a) ^ m ⟨i, a⟩) (fun e => by
        simp only [map_sum, map_prod, map_pow, rename_X]
        exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun _ => rfl)
    refine ⟨C c * ∏ i, rename (fun x => ⟨i, x⟩) (F i), fun g β h => ?_⟩
    have := fun i => hF i (g i) (β i) (h i)
    simp only [map_mul, map_prod, eval_rename, Function.comp_def, this, eval_C, eval_monomial,
      map_sum, map_pow, eval_X, ← Finset.mul_sum]
    rw [Fintype.prod_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sigma]

open Pointwise in
theorem exists_forall_apply_ne_of_not_isOfFinOrder {K A ι : Type} [Group K] [Group A] (s : Finset ι) (χ : ι → K →* A) (c : ι → A)
    (h : ∀ u ∈ s, ∃ k, ¬ IsOfFinOrder (χ u k)) : ∃ k, ∀ u ∈ s, χ u k ≠ c u := by
  by_contra hn
  push Not at hn
  obtain ⟨u, hu, hf⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (s := s) (H := fun u => (χ u).ker)
    (g := fun u => Function.invFun (χ u) (c u)) (Set.eq_univ_of_forall fun k => by
      obtain ⟨u, hu, e⟩ := hn k
      refine Set.mem_iUnion₂.2 ⟨u, hu, ?_⟩
      rw [mem_leftCoset_iff]
      simp [e, Function.invFun_eq ⟨k, e⟩])
  obtain ⟨k, hk⟩ := h u hu
  exact hk (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero hf.1, by
    rw [← map_pow]; exact (χ u).ker.pow_index_mem k⟩)

theorem exists_torus_element_prod_eq_pow_ne_one [CharZero E] {N : ℕ} (d : Fin N → ℕ) (M : ℕ) (hM : 0 < M) (hd : ∀ i, 0 < d i)
    (T : Finset ((i : Fin N) → Fin (d i) → ℤ)) (hT : ∀ u ∈ T, ∃ i a a', u i a ≠ 0 ∧ u i a' = 0)
    (δ : Fin N → Eˣ) : ∃ β : (i : Fin N) → Fin (d i) → Eˣ, (∀ i, ∏ a, β i a = δ i) ∧
      ∀ u ∈ T, (∏ i, ∏ a, β i a ^ u i a) ^ M ≠ 1 := by
  let χ : ((i : Fin N) → Fin (d i) → ℤ) → ((i : Fin N) → Fin (d i) → Eˣ) →* Eˣ := fun u =>
    MonoidHom.mk' (fun β => (∏ i, ∏ a, β i a ^ u i a) ^ M) fun x y => by
      simp [mul_zpow, Finset.prod_mul_distrib, mul_pow]
  let ν : ((i : Fin N) → Fin (d i) → Eˣ) →* Fin N → Eˣ :=
    MonoidHom.mk' (fun β i => ∏ a, β i a) fun x y => by ext1; simp [Finset.prod_mul_distrib]
  let b : (i : Fin N) → Fin (d i) → Eˣ := fun i => Pi.mulSingle ⟨0, hd i⟩ (δ i)
  have e1 : ∀ u i a t, χ u (Pi.mulSingle i (Pi.mulSingle a t)) = (t ^ u i a) ^ M := fun u i a t => by
    simp only [χ, MonoidHom.mk'_apply]
    rw [Finset.prod_eq_single i, Finset.prod_eq_single a] <;> simp +contextual
  have e2 : ∀ i a t, ν (Pi.mulSingle i (Pi.mulSingle a t)) = Pi.mulSingle i t := fun i a t => by
    funext j
    simp only [ν, MonoidHom.mk'_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  obtain ⟨k, hk⟩ := exists_forall_apply_ne_of_not_isOfFinOrder T (fun u => (χ u).comp ν.ker.subtype) (fun u => (χ u b)⁻¹) fun u hu => by
    obtain ⟨i, a, a', h1, h2⟩ := hT u hu
    let t : Eˣ := Units.mk0 2 two_ne_zero
    refine ⟨⟨Pi.mulSingle i (Pi.mulSingle a t) / Pi.mulSingle i (Pi.mulSingle a' t), by
      rw [MonoidHom.mem_ker, map_div, e2, e2, div_self']⟩, fun h => ?_⟩
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, map_div, e1, h2, zpow_zero, one_pow,
      div_one] at h
    obtain ⟨n, hn, h3⟩ := isOfFinOrder_iff_pow_eq_one.1 (h.of_pow hM.ne')
    rw [← zpow_natCast, ← zpow_mul] at h3
    obtain ⟨m, hm, h4⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_iff_zpow_eq_one.2
      ⟨_, mul_ne_zero h1 (by exact_mod_cast hn.ne'), h3⟩)
    have h5 : (2 : E) ^ m = 1 := by simpa [t] using congrArg Units.val h4
    have h6 : 2 ^ m = 1 := by exact_mod_cast h5
    simp [hm.ne'] at h6
  refine ⟨k.1 * b, fun i => ?_, fun u hu h => hk u hu ?_⟩
  · have : ∏ a, k.1 i a = 1 := congrFun k.2 i
    simp [Finset.prod_mul_distrib, this, b]
  · exact eq_inv_of_mul_eq_one_left ((map_mul (χ u) _ _).symm.trans h)
end PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
