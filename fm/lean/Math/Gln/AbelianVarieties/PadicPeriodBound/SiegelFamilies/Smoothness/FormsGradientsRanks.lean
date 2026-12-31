import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.OntoDenseUnramified

open Filter Topology MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E
variable {σ : Type} [Fintype σ]

theorem hom_smul {K : Type} [CommRing K] {F : MvPolynomial σ K} {e : ℕ} (h : F.IsHomogeneous e) (a : K) (x : σ → K) :
    eval (a • x) F = a ^ e * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = e := by
    rw [← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem homogeneousComponent_mem_vanishingIdeal {N : Set (σ → ℂ)} (hN : ∀ x ∈ N, ∀ a : ℂ, a • x ∈ N) {F : MvPolynomial σ ℂ} (hF : F ∈ Idl N) {k : ℕ}
    (hk : k ∈ Finset.range (F.totalDegree + 1)) : homogeneousComponent k F ∈ Idl N := fun x hx => by
  have : ∑ j ∈ Finset.range (F.totalDegree + 1), Polynomial.monomial j (eval x (homogeneousComponent j F)) = 0 :=
    Polynomial.funext fun a => by
      have := hF _ (hN x hx a)
      rw [← sum_homogeneousComponent F, map_sum] at this
      rw [Polynomial.eval_zero, ← this, Polynomial.eval_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hom_smul (homogeneousComponent_isHomogeneous j F), Polynomial.eval_monomial, mul_comm]
  have := congrArg (Polynomial.coeff · k) this
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_pos hk, Polynomial.coeff_zero] at this
  exact this

theorem hom_lin {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous 1) (v : σ → ℂ) : fderiv ℂ (ev F) 0 v = eval v F := by
  have h1 := ev_line F 0 v
  simp only [zero_add, hom_smul h, pow_one] at h1
  exact h1.unique (hasDerivAt_mul_const _)

theorem ev_grad (F : MvPolynomial σ ℂ) (x v : σ → ℂ) : fderiv ℂ (ev F) x v = v ⬝ᵥ fun i => eval x (pderiv i F) := by
  classical
  refine (ev_line F x v).unique ?_
  induction F using MvPolynomial.induction_on with
  | C c => simpa [dotProduct] using hasDerivAt_const (0 : ℂ) c
  | add p q a b =>
    convert a.fun_add b using 1
    · simp
    · simp [dotProduct, mul_add, Finset.sum_add_distrib]
  | mul_X p j a =>
    have h2 : HasDerivAt (fun s : ℂ => x j + s * v j) (v j) 0 := (hasDerivAt_mul_const _).const_add _
    convert a.fun_mul h2 using 1
    · simp
    · have e : ∀ i, v i * eval x (pderiv i (p * X j)) = v i * eval x (pderiv i p) * x j + if j = i then eval x p * v i else 0 := fun i => by
        rw [pderiv_mul, map_add, map_mul, map_mul, eval_X]
        by_cases h : j = i
        · subst h
          rw [pderiv_X_self, map_one, if_pos rfl]
          ring
        · rw [pderiv_X_of_ne h, map_zero, if_neg h]
          ring
      simp only [dotProduct, e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul, zero_mul, add_zero, zero_smul]

theorem rank_eq {W B : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup B] [Module ℂ B] [Module.Finite ℂ B]
    (hr : Module.finrank ℂ W = Module.finrank ℂ B) (G : Set (σ → ℂ)) (L : W →ₗ[ℂ] σ → ℂ) (T : (σ → ℂ) →ₗ[ℂ] B)
    (h1 : ∀ u, L u = 0 → u = 0) (h2 : ∀ g ∈ G, ∀ u, L u ⬝ᵥ g = 0) (h3 : ∀ v, T v = 0 → (∀ g ∈ G, v ⬝ᵥ g = 0) → v = 0) :
    Module.finrank ℂ (Submodule.span ℂ G) + Module.finrank ℂ B = Fintype.card σ := by
  classical
  let e := dotProductEquiv ℂ σ
  have he : ∀ v g, e v g = v ⬝ᵥ g := fun _ _ => rfl
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span ℂ G)
  have b := LinearMap.finrank_le_finrank_of_injective
    (f := (e.toLinearMap ∘ₗ L).codRestrict (Submodule.span ℂ G).dualAnnihilator fun u => by
      rw [Submodule.mem_dualAnnihilator]
      exact fun g hg => Submodule.span_le.2 (show G ⊆ LinearMap.ker (e (L u)) from fun g hg => h2 g hg u) hg)
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun u hu => h1 u (e.map_eq_zero_iff.1 (congrArg Subtype.val hu))))
  have c := LinearMap.finrank_le_finrank_of_injective
    (f := T ∘ₗ e.symm.toLinearMap ∘ₗ (Submodule.span ℂ G).dualAnnihilator.subtype)
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun u hu => Subtype.ext (e.symm.map_eq_zero_iff.1 (h3 _ hu fun g hg => by
      rw [← he, e.apply_symm_apply]
      exact (Submodule.mem_dualAnnihilator _).1 u.2 g (Submodule.subset_span hg)))))
  rw [Module.finrank_fintype_fun_eq_card] at a
  omega

theorem choose_T {B W : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ B] (hr : Module.finrank ℂ W = Module.finrank ℂ B)
    {N : Set (σ → ℂ)} (hN : ∀ x ∈ N, ∀ a : ℂ, a • x ∈ N) (T : (σ → ℂ) →L[ℂ] B) (h : ∀ x ∈ closure N, T x = 0 → x = 0)
    (L : W →L[ℂ] σ → ℂ) (hL : ∀ v, L v = 0 → v = 0) : ∃ S : (σ → ℂ) →L[ℂ] B, (∀ v, (T - S) (L v) = 0 → v = 0) ∧
      (∃ c, 0 ≤ c ∧ ∀ x ∈ N, ‖x‖ ≤ c * ‖(T - S) x‖) ∧ ∀ x ∈ closure N, ‖T x‖ ≤ ‖S x‖ → x = 0 := by
  obtain ⟨c, c0, hc⟩ := cone_bd hN T h
  obtain ⟨S, h1, h2⟩ := perturb hr T L hL (ε := 1 / (2 * c)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at h1
  have h3 : ∀ x, 2 * (c * ‖S x‖) ≤ ‖x‖ := fun x => by
    have := mul_le_mul_of_nonneg_left (S.le_opNorm x) c0.le
    have := mul_le_mul_of_nonneg_right h1.le (norm_nonneg x)
    nlinarith
  refine ⟨S, h2, ⟨2 * c, by positivity, fun x hx => ?_⟩, fun x hx e => ?_⟩
  · have a := mul_le_mul_of_nonneg_left (norm_add_le ((T - S) x) (S x)) c0.le
    rw [show (T - S) x + S x = T x by simp] at a
    linarith [hc x hx, h3 x]
  · have a : ‖x‖ ≤ c * ‖T x‖ := closure_minimal (t := {x | ‖x‖ ≤ c * ‖T x‖}) hc (isClosed_le (by fun_prop) (by fun_prop)) hx
    have b := mul_le_mul_of_nonneg_left e c0.le
    exact norm_le_zero_iff.1 (by linarith [h3 x])

end MumfordTateTateForms.LG.LevelRing.E
