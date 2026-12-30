import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.Statement

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.ExponentialGroup
open NormedSpace Polynomial
noncomputable section
variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E]

theorem aeval_congr_of_eval_eq_on_roots {n : ℕ} {v : Fin n → ℂ} (hv : Function.Injective v) {γ : E}
    (h : aeval γ (∏ i : Fin n, (X - C (v i))) = 0) {p q : ℂ[X]}
    (hpq : ∀ i : Fin n, p.eval (v i) = q.eval (v i)) : aeval γ p = aeval γ q := by
  obtain ⟨r, hr⟩ : (∏ i : Fin n, (X - C (v i))) ∣ p - q :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hv) fun i =>
      dvd_iff_isRoot.mpr (by rw [IsRoot.def, eval_sub, hpq i, sub_self])
  rw [← sub_eq_zero, ← map_sub, hr, map_mul, h, zero_mul]

theorem exists_algHom_pi_of_aeval_prod_eq_zero {n : ℕ} {v : Fin n → ℂ} (hv : Function.Injective v) {γ : E}
    (h : aeval γ (∏ i : Fin n, (X - C (v i))) = 0) :
    ∃ φ : (Fin n → ℂ) →ₐ[ℂ] E, φ v = γ := by
  have ev : ∀ (f : Fin n → ℂ) (i : Fin n),
      (Lagrange.interpolate Finset.univ v f).eval (v i) = f i := fun f i =>
    Lagrange.eval_interpolate_at_node f hv.injOn (Finset.mem_univ i)
  refine ⟨AlgHom.ofLinearMap ((aeval γ).toLinearMap ∘ₗ Lagrange.interpolate Finset.univ v) ?_ ?_, ?_⟩
  · show aeval γ (Lagrange.interpolate Finset.univ v 1) = 1
    rw [aeval_congr_of_eval_eq_on_roots hv h (q := 1) fun i => by rw [ev, eval_one, Pi.one_apply], map_one]
  · intro f g
    show aeval γ (Lagrange.interpolate Finset.univ v (f * g)) =
      aeval γ (Lagrange.interpolate Finset.univ v f) * aeval γ (Lagrange.interpolate Finset.univ v g)
    rw [← map_mul]
    exact aeval_congr_of_eval_eq_on_roots hv h fun i => by rw [eval_mul, ev, ev, ev, Pi.mul_apply]
  · show aeval γ (Lagrange.interpolate Finset.univ v v) = γ
    rw [aeval_congr_of_eval_eq_on_roots hv h (q := X) fun i => by rw [ev, eval_X], aeval_X]

theorem exp_algHom_pi_apply {n : ℕ} (φ : (Fin n → ℂ) →ₐ[ℂ] E) (w : Fin n → ℂ) :
    exp (φ w) = φ fun i : Fin n => Complex.exp (w i) := by
  let _ : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℂ E
  have hc : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  rw [← map_exp φ hc w, Pi.exp_def, Complex.exp_eq_exp_ℂ]

end

theorem finiteOrderHasLog_of_algHom : FiniteOrderHasLog := by
  intro E _ _ _ γ e he hγ
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ e := ⟨_, Complex.isPrimitiveRoot_exp e he.ne'⟩
  have hv : Function.Injective fun i : Fin e => ζ ^ (i : ℕ) :=
    fun i j hij => Fin.ext (hζ.pow_inj i.2 j.2 hij)
  have hp : (∏ i : Fin e, (X - C (ζ ^ (i : ℕ))) : ℂ[X]) = X ^ e - C 1 := by
    rw [X_pow_sub_C_eq_prod hζ he (one_pow e),
      Fin.prod_univ_eq_prod_range (fun i : ℕ => (X - C (ζ ^ i) : ℂ[X])) e]
    simp only [mul_one]
  obtain ⟨φ, hφ⟩ := exists_algHom_pi_of_aeval_prod_eq_zero (γ := γ) hv (by rw [hp]; simp [hγ])
  refine ⟨φ fun i : Fin e => Complex.log (ζ ^ (i : ℕ)), ?_⟩
  rw [exp_algHom_pi_apply, ← hφ]
  congr 1
  funext i
  exact Complex.exp_log (pow_ne_zero _ (hζ.ne_zero he.ne'))

end AbsoluteGrothendieck.BanachHolomorphicSplitting.ExponentialGroup
