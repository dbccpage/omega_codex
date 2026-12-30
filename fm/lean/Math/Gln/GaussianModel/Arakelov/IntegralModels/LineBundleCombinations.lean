import Gln.GaussianModel.Arakelov.IntegralModels.MultihomogeneousForms

noncomputable section
namespace Arakelov.Statement
open MvPolynomial Finset
variable {ι : Type} [Fintype ι] {r : ℕ} {P : MvPolynomial ι ℝ}

theorem isHomogeneous_chern (a : ι → ℤ) : (chern a).IsHomogeneous 1 := sum_mem (S := homogeneousSubmodule ..) fun _ _ => zsmul_mem (isHomogeneous_X ..) _

theorem isHomogeneous_power (r) (c : (ι → ℤ) →₀ ℝ) : (power r c).IsHomogeneous r :=
  sum_mem (S := homogeneousSubmodule ..) fun a _ => Submodule.smul_mem _ _ (by simpa using (isHomogeneous_chern a).pow r)

theorem coeff_linear_pow (a : ι → ℝ) (m : ι →₀ ℕ) :
    (∏ i, (m i).factorial : ℕ) * ((∑ i, a i • X i : MvPolynomial ι ℝ) ^ m.degree).coeff m = m.degree.factorial * ∏ i, a i ^ m i := by
  rw [coeff_linearCombination_X_pow_of_fintype, ite_eq_left (by rfl), ← mul_assoc, ← Nat.cast_mul, ← Finsupp.multinomial_of_support_subset (subset_univ _),
    Nat.multinomial_spec, Finsupp.prod_pow, Finsupp.degree_eq_sum]

theorem coeff_power (c : (ι → ℤ) →₀ ℝ) (m : ι →₀ ℕ) :
    (∏ i, (m i).factorial : ℕ) * (power m.degree c).coeff m = m.degree.factorial * c.sum fun a x => x * ∏ i, (a i : ℝ) ^ m i := by
  simp only [power, Finsupp.sum, coeff_sum, mul_sum, chern, ← Int.cast_smul_eq_zsmul ℝ, coeff_smul, smul_eq_mul]
  exact sum_congr rfl fun a _ => by rw [mul_left_comm, coeff_linear_pow, mul_left_comm]

theorem exists_moments {N : Type} {φ : N → ℝ} {s : ι → Set N} (h : ∀ i, (φ '' s i).Infinite) (n : ℕ) (t : (ι →₀ ℕ) → ℝ) :
    ∃ c : (ι → N) →₀ ℝ, (∀ a ∈ c.support, ∀ i, a i ∈ s i) ∧ ∀ m : ι →₀ ℕ, m.degree ≤ n → (c.sum fun a x => x * ∏ i, φ (a i) ^ m i) = t m := by
  classical
  let D := {m : ι →₀ ℕ | m.degree ≤ n}
  have : Fintype D := (Finsupp.finite_of_degree_le n).fintype
  have : Submodule.span ℝ ((fun a (m : D) => ∏ i, φ (a i) ^ m.1 i) '' {a : ι → N | ∀ i, a i ∈ s i}) = ⊤ := by
    refine Submodule.dualAnnihilator_eq_bot_iff.1 (bot_unique fun ℓ k => (Pi.basisFun ℝ D).ext fun m => ?_)
    have := funext_set (p := ∑ m : D, monomial m.1 (ℓ (Pi.single m 1))) (q := 0) _ h fun x p => by
      choose a p e using fun i => p i trivial
      have := (Submodule.mem_dualAnnihilator _).1 k _ (Submodule.subset_span ⟨a, p, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at this
      simpa [eval_monomial, ← e, mul_comm, ← Pi.single_apply, Pi.single_comm] using this
    simpa [coeff_sum, Subtype.val_inj] using congr(($this).coeff m)
  obtain ⟨c, l, e⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 (this.ge (x := (t ·)) trivial)
  exact ⟨c, l, fun m k => by simpa [Finsupp.linearCombination_apply, Finsupp.sum] using congrFun e ⟨m, k⟩⟩

theorem exists_power (h : P.IsHomogeneous r) (n : ℕ) (a₀ : ι → ℤ) :
    ∃ c : (ι → ℤ) →₀ ℝ, (∀ a ∈ c.support, a₀ ≤ a) ∧ power r c = P ∧ ∀ k ≤ n, k ≠ r → power k c = 0 := by
  obtain ⟨c, l, e⟩ := exists_moments (fun i => (Set.Ici_infinite (a₀ i)).image Int.cast_injective.injOn) (n + r)
    fun m => (∏ i, (m i).factorial : ℕ) * P.coeff m / m.degree.factorial
  have (k) (l : k ≤ n + r) : power k c = homogeneousComponent k P := by
    ext m; rw [coeff_homogeneousComponent]; split_ifs with d
    · subst d; refine mul_left_cancel₀ ?_ ((coeff_power c m).trans (by rw [e m l, mul_div_cancel₀ _ (by positivity)])); positivity
    exact (isHomogeneous_power k c).coeff_eq_zero d
  exact ⟨c, l, by simp [this, homogeneousComponent_of_mem h], fun k l n => by simp [this k (by omega), homogeneousComponent_of_mem h, n]⟩

theorem sum_eval_eq (h : P.IsHomogeneous r) (c : (ι → ℤ) →₀ ℝ) : r.factorial * (c.sum fun a x => x * eval (fun i => (a i : ℝ)) P) =
    ∑ m ∈ P.support, (∏ i, (m i).factorial : ℕ) * P.coeff m * (power r c).coeff m := by
  simp only [eval_eq', Finsupp.sum, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun m k => ?_)
  obtain rfl : m.degree = r := by_contra (mem_support_iff.1 k <| h.coeff_eq_zero ·)
  rw [mul_right_comm, coeff_power, Finsupp.sum, mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by ring

end Arakelov.Statement
