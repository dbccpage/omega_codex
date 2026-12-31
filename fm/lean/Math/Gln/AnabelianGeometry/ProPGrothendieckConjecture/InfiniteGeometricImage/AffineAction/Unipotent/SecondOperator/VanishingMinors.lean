import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.GradedBasis

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.SO.F
open scoped Classical
variable {k : Type} [Field k] {α β : k} {f g : PolynomialPowerSeries k⟦X⟧}
theorem constant_coeff_eval_eq_sum (l : k) {d : ℕ} (h : ∀ n ≥ d, cf 0 n 0 f = 0) : cf 0 0 0 (fs_e l f) = ∑ n ∈ Finset.range d, cf 0 n 0 f * l ^ n := by
  rw [coeff_eval_polynomial_variable, if_pos rfl, Polynomial.sum]
  show ∑ n ∈ (coeff 0 f).support, cf 0 n 0 f * l ^ n = _
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.range d)) fun n _ o => by rw [cf, Polynomial.notMem_support_iff.1 o, map_zero, zero_mul],
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := (coeff 0 f).support)) fun n _ o => by rw [h n (not_lt.1 fun w => o (Finset.mem_range.2 w)), zero_mul]]
theorem fs_c1 (l : k) (h : ∀ n, cf 0 (n + 1) 0 f = 0) : cf 0 0 0 (fs_e l f) = cf 0 0 0 f := by
  rw [constant_coeff_eval_eq_sum l (d := 1) fun n o => by obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 o); exact h m]; simp
theorem fs_cm (h : ∀ n, cf 0 (n + 1) 0 f = 0) (n : ℕ) : cf 0 n 0 (f * g) = cf 0 0 0 f * cf 0 n 0 g := by
  rw [polynomialPowerSeries_coeff_mul]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  refine Finset.sum_eq_single (0, n) (fun b m o => ?_) fun o => absurd (by simp) o
  obtain ⟨b1, b2⟩ := b
  cases b1 with
  | zero => exact absurd (by simpa using m) o
  | succ b1 => rw [h, zero_mul]
theorem constant_column_generalized_eigenvector {I : Type} [Fintype I] (A g : Matrix I I (PolynomialPowerSeries k⟦X⟧)) (μ : I → k) (o1 : ∀ a b n, cf 0 (n + 1) 0 (A a b) = 0) (hg : ∀ a b, D0 α β (g a b) - (A * g) a b = μ b • g a b) (l : k) (b : I) :
    ∃ d : ℕ, (((A.map (cf 0 0 0)).mulVecLin + μ b • 1 : Module.End k (I → k)) ^ d) (fun i => cf 0 0 0 (fs_e l (g i b))) = 0 := by
  obtain ⟨T, hT⟩ : ∃ T : Module.End k (I → k), T = (A.map (cf 0 0 0)).mulVecLin + μ b • 1 := ⟨_, rfl⟩
  rw [← hT]
  choose D hD using fun i => exists_bound_cf_eq_zero (g i b) 1
  have z : ∀ n ≥ Finset.univ.sup D, ∀ i, cf 0 n 0 (g i b) = 0 := fun n o i => hD i n ((Finset.le_sup (Finset.mem_univ i)).trans o) 0 0 one_pos
  have st : ∀ n : ℕ, T (fun i => cf 0 n 0 (g i b)) = (n + 1 : k) • fun i => cf 0 (n + 1) 0 (g i b) := fun n => funext fun i => by
    have := congrArg (cf 0 n 0) (hg i b)
    simp only [polynomialPowerSeries_coeff_sub, cf_D0_eq_weight_mul_add, polynomialPowerSeries_coeff_smul, mul_apply, polynomialPowerSeries_coeff_sum, fs_cm (o1 i _)] at this
    simp only [hT, LinearMap.add_apply, mulVecLin_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, map_apply, smul_eq_mul]
    linear_combination -this
  have kl : ∀ m n : ℕ, Finset.univ.sup D ≤ n + m → (T ^ m) (fun i => cf 0 n 0 (g i b)) = 0 := fun m => by
    induction m with
    | zero => exact fun n o => funext fun i => z n o i
    | succ m ih => exact fun n o => by rw [pow_succ, Module.End.mul_apply, st, map_smul, ih (n + 1) (by omega), smul_zero]
  refine ⟨Finset.univ.sup D, ?_⟩
  rw [show (fun i => cf 0 0 0 (fs_e l (g i b))) = ∑ n ∈ Finset.range (Finset.univ.sup D), l ^ n • fun i => cf 0 n 0 (g i b) from funext fun i => by
    rw [constant_coeff_eval_eq_sum l fun n o => z n o i, Finset.sum_apply]; exact Finset.sum_congr rfl fun n _ => by simp [mul_comm], map_sum]
  exact Finset.sum_eq_zero fun n _ => by rw [map_smul, kl _ n le_add_self, smul_zero]
theorem exists_proportional_on_low_indices [CharZero k] {I : Type} {κ : k} (k0 : κ ≠ 0) (Lo : I → Prop) (μ : I → k) (η r : I → PolynomialPowerSeries k⟦X⟧) (η1 : ∀ b, D0 κ (2 * κ) (η b) = -μ b • η b) {a1 a2 : I} (l1 : Lo a1) (l2 : Lo a2)
    (h1 : cf 1 0 0 (η a1) ≠ 0) (h2 : cf 0 0 1 (η a2) ≠ 0) (m : ∀ a b, Lo a → Lo b → η a * r b - η b * r a = 0) : ∃ lam, ∀ a, Lo a → r a = lam * η a := by
  have e1 : -μ a1 = κ := by have := (weight_eq_of_euler_eigenvector_coeff_ne_zero (η1 a1) h1).1; push_cast at this; linear_combination -this
  have e2 : -μ a2 = 2 * κ := by have := (weight_eq_of_euler_eigenvector_coeff_ne_zero (η1 a2) h2).1; push_cast at this; linear_combination -this
  have E1 : η a1 = C (Polynomial.C (C (cf 1 0 0 (η a1)))) * ww k := by rw [← map_mul, ← map_mul]; exact fs_k1 k0 (by rw [η1, e1])
  have πc : ∀ f n j, (coeff j (mp (constantCoeff (R := k)) f)).coeff n = cf 0 n j f := fun f n j => by simp [mp, cf]
  have π1 : mp (constantCoeff (R := k)) (ww k) = 0 := by simp [mp]
  have π2 : mp (constantCoeff (R := k)) (η a2) = C (Polynomial.C (cf 0 0 1 (η a2))) * X := PowerSeries.ext fun j => Polynomial.ext fun n => by
    rw [πc, coeff_C_mul, Polynomial.coeff_C_mul, coeff_X]
    by_cases o : cf 0 n j (η a2) = 0
    · rw [o]
      split_ifs with w
      · subst w
        cases n with
        | zero => exact absurd o h2
        | succ n => simp [Polynomial.coeff_one]
      · simp
    · obtain ⟨w, rfl⟩ := weight_eq_of_euler_eigenvector_coeff_ne_zero (η1 a2) o
      obtain rfl : j = 1 := Nat.cast_injective (R := k) (mul_right_cancel₀ (mul_ne_zero two_ne_zero k0) (by push_cast; linear_combination w + e2))
      simp
  have π3 : mp (constantCoeff (R := k)) (r a1) = 0 := by
    have := congrArg (mp (constantCoeff (R := k))) (m a1 a2 l1 l2)
    rw [map_sub, map_mul, map_mul, E1, map_mul, π1, mul_zero, zero_mul, zero_sub, map_zero, neg_eq_zero, π2] at this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (fun o => h2 (by simpa using congrArg (fun f => (coeff 0 f).coeff 0) o)) X_ne_zero)
  obtain ⟨r', hr⟩ := exists_eq_variable_mul_of_coeff_zero (f := r a1) fun n j => by rw [← πc, π3]; simp
  have w0 : ww k ≠ 0 := fun o => by simpa using congrArg (fun f => coeff 1 ((coeff 0 f).coeff 0)) o
  refine ⟨C (Polynomial.C (C (cf 1 0 0 (η a1))⁻¹)) * r', fun a la => ?_⟩
  have := m a1 a l1 la
  rw [E1, hr] at this
  have c1 : C (Polynomial.C (C (cf 1 0 0 (η a1))⁻¹)) * C (Polynomial.C (C (cf 1 0 0 (η a1)))) = (1 : PolynomialPowerSeries k⟦X⟧) := by rw [← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ h1]; simp
  have c2 : C (Polynomial.C (C (cf 1 0 0 (η a1)))) * r a = η a * r' := mul_left_cancel₀ w0 (by linear_combination this)
  linear_combination (C (Polynomial.C (C (cf 1 0 0 (η a1))⁻¹))) * c2 - r a * c1
theorem low_minors_eq_zero_of_dual_rows [Infinite k] {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (e : J ⊕ L ≃ I) (g : Matrix I I (PolynomialPowerSeries k⟦X⟧)) (η r : I → PolynomialPowerSeries k⟦X⟧)
    (H : ∀ (N : ℕ) (l : k), ∃ Λ : L → I → PolynomialPowerSeries k⟦X⟧, (∀ a n i, cf 0 (n + 1) 0 (Λ a i) = 0) ∧ (∀ a a', ∑ i, cf 0 0 0 (Λ a i) * cf 0 0 0 (fs_e l (g i (e (.inr a')))) = if a = a' then 1 else 0) ∧ (∀ a b, HasOrderAtLeast N (∑ i, Λ a i * g i (e (.inl b)))) ∧
      ∀ a a', HasOrderAtLeast N ((∑ i, Λ a i * (g *ᵥ η) i) * (∑ i, Λ a' i * (g *ᵥ r) i) - (∑ i, Λ a' i * (g *ᵥ η) i) * ∑ i, Λ a i * (g *ᵥ r) i)) (a b : L) :
    η (e (.inr a)) * r (e (.inr b)) - η (e (.inr b)) * r (e (.inr a)) = 0 := by
  refine fs_e0 fun l => or_zero fun N => ?_
  obtain ⟨Λ, h1, h2, h3, h4⟩ := H N l
  obtain ⟨P, hP⟩ : ∃ P : Matrix L L (PolynomialPowerSeries k⟦X⟧), ∀ a b, P a b = ∑ i, Λ a i * g i (e (.inr b)) := ⟨of fun a b => _, fun _ _ => rfl⟩
  have key : ∀ (x : I → PolynomialPowerSeries k⟦X⟧) a, (∑ i, Λ a i * (g *ᵥ x) i) - (P *ᵥ fun b => x (e (.inr b))) a ∈ oI k N := fun x a => by
    have : ∑ i, Λ a i * (g *ᵥ x) i = ∑ b, (∑ i, Λ a i * g i b) * x b := by
      simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this, ← e.sum_comp, Fintype.sum_sum_type]
    simp only [mulVec, dotProduct, hP]
    rw [add_sub_cancel_right]
    exact sum_mem fun b _ => Ideal.mul_mem_right _ _ (h3 a b)
  have q : ∀ x a, Ideal.Quotient.mk (oI k N) (∑ i, Λ a i * (g *ᵥ x) i) = Ideal.Quotient.mk (oI k N) ((P *ᵥ fun b => x (e (.inr b))) a) := fun x a => Ideal.Quotient.eq.2 (key x a)
  have M1 : ∀ a a', (P *ᵥ fun b => η (e (.inr b))) a * (P *ᵥ fun b => r (e (.inr b))) a' - (P *ᵥ fun b => η (e (.inr b))) a' * (P *ᵥ fun b => r (e (.inr b))) a ∈ oI k N := fun a a' =>
    Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [map_sub, map_mul, map_mul, ← q, ← q, ← q, ← q, ← map_mul, ← map_mul, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (h4 a a'))
  have M2 : ∀ a a', (P.map (fs_e l) *ᵥ (fs_e l ∘ fun b => η (e (.inr b)))) a * (P.map (fs_e l) *ᵥ (fs_e l ∘ fun b => r (e (.inr b)))) a' -
      (P.map (fs_e l) *ᵥ (fs_e l ∘ fun b => η (e (.inr b)))) a' * (P.map (fs_e l) *ᵥ (fs_e l ∘ fun b => r (e (.inr b)))) a ∈ oI k N := fun a a' => by
    simp only [← RingHom.map_mulVec, ← map_mul, ← map_sub]
    exact order_eval_polynomial_variable l (M1 a a')
  obtain ⟨Pi, hPi⟩ := (isUnit_map_eval_of_constant_term_eq_one l P fun a b => (constant_term_eq_coeff_zero.symm.trans (by
    rw [hP, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, constant_term_eq_coeff_zero, constant_term_eq_coeff_zero, fs_c1 l fun n => h1 a n i])).trans (h2 a b)).exists_left_inv
  have M3 := fs_w (oI k N) Pi M2 a b
  rw [mulVec_mulVec, mulVec_mulVec, hPi, one_mulVec, one_mulVec] at M3
  rw [map_sub, map_mul, map_mul]
  exact M3
end ProPGrothendieck.SO.A.U
