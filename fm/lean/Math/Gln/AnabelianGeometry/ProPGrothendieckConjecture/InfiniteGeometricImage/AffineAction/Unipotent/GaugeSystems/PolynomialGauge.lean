import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalLineStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P
variable {k : Type} [Field k]
theorem weight_eq_zero_of_kernel_coeff_ne_zero [CharZero k] {α β c : k} {f : PolynomialPowerSeries k⟦X⟧} (h : D0 α β f + c • f = 0) {i n j : ℕ} (o : cf i n j f ≠ 0) : n = 0 ∧ i * α + j * β + c = 0 := by
  have e (n : ℕ) : (i * α + j * β + c) * cf i n j f + (n + 1) * cf i (n + 1) j f = 0 := by
    have := congrArg (cf i n j) h
    rw [polynomialPowerSeries_coeff_add, cf_D0_eq_weight_mul_add, polynomialPowerSeries_coeff_smul, polynomialPowerSeries_coeff_zero] at this
    linear_combination this
  obtain ⟨d, hd⟩ := exists_bound_cf_eq_zero f (j + 1)
  have z : i * α + j * β + c = 0 := by
    by_contra q
    have (m : ℕ) : ∀ n, d ≤ n + m → cf i n j f = 0 := by
      induction m with
      | zero => exact fun n l => hd n l i j j.lt_succ_self
      | succ m I =>
        intro n l
        have := e n
        rw [I (n + 1) (by omega), mul_zero, add_zero] at this
        exact (mul_eq_zero.1 this).resolve_left q
    exact o (this d n (by omega))
  refine ⟨?_, z⟩
  rcases n with _ | n
  · rfl
  · have := e n
    rw [z, zero_mul, zero_add] at this
    exact absurd ((mul_eq_zero.1 this).resolve_left (Nat.cast_add_one_ne_zero n)) o
def mgX : Polynomial (Polynomial k) →+* PolynomialPowerSeries k⟦X⟧ := Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (Polynomial.C.comp Polynomial.coeToPowerSeries.ringHom))
theorem cf_mgX_eq_ite (q : Polynomial (Polynomial k)) (i n j : ℕ) : cf i n j (mgX q) = if n = 0 then (q.coeff j).coeff i else 0 := by
  simp [cf, mgX, Polynomial.coeff_C, apply_ite (coeff i)]
def coeffwiseDerivative (q : Polynomial (Polynomial k)) : Polynomial (Polynomial k) := q.sum fun j a => Polynomial.monomial j (Polynomial.derivative a)
theorem coeff_coeffwiseDerivative (q : Polynomial (Polynomial k)) (j : ℕ) : (coeffwiseDerivative q).coeff j = Polynomial.derivative (q.coeff j) := by
  simp only [coeffwiseDerivative, Polynomial.coeff_sum, Polynomial.coeff_monomial]
  rw [Polynomial.sum, Finset.sum_ite_eq']
  exact ite_eq_left_iff.2 fun o => by rw [Polynomial.notMem_support_iff.1 o, map_zero]
theorem mgX_X_mul_coeffwiseDerivative (q : Polynomial (Polynomial k)) : mgX (Polynomial.X * coeffwiseDerivative q) = X * dw (mgX q) := polynomialPowerSeries_coeff_ext fun i n j => by
  rcases j with _ | j
  · rw [cf_mgX_eq_ite, cf_zero_X_mul]; simp
  · rw [cf_succ_X_mul, cf_dw_eq_succ_mul, cf_mgX_eq_ite, cf_mgX_eq_ite, Polynomial.coeff_X_mul, coeff_coeffwiseDerivative, Polynomial.coeff_derivative]
    split_ifs <;> ring
theorem eval_one_coeffwiseDerivative (q : Polynomial (Polynomial k)) : (coeffwiseDerivative q).eval 1 = Polynomial.derivative (q.eval 1) := by
  have l : (coeffwiseDerivative q).natDegree ≤ q.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N h => by rw [coeff_coeffwiseDerivative, Polynomial.coeff_eq_zero_of_natDegree_lt h, map_zero]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le l), Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _), Polynomial.derivative_sum]
  simp [coeff_coeffwiseDerivative]
theorem series_derivative_one : dw (1 : PolynomialPowerSeries k⟦X⟧) = 0 := by simpa using polynomialPowerSeries_derivation_mul (f := (1 : PolynomialPowerSeries k⟦X⟧)) (g := 1)
theorem series_derivative_zero : dw (0 : PolynomialPowerSeries k⟦X⟧) = 0 := polynomialPowerSeries_coeff_ext fun i n j => by simp
theorem de_zero_eq_sum_add_X_mul_dw {α β : k} {r : ℕ} (μ : Fin r → k) (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (x : Fin r → PolynomialPowerSeries k⟦X⟧) (a : Fin r) : de α β μ B 0 x a = ∑ c, B a c * x c + X * dw (x a) := by
  simp [de, mulVec, dotProduct]
theorem exists_polynomial_diagonalizing_gauge [CharZero k] [IsAlgClosed k] (wy : LocallyFiniteLineConnections) {κ : k} (κ0 : κ ≠ 0) {r : ℕ} (μ : Fin r → k) (B' : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (o : Fin r → ℕ) (hb : ∀ a b, B' a b ≠ 0 → o a = o b)
    (tm : Tm κ (2 * κ) κ μ μ B' = 0) (bw : PowersBoundedDegree κ (2 * κ) μ B') : ∃ (Bt : Matrix (Fin r) (Fin r) (Polynomial (Polynomial k))) (g h : Matrix (Fin r) (Fin r) (Polynomial k)) (c : Fin r → k) (o' : Fin r → ℕ),
      B' = Bt.map mgX ∧ (∀ a b i j, ((Bt a b).coeff j).coeff i ≠ 0 → (i + 2 * j) * κ = μ b - μ a + κ) ∧ g * h = 1 ∧ h * g = 1 ∧
      g.map Polynomial.derivative + Bt.map (Polynomial.eval 1) * g = g * diagonal (Polynomial.C ∘ c) ∧ ∀ a b, g a b ≠ 0 → o a = o' b := by
  have hg (a b i n j) (w : cf i n j (B' a b) ≠ 0) : n = 0 ∧ i * κ + j * (2 * κ) + (μ a - μ b - κ) = 0 := weight_eq_zero_of_kernel_coeff_ne_zero (congrFun (congrFun tm a) b) w
  obtain ⟨D, hD⟩ := bw
  have dg (a b i n j) (w : cf i n j (B' a b) ≠ 0) : i ≤ D := hD 1 a b i n j (by
    rw [Function.iterate_one, de_zero_eq_sum_add_X_mul_dw, Finset.sum_eq_single b (fun c _ e => by rw [Pi.single_eq_of_ne e, mul_zero]) (fun e => absurd (Finset.mem_univ b) e), Pi.single_eq_same, mul_one]
    rcases eq_or_ne a b with rfl | e
    · rwa [Pi.single_eq_same, series_derivative_one, mul_zero, add_zero]
    · rwa [Pi.single_eq_of_ne e, series_derivative_zero, mul_zero, add_zero])
  have ex (t : Fin r × Fin r × Fin (D + 1)) : ∃ J, ∀ j, cf t.2.2 0 j (B' t.1 t.2.1) ≠ 0 → j < J := by
    by_cases q : ∃ j, cf t.2.2 0 j (B' t.1 t.2.1) ≠ 0
    · obtain ⟨j₀, w₀⟩ := q
      refine ⟨j₀ + 1, fun j w => ?_⟩
      have e : ((j : k) - j₀) * (2 * κ) = 0 := by linear_combination (hg _ _ _ _ _ w).2 - (hg _ _ _ _ _ w₀).2
      rw [Nat.cast_injective (sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (mul_ne_zero two_ne_zero κ0)))]
      exact j₀.lt_succ_self
    · exact ⟨0, fun j w => absurd ⟨j, w⟩ q⟩
  choose Jf hJf using ex
  obtain ⟨J, hJ⟩ := (Set.finite_range Jf).bddAbove
  let Bt : Matrix (Fin r) (Fin r) (Polynomial (Polynomial k)) := of fun a b => ∑ j ∈ Finset.range J, Polynomial.monomial j (∑ i ∈ Finset.range (D + 1), Polynomial.monomial i (cf i 0 j (B' a b)))
  have cB (a b i j) : ((Bt a b).coeff j).coeff i = cf i 0 j (B' a b) := by
    by_cases w : cf i 0 j (B' a b) = 0
    · simp only [Bt, of_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs
      · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs <;> simp [w]
      · simp [w]
    · have l := Nat.lt_succ_of_le (dg _ _ _ _ _ w)
      have l' : j < J := (hJf (a, b, ⟨i, l⟩) j w).trans_le (hJ ⟨_, rfl⟩)
      simp only [Bt, of_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, if_pos l', if_pos l]
  have eB : B' = Bt.map mgX := Matrix.ext fun a b => polynomialPowerSeries_coeff_ext fun i n j => by
    rw [map_apply, cf_mgX_eq_ite, cB]
    split_ifs with n0
    · rw [n0]
    · exact not_not.1 fun w => n0 (hg _ _ _ _ _ w).1
  let Ft : Matrix (Fin r) (Fin r) (Polynomial (Polynomial k)) → Matrix (Fin r) (Fin r) (Polynomial (Polynomial k)) := fun G => G.map (fun q => Polynomial.X * coeffwiseDerivative q) + Bt * G
  have fe (G : Matrix (Fin r) (Fin r) (Polynomial (Polynomial k))) (a b) : Ft G a b = Polynomial.X * coeffwiseDerivative (G a b) + ∑ c, Bt a c * G c b := rfl
  have cb (N : ℕ) : ∀ a b, mgX (Ft^[N] 1 a b) = (de κ (2 * κ) μ B' 0)^[N] (Pi.single b 1) a := by
    induction N with
    | zero => exact fun a b => by simp [one_apply, Pi.single_apply, apply_ite mgX]
    | succ N I =>
      intro a b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', de_zero_eq_sum_add_X_mul_dw, fe, map_add, mgX_X_mul_coeffwiseDerivative, map_sum, I, add_comm]
      exact congrArg (· + _) (Finset.sum_congr rfl fun c _ => by rw [map_mul, I, congrFun (congrFun eB a) c, map_apply])
  have ca (N : ℕ) : (Ft^[N] 1).map (Polynomial.eval 1) = (fun g : Matrix (Fin r) (Fin r) (Polynomial k) => g.map Polynomial.derivative + Bt.map (Polynomial.eval 1) * g)^[N] 1 := by
    induction N with
    | zero =>
      refine Matrix.ext fun a b => ?_
      rw [Function.iterate_zero, Function.iterate_zero, id, id, map_apply, one_apply, one_apply]
      split_ifs <;> simp
    | succ N I =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← I]
      exact Matrix.ext fun a b => by rw [map_apply, fe]; simp [Matrix.add_apply, mul_apply, Polynomial.eval_finsetSum, eval_one_coeffwiseDerivative]
  obtain ⟨g, c, ν, ug, e, lb⟩ := wy k r (fun a => (o a : k)) (Bt.map (Polynomial.eval 1)) D (fun a b w => congrArg _ (hb a b fun z => w (by
      rw [map_apply, show Bt a b = 0 from Polynomial.ext fun j => Polynomial.ext fun i => by rw [cB, z]; simp]; simp))) (fun N a b => by
    rw [← ca, map_apply, Polynomial.eval_eq_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    show ((Ft^[N] 1 a b).coeff j * 1 ^ j).natDegree ≤ D
    rw [one_pow, mul_one]
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => not_not.1 fun w => l.not_ge (hD N a b i 0 j ?_)
    rwa [← cb, cf_mgX_eq_ite, if_pos rfl])
  obtain ⟨⟨g, h, gh, hg'⟩, rfl⟩ := ug
  exact ⟨Bt, g, h, c, fun b => Function.invFun (Nat.cast : ℕ → k) (ν b), eB, fun a b i j w => by linear_combination (hg a b i 0 j (by rwa [← cB])).2, gh, hg', e,
    fun a b w => by show o a = Function.invFun Nat.cast (ν b); rw [← lb a b w]; exact (Function.leftInverse_invFun Nat.cast_injective (o a)).symm⟩
end ProPGrothendieck.SO.A.U
