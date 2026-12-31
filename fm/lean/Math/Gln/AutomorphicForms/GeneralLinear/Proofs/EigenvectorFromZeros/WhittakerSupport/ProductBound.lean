import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerSupport.HeightBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSupportGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.GodementJacquet.AdelicHeight

theorem prod_one_add_pow_mul_exp_pow_le {m e r N e' : ℕ} {R : ℝ} (x l g : Fin m → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx : ∀ i, x i ≤ R) (hg : ∀ i, g i = ((1 + x i) ^ N)⁻¹) :
    (∏ i, ((1 + x i) ^ e * Real.exp (-e' * l i))) ^ r ≤ ((1 + R) ^ (e * r + N)) ^ m * ∏ i, g i * Real.exp (-(e' * r : ℝ) * l i) := by
  rw [← Finset.prod_pow]
  calc _ ≤ ∏ i : Fin m, ((1 + R) ^ (e * r + N) * (g i * Real.exp (-(e' * r : ℝ) * l i))) := by
        refine Finset.prod_le_prod₀ (fun i _ => by have := hx0 i; positivity) fun i _ => ?_
        have a0 : 0 < 1 + x i := by linarith [hx0 i]
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, hg i, show (r : ℝ) * (-e' * l i) = -(e' * r : ℝ) * l i by ring, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_left₀ a0.le (by linarith [hx i]) _
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem itg_mul_of_itg_adele {x y : Ad k} (hx : IsIntegralAdele₂ x) (hy : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x * y) := fun v => by
  rw [map_mul, norm_mul]; exact mul_le_one₀ (hx v) (norm_nonneg _) (hy v)

theorem root_extendByOne_last {R : Type} [CommRing R] (t : Fin m → Rˣ) : rt (ex1 t) (Fin.last m) = 1 := by
  simp [rt, ex1]

theorem decayFunction_nonneg (N : ℕ) (M : (Ad k)ˣ) (a : Ad k) : 0 ≤ gz N M a := by
  unfold gz; split_ifs <;> positivity

variable [AdeleTopologyProperties k]
theorem exists_denominator_roots_of_whittaker_ne_zero (A : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k (m + 1)) (hp : St_psi) (hd : St_dif) (hC : EisensteinSums.MirabolicCoefficientProperties) (M : MatApi (Ad k) (m + 1)) (M' : MatApi (Ad k) m) {c : k} (c0 : c ≠ 0)
    (h1 : CoefficientOperatorProperties k (m + 1) c) {F : G k (m + 1) → ℂ} (cF : Continuous F) (iF : IsInvariantRationalUnipotentFromRow (m + 1) F) {M₁ : (Ad k)ˣ} (l : Lev Set.univ M₁ F) (g) :
    ∃ M₀ : (Ad k)ˣ, IsIntegralAdele₂ M₀.val ∧ ∀ (y o : G k m) t, Uni y → IO o → TranslatedWhittakerRestriction c F g (y * dg t * o) ≠ 0 → ∀ i, IsIntegralAdele₂ (M₀.val * (rt t i).val) := by
  obtain ⟨M₀, h⟩ := supp A hc hp hd hC M M' c0 h1 cF iF l g
  obtain ⟨N, N0, hN⟩ := A.den M₀.val
  refine ⟨TestFunctionGauge.natCastIdele k N N0 * M₀, by rw [Units.val_mul, TestFunctionGauge.natCastIdele_val]; exact hN, fun y o t hy ho ne i => ?_⟩
  rw [Units.val_mul, TestFunctionGauge.natCastIdele_val, mul_assoc]
  exact itg_mul_of_itg_adele (TestFunctionGauge.integralAdele_natCast₂ A N) (h y o t hy ho ne i)

theorem awK (hp : St_psi) (hC : EisensteinSums.MirabolicCoefficientProperties) (M : MatApi (Ad k) (m + 1)) (M' : MatApi (Ad k) m) {c : k} {F Θ : G k (m + 1) → ℂ} (cF : Continuous F)
    (iF : IsInvariantRationalUnipotentFromRow (m + 1) F) {S : Finset (Pl k)} {aw : G k m → ℂ}
    (hw : ∀ h y, OnI S h → Ofs S y → glInfiniteComponent y = 1 → co c 0 F (uh h * y) = aw h * co c 0 Θ y)
    (cpt : ∃ C : Set (G k m), IsCompact C ∧ ∀ h, OnI S h → aw h ≠ 0 → ∃ n, ∃ x ∈ C, Uni n ∧ h = n * x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h y, OnI S h → Ofs S y → glInfiniteComponent y = 1 → ‖aw h * co c 0 Θ y‖ ≤ K * ‖co c 0 Θ y‖ := by
  by_cases ex : ∃ ys, Ofs S ys ∧ glInfiniteComponent ys = 1 ∧ co c 0 Θ ys ≠ 0
  · obtain ⟨ys, y1, y2, y3⟩ := ex
    obtain ⟨K, K0, h⟩ := exists_norm_aw_le_of_onI hp hC M M' cF iF hw cpt y1 y2 y3
    exact ⟨K, K0, fun h' y a _ _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h h' a) (norm_nonneg _)⟩
  · refine ⟨0, le_rfl, fun h y _ b d => ?_⟩
    have : co c 0 Θ y = 0 := by_contra fun e => ex ⟨y, b, d, e⟩
    simp [this]

end GeneralLinearForms.Proofs₂.WhittakerSupportGauge
