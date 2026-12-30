import Mathlib
noncomputable section
open Filter MeasureTheory Function
namespace ArtinSoluble.X.Fr.LargeSieve₂.SieveInequality
variable {G X U : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant]
  {Γ : Subgroup G} [Countable Γ] {D : Set G} [MeasurableSpace U]

theorem fibre {ι : Type} (row : ι → X) {φ : ι → ℂ} (s : Summable φ) (S : Finset X) (h : ∀ a, row a ∉ S → φ a = 0) :
    ‖∑' a, φ a‖ ^ 2 ≤ S.card * ∑' a, ((∑' b : {b // row b = row a}, φ b) * star (φ a)).re ∧
      0 ≤ ∑' a, ((∑' b : {b // row b = row a}, φ b) * star (φ a)).re := by
  classical
  have key (c : X → ℂ) : HasSum (fun a => c (row a) * φ a) (∑ x ∈ S, c x * ∑' b : {b // row b = x}, φ b) := by
    refine (hasSum_sum fun x _ => (hasSum_subtype_iff_indicator.1 (s.subtype {b | row b = x}).hasSum).mul_left (c x)).congr_fun fun a => ?_
    change _ = ∑ x ∈ S, c x * Set.indicator {b | row b = x} φ a
    by_cases m : row a ∈ S <;> simp [Set.indicator_apply, m, h]
  have h1 := key 1
  have h2 := Complex.hasSum_re (key fun x => star (∑' b : {b // row b = x}, φ b)).star
  simp only [star_sum, star_mul', star_star, Pi.one_apply, one_mul] at h1 h2
  rw [h1.tsum_eq, h2.tsum_eq]
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact ⟨(pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq, by positivity⟩

theorem meas_tsum {ι E : Type} [Countable ι] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {f : ι → G → E} (m : ∀ i, Measurable (f i)) : Measurable fun g => ∑' i, f i g := by fun_prop

theorem of_le (fd : IsFundamentalDomain Γ D μ) {ψ : G → ℝ} (m : Measurable ψ) (i : Integrable ψ μ) {P : G → ℂ}
    (h : ∀ g, ‖P g‖ ^ 2 ≤ ∑' a : Γ, ψ (a • g)) (mP : AEStronglyMeasurable P (μ.restrict D)) : eLpNorm P 2 (μ.restrict D) ≤ .ofReal √(∫ g, ψ g ∂μ) := by
  have ma (a : Γ) : Measurable fun g => ψ (a • g) := m.comp (measurable_const_mul a.1)
  have fin := (fd.lintegral_eq_tsum'' (‖ψ ·‖ₑ)).symm.trans_lt i.2
  have int : Integrable (fun g => ∑' a : Γ, ψ (a • g)) (μ.restrict D) := ⟨(meas_tsum ma).aestronglyMeasurable,
    (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans_lt ((lintegral_tsum fun a => (ma a).enorm.aemeasurable).trans_lt fin)⟩
  have pos (g) := (sq_nonneg _).trans (h g)
  rw [fd.integral_eq_tsum'' ψ i, ← integral_tsum (fun a => (ma a).aestronglyMeasurable) fin.ne, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg pos) (by norm_num), ofReal_integral_eq_lintegral_ofReal int (.of_forall pos),
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top mP, eLpNorm', ENNReal.toReal_ofNat]
  gcongr with g
  simpa using ENNReal.ofReal_le_ofReal (h g)

theorem sieve (fd : IsFundamentalDomain Γ D μ) (ν : Measure U) [IsFiniteMeasure ν] {j : U → G} (mj : Measurable j) {χ : U → ℂ} (mχ : Measurable χ)
    (nχ : ∀ u, ‖χ u‖ = 1) (row : G → X) (hrow : ∀ a b g, row a = row b → row (a * g) = row (b * g)) {x₁} (h1 : row 1 = x₁) {f : G → ℂ} (mf : Measurable f)
    (int : Integrable f μ) {B : ENNReal} (hB : B ≠ ⊤) (bd : ∀ u g, ∑' a : Γ, ‖f ((j u)⁻¹ * a * g)‖ₑ ≤ B) {N : ℝ}
    (cnt : ∀ g, ∃ S : Finset X, S.card ≤ N ∧ ∀ u (a : Γ), f ((j u)⁻¹ * a * g) ≠ 0 → row a ∈ S)
    (ξ : G → ℂ) (hξ : ∀ g, ξ g = ∫ u, (∑' a : {a : Γ // row a = x₁}, f ((j u)⁻¹ * a.1.1 * g)) * χ u ∂ν) :
    eLpNorm (fun g => ∫ u, (∑' a : Γ, f ((j u)⁻¹ * a * g)) * χ u ∂ν) 2 (μ.restrict D) ≤
      .ofReal √(N * ‖∫ g, (∫ u, ξ (j u * g) * (χ u)⁻¹ ∂ν) * star (f g) ∂μ‖) := by
  subst h1
  obtain ⟨φ, hφ, mφ⟩ : ∃ φ : G → ℂ, (∀ g, φ g = ∫ u, f ((j u)⁻¹ * g) * χ u ∂ν) ∧ Measurable φ :=
    ⟨_, fun _ => rfl, (StronglyMeasurable.integral_prod_left (f := fun u g => f ((j u)⁻¹ * g) * χ u) (Measurable.stronglyMeasurable (by fun_prop))).measurable⟩
  have fin : B * ν .univ ≠ ⊤ := ENNReal.mul_ne_top hB (measure_ne_top _ _)
  have sum {ι : Type} [Countable ι] {e : ι → Γ} (he : Injective e) (g) :
      ∫ u, (∑' a, f ((j u)⁻¹ * e a * g)) * χ u ∂ν = ∑' a, φ (e a * g) ∧ ∑' a, ‖φ (e a * g)‖ₑ ≤ B * ν .univ := by
    have : ∑' a, ∫⁻ u, ‖f ((j u)⁻¹ * e a * g) * χ u‖ₑ ∂ν ≤ B * ν .univ := by
      rw [← lintegral_tsum fun _ => by fun_prop, ← lintegral_const]
      refine lintegral_mono fun u => ?_
      simpa [← ofReal_norm (χ u), nχ] using (ENNReal.tsum_comp_le_tsum_of_injective he _).trans (bd u g)
    simp only [hφ, ← mul_assoc, ← tsum_mul_right]
    exact ⟨integral_tsum (fun _ => Measurable.aestronglyMeasurable (by fun_prop)) (ne_top_of_le_ne_top fin this),
      (ENNReal.tsum_le_tsum fun _ => enorm_integral_le_lintegral_enorm _).trans this⟩
  have sub := sum (Subtype.val_injective (p := fun a : Γ => row a = row 1))
  replace hξ (g) := (hξ g).trans (sub g).1
  have mξ : Measurable ξ := funext hξ ▸ meas_tsum fun _ => by fun_prop
  have bξ (g) : ‖ξ g‖ ≤ (B * ν .univ).toReal := hξ g ▸ ENNReal.toReal_mono fin (enorm_tsum_le_tsum_enorm.trans (sub g).2)
  have i1 : Integrable (uncurry fun u g => ξ (j u * g) * (χ u)⁻¹ * star (f g)) (ν.prod μ) :=
    ((int.norm.const_mul (B * ν .univ).toReal).comp_snd ν).mono' (Measurable.aestronglyMeasurable (by simp only [Complex.star_def]; fun_prop)) (.of_forall fun x =>
      norm_mul_le_of_le (by rw [norm_mul, norm_inv, nχ, inv_one, mul_one]; exact bξ _) (norm_star _).le)
  have i2 : Integrable (uncurry fun u g => ξ g * (χ u)⁻¹ * star (f ((j u)⁻¹ * g))) (ν.prod μ) :=
    (((MeasurePreserving.id ν).skew_product (g := fun u g => (j u)⁻¹ * g) (by fun_prop) (.of_forall fun _ => map_mul_left_eq_self μ _)).integrable_comp_of_integrable
      i1).congr (.of_forall fun x => by simp [uncurry])
  have e (g) : ∫ u, ξ g * (χ u)⁻¹ * star (f ((j u)⁻¹ * g)) ∂ν = ξ g * star (φ g) := by
    simp only [hφ, Complex.star_def, ← integral_conj, ← integral_const_mul, map_mul, Complex.inv_eq_conj (nχ _)]
    congr 1; ext; ring
  have i3 : Integrable (fun g => ξ g * star (φ g)) μ := i2.integral_prod_right.congr (.of_forall e)
  have eq : ∫ g, (∫ u, ξ (j u * g) * (χ u)⁻¹ ∂ν) * star (f g) ∂μ = ∫ g, ξ g * star (φ g) ∂μ := by
    simp only [← e, ← integral_mul_const]
    rw [← integral_integral_swap i1, ← integral_integral_swap i2]
    congr 1; ext u; rw [← integral_mul_left_eq_self _ (j u)⁻¹]; simp only [mul_inv_cancel_left]
  have N0 : 0 ≤ N := (Nat.cast_nonneg _).trans (cnt 1).choose_spec.1
  have mP : Measurable fun g => ∫ u, (∑' a : Γ, f ((j u)⁻¹ * a * g)) * χ u ∂ν := by
    rw [show (fun g => ∫ u, (∑' a : Γ, f ((j u)⁻¹ * a * g)) * χ u ∂ν) = fun g => ∑' a : Γ, φ (a * g) from funext fun g => (sum injective_id g).1]
    exact meas_tsum fun _ => by fun_prop
  refine (of_le fd (ψ := fun g => N * (ξ g * star (φ g)).re) (by simp only [Complex.star_def]; fun_prop) (i3.re.const_mul N) (fun g => ?_) mP.aestronglyMeasurable).trans ?_
  · obtain ⟨S, le, H⟩ := cnt g
    obtain ⟨e, b⟩ := sum injective_id g
    obtain ⟨cs, pos⟩ := fibre (fun a : Γ => row a) (φ := fun a => φ (a * g)) (.of_enorm (ne_top_of_le_ne_top fin b)) S fun a h => by
      simp [hφ, ← mul_assoc, fun u => not_not.1 (mt (H u a) h)]
    have (a : Γ) : ξ (a * g) = ∑' b : {b : Γ // row b = row a}, φ (b.1 * g) := by
      rw [hξ, ← ((Equiv.mulRight a).subtypeEquiv (p := fun b : Γ => row b = row 1) (q := fun b : Γ => row b = row a) fun b =>
        ⟨fun h => by simpa using hrow _ _ a h, fun h => by simpa using hrow _ _ a.1⁻¹ h⟩).tsum_eq]
      simp [mul_assoc]
    simp only [id] at e
    simp only [e, tsum_mul_left, Subgroup.smul_def, smul_eq_mul, this]
    exact cs.trans (mul_le_mul_of_nonneg_right le pos)
  · rw [eq, integral_const_mul]; gcongr
    exact (integral_re i3).trans_le (RCLike.re_le_norm _)

end ArtinSoluble.X.Fr.LargeSieve₂.SieveInequality
