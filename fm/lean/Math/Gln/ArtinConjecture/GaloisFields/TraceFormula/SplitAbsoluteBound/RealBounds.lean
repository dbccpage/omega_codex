import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.WeightedConvergence
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.CompactTranslation
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitAbsoluteBound.Cone
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitAbsoluteBound
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem q_gt (x : LocalCorrespondence.LF) : 1 < (x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ x.v

theorem norm_det_le_one_of_integral {x : LocalCorrespondence.LF} {m : ℕ} (g : RamanujanSelberg.KO x.v m) : ‖(g.1.val).det‖ ≤ 1 := by
  obtain ⟨h, hh⟩ := g.2
  rw [← hh]
  show ‖((h.val).map (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers x.F x.v).subtype).det‖ ≤ 1
  have e := RingHom.map_det (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers x.F x.v).subtype h.val
  rw [RingHom.mapMatrix_apply] at e
  rw [← e]
  exact (SymplecticTransfer.mem_int_iff _).1 (h.val.det).2

theorem norm_uniformizer_zpow₂ {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (a : ℤ) : ‖((D.ϖ ^ a : x.Kˣ) : x.K)‖ = (x.q : ℝ) ^ (-a) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, ArtinGaloisProofs.GaugeRightTranslation.norm_pi, _root_.inv_zpow']
  rfl

theorem prod_zpow (q : ℝ) (hq : q ≠ 0) {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, q ^ f i = q ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq]

theorem norm_det {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (μ : Fin m → ℤ) (g : RamanujanSelberg.KO x.v m) :
    ‖(diagonal (fun i => (D.ϖ ^ μ i).val) * g.1.val).det‖ ≤ (x.q : ℝ) ^ (-∑ i, μ i) := by
  rw [det_mul, det_diagonal, norm_mul, norm_prod]
  simp only [norm_uniformizer_zpow₂]
  rw [prod_zpow _ (by have := q_gt x; positivity), Finset.sum_neg_distrib]
  have h1 := norm_det_le_one_of_integral g
  have h2 : (0 : ℝ) ≤ (x.q : ℝ) ^ (-∑ i, μ i) := by positivity
  calc _ ≤ (x.q : ℝ) ^ (-∑ i, μ i) * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := mul_one _

theorem mod_one (q : ℕ) (hq : 1 ≤ q) (r' : ℕ) (μ : Fin (r' + 1) → ℤ) :
    ‖∏ i : Fin (r' + 1), ((q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ i)‖ ≤
      (q : ℝ) ^ ((r' + 1) * ∑ i, (μ i).natAbs) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [norm_prod, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_zpow, Complex.norm_natCast, ← zpow_natCast]
  refine zpow_le_zpow_right₀ hq' ?_
  have key : ∀ e m : ℤ, |e| ≤ (r' : ℤ) + 1 → e * m ≤ ((r' : ℤ) + 1) * |m| := by
    intro e m he
    calc e * m ≤ |e * m| := le_abs_self _
      _ = |e| * |m| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right he (abs_nonneg _)
  have hi := i.isLt
  have h1 : |(((r' + 1 : ℕ) : ℤ) - 1 - 2 * (i.val : ℤ))| ≤ (r' : ℤ) + 1 := by
    rw [abs_le]; constructor <;> push_cast <;> omega
  calc _ ≤ ((r' : ℤ) + 1) * |μ i| := key _ _ h1
    _ = _ := by push_cast; simp

theorem mod_le (q : ℕ) (hq : 1 ≤ q) (r' : ℕ) (μ₁ μ₂ : Fin (r' + 1) → ℤ) :
    ‖(∏ i : Fin (r' + 1), ((q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₁ i)) *
      ∏ i : Fin (r' + 1), ((q : ℂ)) ^ ((((r' + 1 : ℕ) : ℤ) - 1 - 2 * i.val) * μ₂ i)‖ ≤
      (q : ℝ) ^ ((r' + 1) * (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs)) := by
  rw [mul_add, pow_add]
  exact (norm_mul_le _ _).trans (mul_le_mul (mod_one q hq r' μ₁) (mod_one q hq r' μ₂) (norm_nonneg _) (by positivity))

theorem norm_superdiagChar {G : Glob F k} (Q : QS G) {n : ℕ} (u : Matrix (Fin n) (Fin n) Q.x.K) : ‖Q.splitOrbitalSuperdiagonalCharacter u‖ = 1 := by
  simp only [QS.splitOrbitalSuperdiagonalCharacter]
  exact Circle.norm_coe _

theorem norm_splitOrbitalIntegrand_le {G : Glob F k} (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (B : ℝ)
    (hB : ∀ s, ‖Φ s‖ ≤ B) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) p : ‖Q.SplitOrbitalIntegrand n r Φ a₁ a₂ p‖ ≤ B := by
  rw [QS.SplitOrbitalIntegrand, norm_mul, norm_mul, Complex.norm_conj, norm_superdiagChar, norm_superdiagChar, mul_one, mul_one]
  exact hB _

theorem pi_box {K : Type} [NormedField K] [MeasurableSpace K] {ι : Type} [Fintype ι] (μ : Measure K) [SigmaFinite μ]
    (R : ℝ) (b : ℝ≥0∞) (h : μ {a | ‖a‖ ≤ R} ≤ b) :
    (Measure.pi fun _ : ι => μ) {f | ∀ t, ‖f t‖ ≤ R} ≤ b ^ Fintype.card ι := by
  have : {f : ι → K | ∀ t, ‖f t‖ ≤ R} = Set.univ.pi fun _ => {a | ‖a‖ ≤ R} := by ext f; simp
  rw [this, Measure.pi_pi, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod' fun _ _ => h

theorem series_fin (r' : ℕ) (f : (Fin (r' + 1) → ℤ) → (Fin (r' + 1) → ℤ) → ℝ≥0∞) (C : ℝ)
    (h : ∀ μ₁ μ₂, f μ₁ μ₂ ≤ ENNReal.ofReal C * (2⁻¹ : ℝ≥0∞) ^ (∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs)) :
    ∑' μ₁, ∑' μ₂, f μ₁ μ₂ < ⊤ := by
  calc ∑' μ₁, ∑' μ₂, f μ₁ μ₂ ≤ ∑' μ₁ : Fin (r' + 1) → ℤ, ∑' μ₂ : Fin (r' + 1) → ℤ,
        ENNReal.ofReal C * ((2⁻¹ : ℝ≥0∞) ^ (∑ i, (μ₁ i).natAbs) * (2⁻¹ : ℝ≥0∞) ^ (∑ i, (μ₂ i).natAbs)) := by
        refine ENNReal.tsum_le_tsum fun μ₁ => ENNReal.tsum_le_tsum fun μ₂ => ?_
        rw [← pow_add]; exact h μ₁ μ₂
    _ = ENNReal.ofReal C * ((∑' μ₁ : Fin (r' + 1) → ℤ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, (μ₁ i).natAbs)) *
          ∑' μ₂ : Fin (r' + 1) → ℤ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, (μ₂ i).natAbs)) := by
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ ENNReal.ofReal C * (4 ^ (r' + 1) * 4 ^ (r' + 1)) := by
        gcongr <;> exact geo_pi _
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) (ENNReal.pow_lt_top (by norm_num))

theorem real_bound (q E K Kc σ : ℝ) (a : ℕ) (S : ℤ) (hq : 1 < q) (hE : 0 < E) (hK : 0 < K)
    (hσ : K * Real.logb q (2 * E) ≤ σ) (hσ0 : 0 ≤ σ) (hcone : (a : ℝ) ≤ K * S + Kc) :
    E ^ a * q ^ (-(S : ℝ) * σ) ≤ q ^ (Kc * σ / K) * (2⁻¹ : ℝ) ^ a := by
  have hq0 : 0 < q := by linarith
  have s1 : q ^ (-(S : ℝ) * σ) ≤ q ^ (Kc * σ / K - a * (σ / K)) := by
    refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
    have : Kc * σ / K - a * (σ / K) = (Kc - a) * σ / K := by ring
    rw [this, le_div_iff₀ hK]
    nlinarith [mul_nonneg hσ0 (sub_nonneg.2 hcone)]
  have ht : 2 * E ≤ q ^ (σ / K) := by
    calc 2 * E = q ^ Real.logb q (2 * E) := (Real.rpow_logb hq0 hq.ne' (by positivity)).symm
      _ ≤ q ^ (σ / K) := by
        refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
        rw [le_div_iff₀ hK]; linarith
  have e2 : q ^ (Kc * σ / K - a * (σ / K)) = q ^ (Kc * σ / K) / (q ^ (σ / K)) ^ a := by
    rw [Real.rpow_sub hq0, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, mul_comm (σ / K)]
  rw [e2] at s1
  have hpos : 0 < (2 * E) ^ a := by positivity
  have t2 : (2 * E) ^ a ≤ (q ^ (σ / K)) ^ a := pow_le_pow_left₀ (by positivity) ht a
  calc E ^ a * q ^ (-(S : ℝ) * σ) ≤ E ^ a * (q ^ (Kc * σ / K) / (q ^ (σ / K)) ^ a) :=
        mul_le_mul_of_nonneg_left s1 (by positivity)
    _ = q ^ (Kc * σ / K) * (E ^ a / (q ^ (σ / K)) ^ a) := by ring
    _ ≤ q ^ (Kc * σ / K) * (E ^ a / (2 * E) ^ a) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) hpos t2
    _ = q ^ (Kc * σ / K) * (2⁻¹ : ℝ) ^ a := by
        congr 1
        rw [← div_pow]; congr 1; field_simp

theorem ofReal_mul_le {x y : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hx : x ≤ ENNReal.ofReal a) (hy : y ≤ ENNReal.ofReal b) :
    x * y ≤ ENNReal.ofReal (a * b) := by
  rw [ENNReal.ofReal_mul ha]; exact mul_le_mul' hx hy

end ArtinGaloisProofs.SplitAbsoluteBound
