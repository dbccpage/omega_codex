import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitZetaContinuation.CellGeometry
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.UniformContinuation
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.EntryBoundsBallVolumes
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.GaugeRightTranslation

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
variable {n r : ℕ}

def CellIntegrand₂ (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (μ₁ μ₂ : Fin r → ℤ)
    (k₁ k₂ : RamanujanSelberg.KO Q.x.v r) (b : QL.Tri r → Q.x.K) : ℂ :=
  Q.SplitPartialOrbitalIntegral n r Φ (uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁.1)).val (DiagonalUniformiserPower Q.D μ₂ * k₂.1).val (eL Q r) *
    W₁ (uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁.1)) * W₂ (DiagonalUniformiserPower Q.D μ₂ * k₂.1)

def CellInnerIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (μ₁ μ₂ : Fin r → ℤ)
    (k₁ : RamanujanSelberg.KO Q.x.v r) : ℂ :=
  ∫ k₂, ∫ b : QL.Tri r → Q.x.K, CellIntegrand₂ Q n r Φ W₁ W₂ μ₁ μ₂ k₁ k₂ b ∂(Measure.pi fun _ => Q.splitQuotientMeasure) ∂Q.D.dk r

def CellTerm₂ (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (μ₁ μ₂ : Fin r → ℤ) : ℂ :=
  ArtinGaloisProofs.IntegralExchange.qf Q.x μ₁ * ArtinGaloisProofs.IntegralExchange.qf Q.x μ₂ * ∫ k₁, CellInnerIntegral Q n r Φ W₁ W₂ μ₁ μ₂ k₁ ∂Q.D.dk r

theorem q_haar : Q.splitQuotientMeasure.IsAddHaarMeasure := by
  have := Q.D.haar
  unfold QS.splitQuotientMeasure
  refine Measure.IsAddHaarMeasure.smul _ ?_ ENNReal.ofReal_ne_top
  exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 (two_mul_splitDelta_ne_zero Q)) _)).ne'

theorem cell_volume_le (n r : ℕ) : ∃ C B : ℝ, 0 ≤ C ∧ 1 ≤ B ∧ ∀ l : ℕ,
    (Measure.pi fun _ : QL.Tri r => Q.splitQuotientMeasure) (Metric.closedBall 0 ((Q.x.q : ℝ) ^ l)) ≠ ⊤ ∧
    (Measure.pi fun _ : QL.Tri r => Q.splitQuotientMeasure).real (Metric.closedBall 0 ((Q.x.q : ℝ) ^ l)) ≤ C * B ^ l ∧
    ((Measure.pi fun _ : Fin (n - r - 1) × Fin r => Q.Dy.dx).prod (Measure.pi fun _ : QL.Tri (n - r) => Q.splitQuotientMeasure))
      (Metric.closedBall 0 ((Q.y.q : ℝ) ^ l) ×ˢ Metric.closedBall 0 ((Q.x.q : ℝ) ^ l)) ≠ ⊤ ∧
    ((Measure.pi fun _ : Fin (n - r - 1) × Fin r => Q.Dy.dx).prod (Measure.pi fun _ : QL.Tri (n - r) => Q.splitQuotientMeasure)).real
      (Metric.closedBall 0 ((Q.y.q : ℝ) ^ l) ×ˢ Metric.closedBall 0 ((Q.x.q : ℝ) ^ l)) ≤ C * B ^ l := by
  have := Q.Dy.haar
  have := q_haar Q
  obtain ⟨C₁, B₁, a₁, b₁, h₁⟩ := box_pow (ι := QL.Tri r) Q.splitQuotientMeasure Q.D
  obtain ⟨C₂, B₂, a₂, b₂, h₂⟩ := box_pow (ι := Fin (n - r - 1) × Fin r) Q.Dy.dx Q.Dy
  obtain ⟨C₃, B₃, a₃, b₃, h₃⟩ := box_pow (ι := QL.Tri (n - r)) Q.splitQuotientMeasure Q.D
  refine ⟨max C₁ (C₂ * C₃), max B₁ (B₂ * B₃), le_max_of_le_left a₁, le_max_of_le_left b₁, fun l => ?_⟩
  refine ⟨(h₁ l).1, (h₁ l).2.trans ?_, ?_, ?_⟩
  · exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (zero_le_one.trans b₁) (le_max_left _ _) _)
      (pow_nonneg (zero_le_one.trans b₁) _) (le_max_of_le_left a₁)
  · rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (h₂ l).1 (h₃ l).1
  · rw [measureReal_prod_prod]
    refine (mul_le_mul (h₂ l).2 (h₃ l).2 measureReal_nonneg (mul_nonneg a₂ (pow_nonneg (zero_le_one.trans b₂) _))).trans ?_
    rw [mul_mul_mul_comm, ← mul_pow]
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans b₂) (zero_le_one.trans b₃)) (le_max_right _ _) _)
      (pow_nonneg (mul_nonneg (zero_le_one.trans b₂) (zero_le_one.trans b₃)) _) (le_max_of_le_left a₁)

theorem cone {r : ℕ} (μ : Fin r → ℤ) (c : ℕ) (N : ℤ) (l : Fin r) (hl : l.val + 1 = r) (h0 : -N ≤ μ l)
    (h : ∀ i j : Fin r, j.val = i.val + 1 → μ j - c ≤ μ i) : ∀ i, -(N + r * c) ≤ μ i := by
  have key : ∀ (d : ℕ) (i : Fin r), i.val + d + 1 = r → -(N + d * c) ≤ μ i := by
    intro d
    induction d with
    | zero => intro i hi; obtain rfl : i = l := Fin.ext (by omega); simpa using h0
    | succ d ih =>
      intro i hi
      have h1 := ih ⟨i.val + 1, by omega⟩ (show i.val + 1 + d + 1 = r by omega)
      have h2 := h i ⟨i.val + 1, by omega⟩ rfl
      push_cast
      linarith
  intro i
  have h1 := key (r - 1 - i.val) i (by omega)
  have h2 : ((r - 1 - i.val : ℕ) : ℤ) * c ≤ (r : ℤ) * c :=
    mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg c)
  linarith

theorem cell_bound (hrn : r < n) (l : Fin r) (hl : l.val + 1 = r) (A : ℝ) (hA : 1 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ W₁ W₂ : Q.x.G r → ℂ, GaugeA Q.D W₁ A → GaugeA Q.D W₂ A →
    (∀ u g : Q.x.G r, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ‖W₁ (u * g)‖ = ‖W₁ g‖) →
    ∃ (C : ℝ) (M N : ℕ), 0 ≤ C ∧ ∀ μ₁ μ₂ : Fin r → ℤ,
      (∀ k₁, ‖CellInnerIntegral Q n r Φ W₁ W₂ μ₁ μ₂ k₁‖ ≤ C * B ^ (S μ₁ + S μ₂)) ∧
      (((∃ i, N < (μ₂ i - μ₁ i).natAbs) ∨ ∃ i, μ₁ i < -(M : ℤ) ∨ μ₂ i < -(M : ℤ)) →
        ∀ k₁, CellInnerIntegral Q n r Φ W₁ W₂ μ₁ μ₂ k₁ = 0) := by
  obtain ⟨Cv, Bv, hCv, hBv, hvol⟩ := cell_volume_le Q n r
  have hq := one_lt_q Q.x
  refine ⟨(Q.x.q : ℝ) ^ n * (Bv ^ 4 * Bv ^ 4) * A, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq.le) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hBv) (one_le_pow₀ hBv))) hA, ?_⟩
  intro ω Φ hΦ W₁ W₂ hW₁ hW₂ hu
  obtain ⟨c₁, C₁, g₁⟩ := hW₁
  obtain ⟨c₂, C₂, g₂⟩ := hW₂
  obtain ⟨N, R, hR, hgeo⟩ := geom Q hΦ hrn l hl
  have := ArtinGaloisProofs.IntegralExchange.isFiniteMeasure_maximalCompact Q.D r
  set C₁' := max C₁ 0
  set C₂' := max C₂ 0
  refine ⟨R * Cv * Cv * C₁' * C₂' * (Bv ^ N * Bv ^ N) * (Q.D.dk r).real Set.univ,
    N + r * c₁ + N, N, by positivity, fun μ₁ μ₂ => ?_⟩
  set E := S μ₁ + S μ₂ with hE
  set q : ℝ := (Q.x.q : ℝ) with hq'
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨f1, f2, f3, f4⟩ := hvol (N + 4 * E)
  have hev : ∀ (W : Q.x.G r → ℂ) (μ : Fin r → ℤ) (g : RamanujanSelberg.KO Q.x.v r),
      LocalCorrespondence.ev W (diagonal (fun i => (Q.D.ϖ ^ μ i).val) * g.1.val) = W (DiagonalUniformiserPower Q.D μ * g.1) := fun W μ g => by
    rw [← diagonalUniformiserPower_val Q.D μ, ← Units.val_mul, ev_val]
  have hw1 : ∀ b (k₁ : RamanujanSelberg.KO Q.x.v r), ‖W₁ (uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁.1))‖ ≤ C₁' * A ^ S μ₁ := fun b k₁ => by
    rw [hu _ _ (uU_blockTriangular_and_diag_eq_one Q b).1 (uU_blockTriangular_and_diag_eq_one Q b).2, ← hev W₁]
    exact ((g₁ μ₁ k₁).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (zero_le_one.trans hA) _))
  have hw2 : ∀ (k₂ : RamanujanSelberg.KO Q.x.v r), ‖W₂ (DiagonalUniformiserPower Q.D μ₂ * k₂.1)‖ ≤ C₂' * A ^ S μ₂ := fun k₂ => by
    rw [← hev W₂]
    exact ((g₂ μ₂ k₂).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (zero_le_one.trans hA) _))
  have hFa : ∀ k₁ k₂ b, Q.SplitPartialOrbitalIntegral n r Φ (uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁)).val (DiagonalUniformiserPower Q.D μ₂ * k₂).val (eL Q r) ≠ 0 →
      ∃ p, Φ (MM Q n r (uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁)) (DiagonalUniformiserPower Q.D μ₂ * k₂) p) ≠ 0 := by
    intro k₁ k₂ b h
    by_contra hh
    push Not at hh
    refine h ?_
    rw [partialOrbital_eq_integral_prod]
    simp only [hh, zero_mul, integral_zero, mul_zero]
  have supp : ∀ k₁ k₂ b, CellIntegrand₂ Q n r Φ W₁ W₂ μ₁ μ₂ k₁ k₂ b ≠ 0 →
      ((∀ i, (μ₂ i - μ₁ i).natAbs ≤ N) ∧ ∀ i, -((N + r * c₁ + N : ℕ) : ℤ) ≤ μ₁ i ∧ -((N + r * c₁ + N : ℕ) : ℤ) ≤ μ₂ i) ∧
      b ∈ Metric.closedBall 0 (q ^ (N + 4 * E)) := by
    intro k₁ k₂ b h
    simp only [CellIntegrand₂, ne_eq, mul_eq_zero, not_or] at h
    obtain ⟨p, hp⟩ := hFa _ _ _ h.1.1
    obtain ⟨h1, h2, h3, -⟩ := hgeo μ₁ μ₂ k₁ k₂ b p hp
    have hne : LocalCorrespondence.ev W₁ (diagonal (fun i => (Q.D.ϖ ^ μ₁ i).val) * k₁.1.val) ≠ 0 := by
      rw [hev, ← norm_ne_zero_iff, ← hu _ _ (uU_blockTriangular_and_diag_eq_one Q b).1 (uU_blockTriangular_and_diag_eq_one Q b).2]
      exact norm_ne_zero_iff.2 h.1.2
    have hc := cone μ₁ c₁ (N : ℤ) l hl h2 ((g₁ μ₁ k₁).1 hne)
    refine ⟨⟨h1, fun i => ?_⟩, h3⟩
    have := hc i
    have := h1 i
    push_cast
    constructor <;> omega
  have hρ : ∀ b (k₁ k₂ : RamanujanSelberg.KO Q.x.v r), ‖((‖(uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁.1)).val.det‖ * ‖(DiagonalUniformiserPower Q.D μ₂ * k₂.1).val.det‖ : ℝ) : ℂ) ^
      (((n : ℂ) - r - 1) / 2)‖ ≤ (q ^ n) ^ E := by
    intro b k₁ k₂
    have e₂ : DiagonalUniformiserPower Q.D μ₂ = ArtinGaloisProofs.IntegralExchange.tD Q.D μ₂ := Units.ext rfl
    rw [norm_det_cell Q b μ₁ k₁.2, e₂, ArtinGaloisProofs.IntegralExchange.norm_det_torus_mul_compact Q.D μ₂ k₂.2, ← zpow_add₀ hq0.ne',
      Complex.norm_cpow_eq_rpow_re_of_pos (zpow_pos hq0 _), ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_intCast,
      ← Real.rpow_mul hq0.le]
    refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
    have hre : (((n : ℂ) - r - 1) / 2).re = ((n : ℝ) - r - 1) / 2 := by simp
    have hs : (-(∑ i, μ₁ i) + -(∑ i, μ₂ i) : ℤ) ≤ (E : ℤ) := by
      simp only [hE, S, Nat.cast_add, Nat.cast_sum, ← Finset.sum_neg_distrib]
      refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i _ => ?_) <;> omega
    have hs' : ((-(∑ i, μ₁ i) + -(∑ i, μ₂ i) : ℤ) : ℝ) ≤ (E : ℝ) := by exact_mod_cast hs
    have hrn' : (r : ℝ) + 1 ≤ n := by exact_mod_cast hrn
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [hre, Nat.cast_mul]
    have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
    nlinarith [mul_le_mul_of_nonneg_right hs' (show (0 : ℝ) ≤ ((n : ℝ) - r - 1) / 2 by linarith)]
  have bG : ∀ k₁ k₂ b, ‖CellIntegrand₂ Q n r Φ W₁ W₂ μ₁ μ₂ k₁ k₂ b‖ ≤
      (q ^ n) ^ E * (R * (Cv * Bv ^ (N + 4 * E))) * (C₁' * A ^ S μ₁) * (C₂' * A ^ S μ₂) := by
    intro k₁ k₂ b
    rw [CellIntegrand₂, norm_mul, norm_mul]
    refine mul_le_mul (mul_le_mul ?_ (hw1 b k₁) (norm_nonneg _) (by positivity)) (hw2 k₂) (norm_nonneg _) (by positivity)
    rw [partialOrbital_eq_integral_prod, norm_mul]
    refine mul_le_mul (hρ b k₁ k₂) ?_ (norm_nonneg _) (by positivity)
    refine (norm_int_le _ _ (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet) f3
      (C := R) (fun p hp => ?_) (fun p _ => ?_)).trans (mul_le_mul_of_nonneg_left f4 hR)
    · obtain ⟨-, -, -, h4, h5, -⟩ := hgeo μ₁ μ₂ k₁ k₂ b p (left_ne_zero_of_mul hp)
      exact ⟨h4, h5⟩
    · rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
      by_cases hp : Φ (MM Q n r (uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁.1)) (DiagonalUniformiserPower Q.D μ₂ * k₂.1) p) = 0
      · rw [hp, norm_zero]; exact hR
      · exact (hgeo μ₁ μ₂ k₁ k₂ b p hp).2.2.2.2.2
  refine ⟨fun k₁ => ?_, fun hbad k₁ => ?_⟩
  · refine (norm_integral_le_of_norm_le_const (C := (q ^ n) ^ E * (R * (Cv * Bv ^ (N + 4 * E))) * (C₁' * A ^ S μ₁) *
      (C₂' * A ^ S μ₂) * (Cv * Bv ^ (N + 4 * E))) (Eventually.of_forall fun k₂ => ?_)).trans (le_of_eq ?_)
    · exact (norm_int_le _ _ Metric.isClosed_closedBall.measurableSet f1 (fun b hb => (supp k₁ k₂ b hb).2)
        (fun b _ => bG k₁ k₂ b)).trans (mul_le_mul_of_nonneg_left f2 (by positivity))
    · rw [hE, pow_add Bv N, pow_mul, mul_pow, mul_pow, mul_pow, pow_add A]
      ring
  · unfold CellInnerIntegral
    have hz : ∀ k₂ b, CellIntegrand₂ Q n r Φ W₁ W₂ μ₁ μ₂ k₁ k₂ b = 0 := fun k₂ b => by
      by_contra h
      obtain ⟨⟨h1, h2⟩, -⟩ := supp k₁ k₂ b h
      rcases hbad with ⟨i, hi⟩ | ⟨i, hi⟩
      · have := h1 i; omega
      · have := h2 i; omega
    simp only [hz, integral_zero]

theorem lc_int {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (f : RamanujanSelberg.KO x.v m → ℂ) (hf : IsLocallyConstant f) :
    Integrable f (D.dk m) := by
  have : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩
  have : CompactSpace (RamanujanSelberg.KO x.v m) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ m)
  have := ArtinGaloisProofs.IntegralExchange.isFiniteMeasure_maximalCompact D m
  exact hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_Jc {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (h : r ≤ n)
    (W₁ W₂ : Q.x.G r → ℂ) (hL : LevelW (fun _ : Unit => W₁)) (μ₁ μ₂ : Fin r → ℤ) :
    Integrable (fun k₁ => CellInnerIntegral Q n r Φ W₁ W₂ μ₁ μ₂ k₁) (Q.D.dk r) := by
  obtain ⟨V, hV, hW⟩ := hL
  obtain ⟨⟨V', hV', hinv⟩, -, -⟩ := hΦ
  suffices hlc : IsLocallyConstant fun k₁ => CellInnerIntegral Q n r Φ W₁ W₂ μ₁ μ₂ k₁ by
    exact lc_int Q.D _ hlc
  rw [IsLocallyConstant.iff_eventually_eq]
  intro k₀
  have hc : Continuous fun k₁ : RamanujanSelberg.KO Q.x.v r => ((k₀⁻¹ * k₁ : RamanujanSelberg.KO Q.x.v r) : Q.x.G r).val :=
    Units.continuous_val.comp (continuous_subtype_val.comp (continuous_const.mul continuous_id))
  have hu1 : upperLeftBlockEmbed n (1 : Matrix (Fin r) (Fin r) Q.x.K) = 1 := by rw [upperLeftBlockEmbed_eq_lowerBlockMatrix h, BB_identity_blocks]
  have h1 : ∀ᶠ k₁ in 𝓝 k₀, ((k₀⁻¹ * k₁ : RamanujanSelberg.KO Q.x.v r) : Q.x.G r).val ∈ V :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hV)
  have hcu : Continuous fun k₁ : RamanujanSelberg.KO Q.x.v r => upperLeftBlockEmbed n ((k₀⁻¹ * k₁ : RamanujanSelberg.KO Q.x.v r) : Q.x.G r).val := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [upperLeftBlockEmbed, Matrix.of_apply]
    split_ifs
    · exact hc.matrix_elem _ _
    all_goals exact continuous_const
  have h2 : ∀ᶠ k₁ in 𝓝 k₀, upperLeftBlockEmbed n ((k₀⁻¹ * k₁ : RamanujanSelberg.KO Q.x.v r) : Q.x.G r).val ∈ V' :=
    hcu.continuousAt.preimage_mem_nhds (by simpa [hu1] using hV')
  filter_upwards [h1, h2] with k₁ e1 e2
  set p := ((k₀⁻¹ * k₁ : RamanujanSelberg.KO Q.x.v r) : Q.x.G r)
  refine integral_congr_ae (Eventually.of_forall fun k₂ => integral_congr_ae (Eventually.of_forall fun b => ?_))
  have ec : uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁.1) = uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₀.1) * p := by simp [p, mul_assoc]
  have hd : ‖(uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁.1)).val.det‖ = ‖(uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₀.1)).val.det‖ := by
    rw [norm_det_cell Q b μ₁ k₁.2, norm_det_cell Q b μ₁ k₀.2]
  have hp : IsUnit (upperLeftBlockEmbed n p.val).det := Matrix.isUnit_det_of_right_inverse (B := upperLeftBlockEmbed n (p⁻¹).val)
    (by rw [upperLeftBlockEmbed_mul_eq_of_le h, Units.mul_inv, hu1])
  simp only [CellIntegrand₂]
  rw [partialOrbital_eq_integral_prod, partialOrbital_eq_integral_prod, hd]
  have hW1 : W₁ (uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁.1)) = W₁ (uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₀.1)) := by rw [ec]; exact hW () _ _ e1
  rw [hW1]
  congr 4
  funext t
  congr 1
  rw [MM, MM, ec, Units.val_mul _ p, ← upperLeftBlockEmbed_mul_eq_of_le h, ← Matrix.mul_assoc, Matrix.mul_inv_rev, Matrix.mul_assoc (upperLeftBlockEmbed n p.val)⁻¹,
    Matrix.mul_assoc (upperLeftBlockEmbed n p.val)⁻¹]
  have := hinv ((Q.lrU n r t.2 * upperLeftBlockEmbed n (uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₀.1)).val)⁻¹ * Q.sX n r (XX Q n r t.1) *
    upperLeftBlockEmbed n (DiagonalUniformiserPower Q.D μ₂ * k₂.1).val) (upperLeftBlockEmbed n p.val) 1 e2 (mem_of_mem_nhds hV') hp (by simp)
  simpa using this

end ArtinGaloisProofs.EntryBoundsBallVolumes
