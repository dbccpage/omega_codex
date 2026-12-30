import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MirabolicUnfolding
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MinimalVectorTransference
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.Convergence
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.MaximalCompactSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ConjugateDualRepresentation
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.SiegelSetsEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ConditionalContinuation
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.LeviData
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ArchimedeanNonvanishing
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SiegelParabolicDatum
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.FourierExpansionStatement
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.RootElements
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.IntegrationFormulas
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.SmoothVectors
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.ReductionToPureSections
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open RankinSelbergTheory RankinSelbergTheory.C2 SymplecticTransfer WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open AutomorphicRepresentationsGL (Γ1 rationalToAdelicGL₄)
variable {n : ℕ} {F : Type} [Field F] [NumberField F]
theorem sup_fin {X : Type} [MeasurableSpace X] {μ : Measure X} (P : (X → ℝ≥0∞) → Prop)
    (hP : ∀ f : ℕ → X → ℝ≥0∞, (∀ i, P (f i)) → P fun x => ∑' i, (2⁻¹ : ℝ≥0∞) ^ (i + 1) * f i x)
    (hf : ∀ f, P f → ∫⁻ x, f x ∂μ ≠ ∞) (hm : ∀ f, P f → Measurable f) : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ f, P f → ∫⁻ x, f x ∂μ ≤ M := by
  by_contra c
  push Not at c
  have c' : ∀ i : ℕ, ∃ f, P f ∧ (4 : ℝ≥0∞) ^ i < ∫⁻ x, f x ∂μ := fun i => c _ (ENNReal.pow_ne_top (by simp))
  choose f f1 f2 using c'
  refine hf _ (hP f f1) (eq_top_iff.2 ?_)
  rw [lintegral_tsum fun i => ((hm _ (f1 i)).const_mul _).aemeasurable]
  refine ENNReal.le_of_forall_nnreal_lt fun r _ => ?_
  obtain ⟨i, hi⟩ := exists_nat_gt (r : ℝ)
  have : (r : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ i := by
    have h1 : (r : ℝ) ≤ (2 : ℝ) ^ i := hi.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le)
    have : r ≤ (2 : NNReal) ^ i := by exact_mod_cast h1
    exact_mod_cast this
  refine this.trans ?_
  refine le_trans ?_ (ENNReal.le_tsum (i + 1))
  rw [lintegral_const_mul _ (hm _ (f1 _))]
  calc (2 : ℝ≥0∞) ^ i = (2⁻¹ : ℝ≥0∞) ^ (i + 1 + 1) * 4 ^ (i + 1) := by
        have e : (4 : ℝ≥0∞) ^ (i + 1) = 2 ^ i * 2 ^ (i + 1 + 1) := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_pow, ← pow_add]; congr 1; ring
        rw [e, mul_left_comm, ← mul_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, mul_one]
    _ ≤ _ := by gcongr; exact (f2 _).le
theorem half_sum : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1 := by
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel (by simp) (by simp)]
theorem half_le {X : Type} {f : ℕ → X → ℝ≥0∞} {E : X → ℝ≥0∞} (h : ∀ i x, f i x ≤ E x) (x : X) :
    ∑' i, (2⁻¹ : ℝ≥0∞) ^ (i + 1) * f i x ≤ E x := by
  calc _ ≤ ∑' i, (2⁻¹ : ℝ≥0∞) ^ (i + 1) * E x := ENNReal.tsum_le_tsum fun i => by gcongr; exact h i x
    _ = E x := by rw [ENNReal.tsum_mul_right, half_sum, one_mul]
def Cl (E : G F n → ℝ≥0∞) (X : G F n → ℝ≥0∞) : Prop := Measurable X ∧ IsMirabolicRationalInvariant X ∧ ∀ g, X g ≤ E g
theorem Cl_sum (E : G F n → ℝ≥0∞) (f : ℕ → G F n → ℝ≥0∞) (h : ∀ i, Cl E (f i)) :
    Cl E fun x => ∑' i, (2⁻¹ : ℝ≥0∞) ^ (i + 1) * f i x :=
  ⟨Measurable.ennreal_tsum fun i => (h i).1.const_mul _, fun γ a g => tsum_congr fun i => by rw [(h i).2.1 γ a g],
    half_le fun i x => (h i).2.2 x⟩
theorem lintegral_mirabolicQuotient_ne_top (hn : 0 < n) : ∃ S R P : ℕ, ∀ {μ : Measure (G F n)} [μ.IsHaarMeasure] {D DP},
    IsRationalFundamentalDomain n μ D → IsRationalFundamentalDomain (n - 1) μ DP → ∀ {X : G F n → ℝ≥0∞} {L : ℕ} {C : ℝ}, Measurable X → IsMirabolicRationalInvariant X → 0 < L → 0 ≤ C →
    (∀ g, X g ≤ ENNReal.ofReal (C * (min 1 (dd g)) ^ P * (wt L R (lr g) * ad g ^ S))) → ∫⁻ g in DP, X g ∂μ ≠ ∞ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨R, hR⟩ := exists_nat_gt (nd F (Fin n))
  have e1 : 1 ≤ n * AutomorphicRepresentationsGL.dK F := Nat.mul_pos hn AutomorphicRepresentationsGL.dK_pos
  have le : R ≤ n * AutomorphicRepresentationsGL.dK F * (R + 2) := by nlinarith
  refine ⟨R + 1, n * AutomorphicRepresentationsGL.dK F * (R + 2), n * AutomorphicRepresentationsGL.dK F * (R + 2), fun {μ _ D DP} h1 h2 X L C hm hX L0 C0 hb => ?_⟩
  set P := n * AutomorphicRepresentationsGL.dK F * (R + 2) with hP
  have d1 : ∀ g : G F n, 0 < min 1 (dd g) := fun g => lt_min one_pos (normalizedMinimalVector_pos g)
  refine lintegral_mirabolic_domain_ne_top hn h1 h2 hm hX (f := fun g => C * (min 1 (dd g)) ^ P * ad g ^ (R + 1)) (C := C) L0 hR le (fun g => ?_)
    (fun γ g => ?_) (fun g => ?_) (fun g l => ?_) fun g l => ?_
  · have := ad_pos g; have := d1 g; positivity
  · rw [dd_ratG_mul, ad_G]
  · refine (hb g).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)); ring
  · have := ad_pos g; have := normalizedMinimalVector_pos g; have := mv_pos g; have p := d1 g
    have k : (min 1 (dd g)) ^ P ≤ dd g ^ R :=
      (pow_le_pow_of_le_one p.le (min_le_left _ _) le).trans (pow_le_pow_left₀ p.le (min_le_right _ _) R)
    calc _ ≤ C * dd g ^ R * ad g ^ (R + 1) * (dd g * ad g)⁻¹ ^ R := by
          gcongr
          exact normalizedMinimalVector_mul_absDet_le hn l
      _ = _ := by rw [inv_pow, mul_pow]; field_simp; ring
  · have := ad_pos g; have := normalizedMinimalVector_pos g; have p := d1 g
    rw [inv_pow, hP, pow_mul (mv g), mv_pow, mul_pow, ← pow_mul, ← hP]
    have k : (min 1 (dd g)) ^ P ≤ dd g ^ P := pow_le_pow_left₀ p.le (min_le_right _ _) P
    calc _ ≤ C * dd g ^ P * ad g ^ (R + 1) * (dd g ^ P * ad g ^ (R + 2))⁻¹ := by gcongr
      _ = _ := by field_simp; ring
structure Dat (χ : AddChar (AdeleRingProduct F) ℂ) (L : ℕ) (CA CB : ℕ → ℝ) (A₀ A B : G F n → ℂ) : Prop where
  cA : Continuous A
  cB : Continuous B
  pA : IsMirabolicRationalInvariant A
  iB : ∀ γ g, B (rationalToAdelicGL₄ F _ γ * g) = B g
  mirabolicCuspidal : IsMirabolicCuspidal χ⁻¹ B
  lev : ∀ g, A g ≠ 0 → Lev L (lr g)
  bA : ∀ (N : ℕ) g, ‖A g‖ ≤ CA N * small2 g ^ N * wt L N (lr g)
  bB : ∀ (N : ℕ) g, ‖B g‖ ≤ CB N * (min 1 (dd g)) ^ N
  ex : ∀ γ : {ξ : Fin n → F // ξ ≠ 0} → GL (Fin n) F, (∀ ξ, eA n F ᵥ* (γ ξ).val = ξ.1) → ∀ g,
    HasSum (fun ξ => A (rationalToAdelicGL₄ F _ (γ ξ) * g)) (A₀ g)
theorem mul_mul_le_sq_mul_add_sq_mul {a b r x y : ℝ≥0∞} (h : r ^ 2 ≤ x * y) : a * b * r ≤ a ^ 2 * x + b ^ 2 * y := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  calc (a * b * r) ^ 2 = a ^ 2 * b ^ 2 * r ^ 2 := by ring
    _ ≤ a ^ 2 * b ^ 2 * (x * y) := mul_le_mul_right h _
    _ = (a ^ 2 * x) * (b ^ 2 * y) := by ring
    _ ≤ _ := by rw [sq (_ + _)]; exact mul_le_mul' le_self_add le_add_self
theorem core {χ : AddChar (AdeleRingProduct F) ℂ} (h : IsNondegenerateAdeleCharacter χ) (hn : 0 < n) {μ : Measure (G F n)} [hμ : μ.IsHaarMeasure] {D DP DN}
    (hD : IsRationalFundamentalDomain n μ D) (hP : IsRationalFundamentalDomain (n - 1) μ DP) (hN : IsRationalFundamentalDomain 0 μ DN) : ∃ x₀ : ℝ, ∀ (L : ℕ) (CA CB : ℕ → ℝ), 0 < L →
    (∀ N, 0 ≤ CA N) → (∀ N, 0 ≤ CB N) → ∀ s : ℂ, x₀ < s.re → ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ A₀ A B, Dat χ L CA CB A₀ A B →
      ∫⁻ g in DN, ‖PartialWhittakerCoefficient χ 1 A g * PartialWhittakerCoefficient χ⁻¹ 1 B g * (ad g : ℂ) ^ s‖ₑ ∂μ ≤ M ∧
      ∫ g in D, A₀ g * B g * (ad g : ℂ) ^ s ∂μ = ∫ g in DN, PartialWhittakerCoefficient χ 1 A g * PartialWhittakerCoefficient χ⁻¹ 1 B g * (ad g : ℂ) ^ s ∂μ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨y₀, hy⟩ := fin2 (F := F) hn 0
  obtain ⟨S, R', P, h3⟩ := lintegral_mirabolicQuotient_ne_top (F := F) hn
  refine ⟨max y₀ ((y₀ + S) / 2), fun L CA CB L0 CA0 CB0 s hs => ?_⟩
  have zr1 : y₀ ≤ s.re := ((le_max_left _ _).trans_lt hs).le
  have zr : y₀ ≤ 2 * s.re - S := by have := (le_max_right _ _).trans_lt hs; linarith
  obtain ⟨N₁, R₁, hR₁, H₁⟩ := hy _ zr1
  obtain ⟨N, R, hR, H⟩ := hy _ zr
  set w₁ : G F n → ℝ≥0∞ := fun g => ENNReal.ofReal (wt L (-R') (lr g) * ad g ^ (2 * s.re - S)) with hw₁
  set w₂ : G F n → ℝ≥0∞ := fun g => ENNReal.ofReal (wt L R' (lr g) * ad g ^ S) with hw₂
  have m1 : Measurable w₁ := ((wt_meas _ _).mul (ad_cont.measurable.pow_const _)).ennreal_ofReal
  have m2 : Measurable w₂ := ((wt_meas _ _).mul (ad_cont.measurable.pow_const _)).ennreal_ofReal
  set E₁ : G F n → ℝ≥0∞ := fun g => ENNReal.ofReal (CA (N + R') ^ 2 * (small2 g ^ N * MM g ^ 0 * ad g ^ (2 * s.re - S)) *
    wt L R (lr g)) with hE₁
  set E₂ : G F n → ℝ≥0∞ := fun g => ENNReal.ofReal (CB P ^ 2 * (min 1 (dd g)) ^ P * (wt L R' (lr g) * ad g ^ S)) with hE₂
  obtain ⟨M₁, M₁t, hM₁⟩ := sup_fin (μ := μ.restrict DP) (Cl E₁) (Cl_sum E₁) (fun X hX =>
    H hD hP hX.1 hX.2.1 L0 (sq_nonneg _) hX.2.2) fun X hX => hX.1
  obtain ⟨M₂, M₂t, hM₂⟩ := sup_fin (μ := μ.restrict DP) (Cl E₂) (Cl_sum E₂) (fun X hX =>
    h3 hD hP hX.1 hX.2.1 L0 (sq_nonneg _) hX.2.2) fun X hX => hX.1
  refine ⟨M₁ + M₂, ENNReal.add_ne_top.2 ⟨M₁t, M₂t⟩, fun A₀ A B d => ?_⟩
  have pB : IsMirabolicRationalInvariant B := by rintro _ ⟨γ, -, rfl⟩ g; exact d.iB γ g
  have p1 : IsMirabolicRationalInvariant w₁ := fun δ a g => by simp only [hw₁, lr_P hn δ a, ad_P δ a]
  have p2 : IsMirabolicRationalInvariant w₂ := fun δ a g => by simp only [hw₂, lr_P hn δ a, ad_P δ a]
  have n1 : IsAdelicUnipotentInvariant w₁ := fun δ a g => by simp only [hw₁, lr_N hn δ a, ad_N δ a]
  have n2 : IsAdelicUnipotentInvariant w₂ := fun δ a g => by simp only [hw₂, lr_N hn δ a, ad_N δ a]
  have X1 : Cl E₁ fun g => ‖A g‖ₑ ^ 2 * w₁ g := ⟨(d.cA.measurable.enorm.pow_const 2).mul m1, fun δ a g => by
    simp only [d.pA δ a, p1 δ a], fun g => by
    have a0 := ad_pos g
    have s0 := small2_nonneg hn g
    have s1 : small2 g ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have w := fun k => wt_nonneg L k (lr g)
    show ‖A g‖ₑ ^ 2 * ENNReal.ofReal (wt L (-R') (lr g) * ad g ^ (2 * s.re - S)) ≤ E₁ g
    rw [hE₁, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ (CA (N + R') * small2 g ^ (N + R') * wt L (N + R' : ℕ) (lr g)) ^ 2 * (wt L (-R') (lr g) * ad g ^ (2 * s.re - S)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (d.bA _ g) 2) (mul_nonneg (w _) (by positivity))
      _ = CA (N + R') ^ 2 * (small2 g ^ ((N + R') * 2) * ad g ^ (2 * s.re - S)) *
          (wt L (N + R' : ℕ) (lr g) * wt L (N + R' : ℕ) (lr g) * wt L (-R') (lr g)) := by ring
      _ ≤ CA (N + R') ^ 2 * (small2 g ^ N * ad g ^ (2 * s.re - S)) * wt L R (lr g) := by
          rw [wt_mul, wt_mul]
          have : (R : ℝ) ≤ N := by exact_mod_cast hR
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one s0 s1 (by omega)) (by positivity)) (sq_nonneg _)) (wt_mono ?_ _) (w _) (by positivity)
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) R']
      _ = _ := by rw [pow_zero, mul_one]⟩
  have X2 : Cl E₂ fun g => ‖B g‖ₑ ^ 2 * w₂ g := ⟨(d.cB.measurable.enorm.pow_const 2).mul m2, fun δ a g => by
    simp only [pB δ a, p2 δ a], fun g => by
    have a0 := ad_pos g
    have d0 : 0 < min 1 (dd g) := lt_min one_pos (normalizedMinimalVector_pos g)
    have d1 : min 1 (dd g) ≤ 1 := min_le_left _ _
    have w := wt_nonneg L R' (lr g)
    show ‖B g‖ₑ ^ 2 * ENNReal.ofReal (wt L R' (lr g) * ad g ^ S) ≤ E₂ g
    rw [hE₂, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc _ ≤ (CB P * (min 1 (dd g)) ^ P) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (d.bB P g) 2
      _ = CB P ^ 2 * ((min 1 (dd g)) ^ P * (min 1 (dd g)) ^ P) := by ring
      _ ≤ CB P ^ 2 * ((min 1 (dd g)) ^ P * 1) := by gcongr; exact pow_le_one₀ d0.le d1
      _ = _ := by rw [mul_one]⟩
  have i1 : ∫⁻ g in DP, ‖A g‖ₑ ^ 2 * w₁ g ∂μ ≠ ∞ := ne_top_of_le_ne_top M₁t (hM₁ _ X1)
  have i2 : ∫⁻ g in DP, ‖B g‖ₑ ^ 2 * w₂ g ∂μ ≠ ∞ := ne_top_of_le_ne_top M₂t (hM₂ _ X2)
  set ρ : G F n → ℂ := fun g => (wt L 0 (lr g) : ℂ) * (ad g : ℂ) ^ s with hρ
  have hρ2 : ∀ g, ‖ρ g‖ₑ ^ 2 ≤ w₁ g * w₂ g := fun g => by
    have a0 := ad_pos g
    have := wt_nonneg L (-R') (lr g)
    rw [hρ, hw₁, hw₂]
    simp only
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos a0, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _),
      mul_mul_mul_comm, wt_mul, mul_pow, sq, sq, wt_mul, ← Real.rpow_natCast, ← Real.rpow_add a0, ← Real.rpow_add a0]
    exact le_of_eq (by congr 3 <;> ring)
  obtain ⟨c1, c2, c3⟩ := chain F n χ μ DP DN A B w₁ w₂ ρ hn h hμ hP hN d.cA d.cB d.pA pB (.inr d.mirabolicCuspidal) m1 m2
    ((Complex.measurable_ofReal.comp (wt_meas _ _)).mul (cpow_meas s)) p1 p2
    (fun δ a g => by simp only [hρ, lr_P hn δ a, ad_P δ a]) n1 n2 (fun δ a g => by simp only [hρ, lr_N hn δ a, ad_N δ a])
    hρ2 i1 i2
  have c1' : ∫⁻ g in DN, ‖PartialWhittakerCoefficient χ⁻¹ 1 B g‖ₑ ^ 2 * w₂ g ∂μ ≤ ∫⁻ g in DP, ‖B g‖ₑ ^ 2 * w₂ g ∂μ :=
    chainL (ps_inv h) (mirabolicAutomorphic_of_continuous_of_invariant d.cB pB) hP m2 p2 n2 (n - 1) 0 (by omega) DN hN
  have w1 : ∀ g : G F n, Lev L (lr g) → (wt L 0 (lr g) : ℂ) = 1 := fun g e => by simp [wt, e]
  have e1 : ∀ g, A g * B g * ρ g = A g * B g * (ad g : ℂ) ^ s := fun g => by
    by_cases e : A g = 0
    · simp [e]
    · rw [hρ]; simp only; rw [w1 g (d.lev g e), one_mul]
  have e2 : ∀ g, PartialWhittakerCoefficient χ 1 A g * PartialWhittakerCoefficient χ⁻¹ 1 B g * ρ g = PartialWhittakerCoefficient χ 1 A g * PartialWhittakerCoefficient χ⁻¹ 1 B g * (ad g : ℂ) ^ s := fun g => by
    by_cases e : Lev L (lr g)
    · rw [hρ]; simp only; rw [w1 g e, one_mul]
    · have : PartialWhittakerCoefficient χ 1 A g = 0 := by
        rw [RankinSelbergTheory.PartialWhittakerCoefficient]
        refine setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
        have : A (u.1.1 * g) = 0 := by
          by_contra c
          have := d.lev _ c
          rw [apply_VV_mul_of_nInv (lr_N hn) u g] at this
          exact e this
        simp [this]
      simp [this]
  refine ⟨?_, ?_⟩
  · simp_rw [← e2]
    have k : ∀ g, ‖PartialWhittakerCoefficient χ 1 A g * PartialWhittakerCoefficient χ⁻¹ 1 B g * ρ g‖ₑ ≤ ‖PartialWhittakerCoefficient χ 1 A g‖ₑ ^ 2 * w₁ g + ‖PartialWhittakerCoefficient χ⁻¹ 1 B g‖ₑ ^ 2 * w₂ g := fun g => by
      rw [enorm_mul, enorm_mul]; exact mul_mul_le_sq_mul_add_sq_mul (hρ2 g)
    calc _ ≤ ∫⁻ g in DN, (‖PartialWhittakerCoefficient χ 1 A g‖ₑ ^ 2 * w₁ g + ‖PartialWhittakerCoefficient χ⁻¹ 1 B g‖ₑ ^ 2 * w₂ g) ∂μ := lintegral_mono k
      _ = _ := lintegral_add_left (((W_cont h d.cA 1).measurable.enorm.pow_const 2).mul m1) _
      _ ≤ _ := add_le_add (c1.trans (hM₁ _ X1)) (c1'.trans (hM₂ _ X2))
  · obtain ⟨γ, h1, hr⟩ := exists_mirabolic_coset_representatives (F := F) hn
    set f : G F n → ℂ := fun g => A g * B g * (ad g : ℂ) ^ s with hf
    have mf : Measurable f := (d.cA.mul d.cB).measurable.mul (cpow_meas s)
    have pf : ∀ δ ∈ ΓR F n (n - 1), ∀ z, f (δ * z) = f z := fun δ a z => by simp only [hf, d.pA δ a, pB δ a, ad_P δ a]
    have I : IntegrableOn f DP μ := by
      refine ⟨mf.aestronglyMeasurable, (H₁ hD hP (C := CA N₁ * CB 0) mf.enorm (fun δ a x => congrArg enorm (pf δ a x)) L0
        (mul_nonneg (CA0 _) (CB0 _)) fun g => ?_).lt_top⟩
      rw [← ofReal_norm, hf]
      simp only
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ad_pos g)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := small2_nonneg hn g; have := ad_pos g; have := wt_nonneg L R₁ (lr g); have := CA0 N₁
      have b := d.bB 0 g
      rw [pow_zero, mul_one] at b
      calc _ ≤ CA N₁ * small2 g ^ N₁ * wt L R₁ (lr g) * CB 0 * ad g ^ s.re := by
            gcongr
            exact (d.bA N₁ g).trans (mul_le_mul_of_nonneg_left (wt_mono (show (R₁ : ℝ) ≤ N₁ by exact_mod_cast hR₁) _)
              (mul_nonneg (CA0 _) (by positivity)))
        _ = _ := by rw [pow_zero, mul_one]; ring
    have f1 := setIntegral_eq_setIntegral_tsum hD hP (ΓR_le (Nat.sub_le _ _)) hr mf pf I
    rw [← integral_congr_ae (.of_forall e2), ← c3, integral_congr_ae (.of_forall e1), f1]
    refine integral_congr_ae (.of_forall fun g => ?_)
    have := (d.ex γ h1 g).tsum_eq
    simp only [hf, ad_G, d.iB, tsum_mul_right, this]
end UnitaryWhittaker.UnfoldingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG ideleToAdele eV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem real_dec {v T C1 L X Cφ B : ℝ} {d N : ℕ} (hv : 0 ≤ v) (hd : 1 ≤ d) (h1 : 1 ≤ (v * T) ^ d * T) (T1 : 1 ≤ T)
    (hT : T ≤ C1 * L) (L1 : 1 ≤ L) (C0 : 0 ≤ Cφ) (B0 : 0 ≤ B) (hX : X ≤ Cφ * L⁻¹ ^ ((d + 1) * N)) (hB : X ≤ B) :
    (C1 ≤ C1) → 1 ≤ C1 → X ≤ (Cφ * C1 ^ ((d + 1) * N) + B) * v ^ N := by
  intro _ c1
  have p0 : 0 ≤ Cφ * C1 ^ ((d + 1) * N) := by positivity
  by_cases hv1 : 1 ≤ v
  · calc X ≤ B * 1 := by simpa using hB
      _ ≤ (Cφ * C1 ^ ((d + 1) * N) + B) * v ^ N :=
        mul_le_mul (by linarith) (one_le_pow₀ hv1) zero_le_one (by linarith)
  · have hv1' : v ≤ 1 := (not_le.1 hv1).le
    have a1 : 1 ≤ v * T ^ (d + 1) := by
      calc (1 : ℝ) ≤ (v * T) ^ d * T := h1
        _ = v ^ d * T ^ (d + 1) := by rw [mul_pow, pow_succ]; ring
        _ ≤ v * T ^ (d + 1) := by
          gcongr
          exact pow_le_of_le_one hv hv1' (by omega)
    have a2 : 1 ≤ v * (C1 * L) ^ (d + 1) :=
      a1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hT _) hv)
    have a3 : 1 ≤ v ^ N * (C1 * L) ^ ((d + 1) * N) := by
      calc (1 : ℝ) ≤ (v * (C1 * L) ^ (d + 1)) ^ N := one_le_pow₀ a2
        _ = _ := by rw [mul_pow, ← pow_mul]
    have L0 : 0 < L := by linarith
    calc X ≤ Cφ * L⁻¹ ^ ((d + 1) * N) * 1 := by simpa using hX
      _ ≤ Cφ * L⁻¹ ^ ((d + 1) * N) * (v ^ N * (C1 * L) ^ ((d + 1) * N)) := by gcongr
      _ = Cφ * C1 ^ ((d + 1) * N) * v ^ N * (L⁻¹ * L) ^ ((d + 1) * N) := by rw [mul_pow C1, mul_pow L⁻¹]; ring
      _ = Cφ * C1 ^ ((d + 1) * N) * v ^ N := by rw [inv_mul_cancel₀ L0.ne', one_pow, mul_one]
      _ ≤ _ := by
        have : 0 ≤ v ^ N := by positivity
        nlinarith
theorem ht_inv_sieg (u : UnitaryBorelDatum S) (hI : HasIwasawaDecomposition₂ u) (hH : StHt E ι) {Ω : Set (UnitaryLift.UG S)} (hΩ : u.IsΩ Ω) (c : ℝ) :
    ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ g t, u.Sieg Ω c g t → ht (g.1⁻¹) ≤ C1 * Real.exp ‖t‖ := by
  obtain ⟨h1, hm, hc, -⟩ := hH
  have ci : Continuous fun g : UnitaryLift.UG S => ht (g⁻¹).1 := hc.comp (continuous_subtype_val.comp continuous_inv)
  obtain ⟨R1, hR1⟩ := hΩ.1.exists_bound_of_continuousOn (f := fun g : UnitaryLift.UG S => ht (g⁻¹).1) ci.continuousOn
  obtain ⟨R2, hR2⟩ := hI.1.exists_bound_of_continuousOn (f := fun g : UnitaryLift.UG S => ht (g⁻¹).1) ci.continuousOn
  refine ⟨1 + |R1| * |R2| * (1 + Fintype.card ι ^ 2), le_add_of_nonneg_right (by positivity), fun g t hs => ?_⟩
  obtain ⟨ω, hω, a, k, hk, rfl, ha, -⟩ := hs
  have b1 : ht (ω⁻¹).1 ≤ |R1| := (Real.le_norm_self _).trans ((hR1 ω hω).trans (le_abs_self _))
  have b2 : ht (k⁻¹).1 ≤ |R2| := (Real.le_norm_self _).trans ((hR2 k hk).trans (le_abs_self _))
  have hmul : a.1.val * (diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA ((-t) i)) = 1 := by
    rw [ha, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    rw [← LocalHarmonicAnalysis.FlathNumberField.e_add]; simp [LocalHarmonicAnalysis.FlathNumberField.e_zero]
  have ha' : (a⁻¹).1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA ((-t) i) := by
    show (a.1⁻¹).val = _
    calc (a.1⁻¹).val = (a.1⁻¹).val * (a.1.val * (diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA ((-t) i))) := by rw [hmul, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have b3 := height_diagonal_le_exp_norm (E := E) (a := (a⁻¹).1) ha'
  rw [norm_neg] at b3
  have p1 := h1 (ω⁻¹).1; have p2 := h1 (a⁻¹).1; have p3 := h1 (k⁻¹).1
  have := (hm ((k⁻¹).1 * (a⁻¹).1) (ω⁻¹).1).trans (mul_le_mul_of_nonneg_right (hm (k⁻¹).1 (a⁻¹).1) (by linarith))
  have e1 : 1 ≤ Real.exp ‖t‖ := Real.one_le_exp (norm_nonneg _)
  calc ht (ω * a * k).1⁻¹ = ht ((k⁻¹).1 * (a⁻¹).1 * (ω⁻¹).1) := by
        congr 1
        rw [← Subgroup.coe_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc]; rfl
    _ ≤ ht (k⁻¹).1 * ht (a⁻¹).1 * ht (ω⁻¹).1 := this
    _ ≤ |R2| * ((1 + Fintype.card ι ^ 2) * Real.exp ‖t‖) * |R1| := by gcongr <;> linarith
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (abs_nonneg R1) (abs_nonneg R2)) (by positivity : (0:ℝ) ≤ 1 + Fintype.card ι ^ 2)]
end UnitaryWhittaker.UnfoldingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG ideleToAdele eV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem abI_eq_Nm (u : AutomorphicRepresentationsGL.IdeleGroup₃ E) : AutomorphicRepresentationsGL.abI u = ConjugateDualRepresentation.AdelicRingNorm (ideleToAdele u) := rfl
theorem star_idele (t : AutomorphicRepresentationsGL.IdeleGroup₃ E) : ∃ u : AutomorphicRepresentationsGL.IdeleGroup₃ E, ideleToAdele u = star (ideleToAdele t) ∧ AutomorphicRepresentationsGL.abI u = AutomorphicRepresentationsGL.abI t := by
  have h : IsUnit (ideleToAdele t) := IsUnit.of_mul_eq_one (ideleToAdele t⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
  obtain ⟨u, hu⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_vI_eq_of_isUnit (K := E) (IsUnit.star h)
  exact ⟨u, hu, by rw [abI_eq_Nm, hu, ConjugateDualRepresentation.Nm_star_eq, ← abI_eq_Nm]⟩
theorem star_mem_Ohat {x : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (h : x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) : star x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := fun v => by
  have := CuspidalAdmissibility.norm_eV_star v ((0, x) : AdeleRingProduct E)
  exact this.trans_le (h _)
theorem rv_vecMul_map {ι : Type} [Fintype ι] [DecidableEq ι] (ξ : ι → E) (M : Matrix ι ι E) :
    RankinSelbergTheory.rv ξ ᵥ* M.map (φK E) = RankinSelbergTheory.rv (ξ ᵥ* M) := funext fun j => by
  simp [RankinSelbergTheory.rv, vecMul, dotProduct, map_sum]
theorem one_le_card : 1 ≤ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  have : Nonempty (AutomorphicRepresentationsGL.CP E) := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
    exact ⟨⟨w, NumberField.IsTotallyComplex.isComplex w⟩⟩
  have := Fintype.card_pos (α := AutomorphicRepresentationsGL.CP E)
  omega
variable {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
theorem dec_v (base : Base) (hU : Unr E) (hpl : PlaceDecomposition ψ n) (hsm : SmoothedVectorProperties ψ m) {σ : Rep E n} {φ : AdelicOddUnitary E n → ℂ}
    (hσ : IsCusp m σ) (hφ : SmV m σ φ) (N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (g : AdelicOddUnitary E n) (ξ : OddUnitaryIndex n → E) (u : AutomorphicRepresentationsGL.IdeleGroup₃ E)
      (Y : OddUnitaryIndex n → AdeleRingProduct E), ξ ≠ 0 → AutomorphicRepresentationsGL.abI u = 1 → Y = ideleToAdele u • (RankinSelbergTheory.rv ξ ᵥ* UnitaryLift.mat g) → (∀ j v, ‖AutomorphicRepresentationsGL.ev v (Y j).2‖ ≤ 1) →
      ‖φ g‖ ≤ C * (∑ j, ‖(Y j).1‖) ^ N := by
  obtain ⟨hI, hS, hHt, -, -, -⟩ := base
  have hIwa := hI E (OddUnitaryIndex n) _ (unitaryDatumG E n) hU
  obtain ⟨Ω, c, hΩ, hcov⟩ := hS E (OddUnitaryIndex n) _ (unitaryDatumG E n) hU
  obtain ⟨C1, hC1, hht⟩ := ht_inv_sieg (unitaryDatumG E n) hIwa (hHt E (OddUnitaryIndex n)) hΩ c
  set d := 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) with hd
  obtain ⟨Cφ, hCφ⟩ := ((hsm σ hσ).1 φ φ 0 1 hφ hφ).2.2.2.2.2 Ω c (((d + 1) * N : ℕ) : ℝ) hΩ
  obtain ⟨B, hB⟩ := ((hsm σ hσ).1 φ φ 0 1 hφ hφ).2.2.2.2.1
  refine ⟨|Cφ| * C1 ^ ((d + 1) * N) + |B|, by positivity, fun g ξ u Y hξ hu hY hl => ?_⟩
  obtain ⟨γ, hγ, t, hs⟩ := hcov g
  obtain ⟨γ0, e0⟩ := mem_ΓU.1 hγ
  have hΓ : γ ∈ ΓG E n := by rw [hpl.2.2.2.2.2.2.2.2.2.2.1]; exact hγ
  set ξ' := ξ ᵥ* (γ0⁻¹).val with hξ'
  have ne : ξ' ≠ 0 := fun e => hξ (by
    have : ξ' ᵥ* γ0.val = ξ := by rw [hξ', vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]
    rw [← this, e, zero_vecMul])
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 ne
  set q : Eˣ := Units.mk0 (ξ' i0) hi0 with hq
  have e1 : Y ᵥ* (((γ * g).1)⁻¹).val = ideleToAdele u • RankinSelbergTheory.rv ξ' := by
    have e2 : (γ.1⁻¹).val = ((γ0⁻¹).val).map (φK E) := by rw [← e0, ← map_inv]; rfl
    rw [hY, smul_vecMul, Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul, ← vecMul_vecMul, vecMul_vecMul (RankinSelbergTheory.rv ξ),
      UnitaryLift.mat, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one, e2, rv_vecMul_map]
  have he : (Y ᵥ* (((γ * g).1)⁻¹).val) i0 = ideleToAdele (u * AutomorphicRepresentationsGL.principalIdele₂ E q) := by
    rw [e1, map_mul, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; rfl
  have hu' : 1 ≤ AutomorphicRepresentationsGL.abI (u * AutomorphicRepresentationsGL.principalIdele₂ E q) := by rw [AutomorphicRepresentationsGL.ideleNorm_mul₃, hu, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one, one_mul]
  have key := vec_bd (h := (γ * g).1) hu' he hl
  have hb := hCφ _ _ hs
  have eq : φ g = φ (γ * g) := (cusp_inv hσ hφ.1 hΓ g).symm
  have L1 : 1 ≤ Real.exp ‖t‖ := Real.one_le_exp (norm_nonneg _)
  have eL : Real.exp (-(((d + 1) * N : ℕ) : ℝ) * ‖t‖) = (Real.exp ‖t‖)⁻¹ ^ ((d + 1) * N) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  rw [eL] at hb
  rw [eq]
  exact real_dec (Finset.sum_nonneg fun _ _ => norm_nonneg _) one_le_card key ((hHt E (OddUnitaryIndex n)).1 _) (hht _ _ hs) L1
    (abs_nonneg _) (abs_nonneg _) (hb.trans (by gcongr; exact le_abs_self _)) ((hB _).trans (le_abs_self _)) le_rfl hC1
end UnitaryWhittaker.UnfoldingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG ideleToAdele eV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section
variable {A : Type} [CommRing A] [StarRing A]
def r0 (w : Fin n → A) : OddUnitaryIndex n → A := Sum.elim (Sum.elim 0 w) 0
theorem r0_vec (w : Fin n → A) (M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) (j) : (r0 w ᵥ* M) j = ∑ i, w i * M (.inl (.inr i)) j := by
  simp [vecMul, dotProduct, Fintype.sum_sum_type, r0]
theorem r0_smul (c : A) (w : Fin n → A) : r0 (c • w) = c • r0 w := by
  funext j; rcases j with (j | j) | j <;> simp [r0]
theorem mat_emb' (h : EvenUnitaryGroup n A) : UnitaryLift.mat (emb h) = fromBlocks (UnitaryLift.mat h) 0 0 1 := rfl
theorem r0_vecMul_emb_nH (w : Fin n → A) (b : Skew n A) : r0 w ᵥ* UnitaryLift.mat (emb (UnitaryLift.nH b)) = r0 w := by
  funext j
  have e : (UnitaryLift.mat (emb (UnitaryLift.nH b)) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) = fromBlocks (fromBlocks 1 b.1 0 1) 0 0 1 := rfl
  rw [r0_vec, e]
  rcases j with (j | j) | j <;> simp [r0, one_apply]
theorem r0_vecMul_uX [Invertible (2 : A)] (w : Fin n → A) (t : Fin n → A) : r0 w ᵥ* UnitaryLift.mat (uX t) = r0 w := by
  funext j
  rw [r0_vec, UnitaryWhittaker.Four.uX_eq_uG, UnitaryWhittaker.Four.mat_heisenbergElement]
  rcases j with (j | j) | j <;> simp [r0, one_apply]
theorem r0_m (w : Fin n → A) (a : GL (Fin n) A) : r0 w ᵥ* UnitaryLift.mat (emb (mH a)) = r0 (w ᵥ* (a⁻¹).valᴴ) := by
  funext j
  have e : (UnitaryLift.mat (emb (UnitaryLift.mH a)) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) = fromBlocks (fromBlocks a.val 0 0 (a⁻¹).valᴴ) 0 0 1 := rfl
  rw [r0_vec, e]
  rcases j with (j | j) | j <;> simp [r0, vecMul, dotProduct]
end
theorem K_ent (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) : ∃ (B : ℝ) (M : ℕ), 0 ≤ B ∧ 0 < M ∧ ∀ k ∈ AdelicMaximalCompactH E n, ∀ i j,
    ‖(UnitaryLift.mat (emb k) i j).1‖ ≤ B ∧ (M : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (UnitaryLift.mat (emb k) i j).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  classical
  have ce : ∀ p : OddUnitaryIndex n × OddUnitaryIndex n, Continuous fun k : AdelicUnitaryNN E n => UnitaryLift.mat (emb k) p.1 p.2 := fun p =>
    (Units.continuous_val.comp (continuous_subtype_val.comp emb_cont) :
      Continuous fun k : AdelicUnitaryNN E n => (emb k).1.val).matrix_elem p.1 p.2
  choose B hB using fun p : OddUnitaryIndex n × OddUnitaryIndex n => hK.exists_bound_of_continuousOn (f := fun k => (UnitaryLift.mat (emb k) p.1 p.2).1)
    (ce p).fst.continuousOn
  obtain ⟨M, M0, hM⟩ := RankinSelbergTheory.den_cpt (K := E) (isCompact_iUnion fun p : OddUnitaryIndex n × OddUnitaryIndex n => hK.image (ce p).snd)
  refine ⟨∑ p, |B p|, M, Finset.sum_nonneg fun _ _ => abs_nonneg _, M0, fun k hk i j => ⟨?_, hM _ (Set.mem_iUnion.2 ⟨(i, j), k, hk, rfl⟩)⟩⟩
  exact ((hB (i, j) k hk).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun p => |B p|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j)))
variable {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
set_option maxHeartbeats 1000000 in
theorem dec_U (base : Base) (hU : Unr E) (hpl : PlaceDecomposition ψ n) (hsm : SmoothedVectorProperties ψ m) (hn : 0 < n) {σ : Rep E n} {φ : AdelicOddUnitary E n → ℂ}
    (hσ : IsCusp m σ) (hφ : SmV m σ φ) {N : ℕ} (hN : N ≠ 0) : ∃ K, 0 < K ∧ ∀ (a : LA E n), ∀ k ∈ AdelicMaximalCompactH E n, ∀ b : Skew n (AdeleRingProduct E),
      ∀ t : Fin n → AdeleRingProduct E, ‖φ (emb (UnitaryLift.nH b) * uX t * emb (mA a * k))‖ ≤ K * RankinSelbergTheory.mv (RankinSelbergTheory.iT a) ^ N := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C, C0, hC⟩ := dec_v base hU hpl hsm hσ hφ N
  obtain ⟨B, M, B0, M0, hBM⟩ := K_ent (E := E) (n := n) (base.1 E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU).1
  set cM := ‖(φK E (M : E)).1‖ with hcM
  set c₀ : ℝ := Fintype.card (OddUnitaryIndex n) * (cM * (n * B)) with hc₀
  have c0 : 0 ≤ c₀ := by positivity
  set K := C * c₀ ^ N + 1 with hK
  have K0 : 0 < K := by positivity
  refine ⟨K, K0, fun a k hk b t => ?_⟩
  set g := emb (UnitaryLift.nH b) * uX t * emb (mA a * k) with hg
  have main : ∀ x₀ : Fin n → E, x₀ ≠ 0 → ∀ t₀ ∈ AutomorphicRepresentationsGL.I1 E, RankinSelbergTheory.Lev 1 (RankinSelbergTheory.act (RankinSelbergTheory.rv x₀) (AutomorphicRepresentationsGL.scA t₀ * RankinSelbergTheory.iT a)) →
      ‖φ g‖ ≤ K * ‖RankinSelbergTheory.inf (RankinSelbergTheory.act (RankinSelbergTheory.rv x₀) (AutomorphicRepresentationsGL.scA t₀ * RankinSelbergTheory.iT a))‖ ^ N := fun x₀ hx t₀ ht₀ hl => by
    set z := RankinSelbergTheory.act (RankinSelbergTheory.rv x₀) (AutomorphicRepresentationsGL.scA t₀ * RankinSelbergTheory.iT a) with hz
    obtain ⟨u, hu, hu1⟩ := star_idele t₀
    have hu2 : AutomorphicRepresentationsGL.abI u = 1 := hu1.trans ht₀
    set x₁ : Fin n → E := fun i => star (x₀ i) with hx₁
    set ξ : OddUnitaryIndex n → E := (M : E) • r0 x₁ with hξ
    have ξ0 : ξ ≠ 0 := fun e => hx (by
      funext i
      have := congrFun e (.inl (.inr i))
      have m0 : (M : E) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
      simpa [hξ, r0, hx₁, m0] using this)
    have ez : star z = ideleToAdele u • (RankinSelbergTheory.rv x₁ ᵥ* ((jG a)⁻¹).valᴴ) := by
      have e1 : LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ a⁻¹ = ((jG a)⁻¹).val := by rw [← map_inv]; rfl
      have h0 : z = ideleToAdele t₀ • (RankinSelbergTheory.rv x₀ ᵥ* ((jG a)⁻¹).valᵀ) := by rw [hz, RankinSelbergTheory.act_sc_mul, RankinSelbergTheory.act, RankinSelbergTheory.vG_iT_eq_transpose, e1]
      funext j
      rw [h0, hu]
      show star (ideleToAdele t₀ * ∑ i, φK E (x₀ i) * ((jG a)⁻¹).val j i) = star (ideleToAdele t₀) * ∑ i, φK E (star (x₀ i)) * star (((jG a)⁻¹).val j i)
      rw [star_mul', star_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul', φK_star]
    have eg : RankinSelbergTheory.rv ξ ᵥ* UnitaryLift.mat g = φK E (M : E) • (r0 (RankinSelbergTheory.rv x₁ ᵥ* ((jG a)⁻¹).valᴴ) ᵥ* UnitaryLift.mat (emb k)) := by
      have hr : RankinSelbergTheory.rv ξ = φK E (M : E) • r0 (RankinSelbergTheory.rv x₁) := by
        funext j
        rcases j with (j | j) | j <;> simp [RankinSelbergTheory.rv, hξ, r0]
      have em : UnitaryLift.mat g = UnitaryLift.mat (emb (UnitaryLift.nH b)) * UnitaryLift.mat (uX t) * UnitaryLift.mat (emb (mH (jG a))) * UnitaryLift.mat (emb k) := by
        rw [hg, map_mul]
        show (_ * _ * (_ * _) : GL _ _).val = _
        simp only [Units.val_mul, Matrix.mul_assoc]
        rfl
      rw [em, hr, smul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, r0_vecMul_emb_nH, r0_vecMul_uX, r0_m]
    set Y : OddUnitaryIndex n → AdeleRingProduct E := ideleToAdele u • (RankinSelbergTheory.rv ξ ᵥ* UnitaryLift.mat g) with hY
    have eY : ∀ j, Y j = φK E (M : E) * ∑ i, star (z i) * UnitaryLift.mat (emb k) (.inl (.inr i)) j := fun j => by
      have : Y = φK E (M : E) • (r0 (star z) ᵥ* UnitaryLift.mat (emb k)) := by
        rw [hY, eg, ez, r0_smul, smul_vecMul, smul_comm]
      rw [this]
      show φK E (M : E) * (r0 (star z) ᵥ* UnitaryLift.mat (emb k)) j = _
      rw [r0_vec]; rfl
    have hl' : ∀ j (v : AdelicSymplecticBasics.Pl E), ‖AutomorphicRepresentationsGL.ev v (Y j).2‖ ≤ 1 := fun j v => by
      have : (Y j).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
        have e : (Y j).2 = ∑ i, (star (z i)).2 * ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (UnitaryLift.mat (emb k) (.inl (.inr i)) j).2) := by
          rw [eY j, Prod.snd_mul, Prod.snd_sum, map_natCast, Prod.snd_natCast, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Prod.snd_mul]; ring
        rw [e]
        refine sum_mem fun i _ => mul_mem (star_mem_Ohat ?_) (hBM k hk _ _).2
        simpa using hl i
      exact this v
    have hv : ∑ j, ‖(Y j).1‖ ≤ c₀ * ‖RankinSelbergTheory.inf z‖ := by
      have each : ∀ j, ‖(Y j).1‖ ≤ cM * (n * (‖RankinSelbergTheory.inf z‖ * B)) := fun j => by
        rw [eY j, Prod.fst_mul, Prod.fst_sum]
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _))
        calc _ ≤ ∑ i : Fin n, ‖RankinSelbergTheory.inf z‖ * B := Finset.sum_le_sum fun i _ => by
              rw [Prod.fst_mul]
              refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hBM k hk _ _).1 (norm_nonneg _) (norm_nonneg _))
              show ‖star (z i).1‖ ≤ _
              rw [norm_star]
              exact norm_le_pi_norm (RankinSelbergTheory.inf z) i
          _ = _ := by simp
      calc _ ≤ ∑ j : OddUnitaryIndex n, cM * (n * (‖RankinSelbergTheory.inf z‖ * B)) := Finset.sum_le_sum fun j _ => each j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc₀]; ring
    calc ‖φ g‖ ≤ C * (∑ j, ‖(Y j).1‖) ^ N := hC g ξ u Y ξ0 hu2 rfl hl'
      _ ≤ C * (c₀ * ‖RankinSelbergTheory.inf z‖) ^ N := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hv N) C0
      _ = C * c₀ ^ N * ‖RankinSelbergTheory.inf z‖ ^ N := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (pow_nonneg (norm_nonneg _) _)
  set b := (‖φ g‖ / K) ^ ((N : ℝ)⁻¹) with hb
  have b0 : 0 ≤ b := by positivity
  have bN : b ^ N = ‖φ g‖ / K := Real.rpow_inv_natCast_pow (by positivity) hN
  have hle : b ≤ RankinSelbergTheory.mv (RankinSelbergTheory.iT a) := RankinSelbergTheory.le_mv fun x hx t₀ ht₀ hl =>
    (pow_le_pow_iff_left₀ b0 (norm_nonneg _) hN).1 (by rw [bN, div_le_iff₀' K0]; exact main x hx t₀ ht₀ hl)
  calc ‖φ g‖ = K * b ^ N := by rw [bN]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 hle N) K0.le
end UnitaryWhittaker.UnfoldingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG ideleToAdele eV)
section gl
open RankinSelbergTheory RankinSelbergTheory.C2 AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (e_norm e_snd)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
abbrev G' (F : Type) [Field F] [NumberField F] (n : ℕ) := GA F (Fin n)
theorem dd'_le (hn : 0 < n) : ∃ A : ℝ, 1 ≤ A ∧ ∀ h : GA F (Fin n), dd' h ≤ A := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := F) (ι := Fin n)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin n) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  obtain ⟨ω, E, c, r, h1, h2, h3, h4⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel1 P
  have hS : IsCompact (LocalHarmonicAnalysis.Red.dU '' E * (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F (Fin n) : Set _)) := (h2.image LocalHarmonicAnalysis.Red.continuous_dU).mul (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ)
  obtain ⟨A, A0, hA⟩ := up_dd' h1 h3 hS c
  refine ⟨max 1 (A * Real.exp |r|), le_max_left _ _, fun h => ?_⟩
  set g := (pj h).1
  have g1 : ad g = 1 := absDet_normOneProjection h
  have ld : (LocalHarmonicAnalysis.FlathNumberField.adK χ).LogDet₂ (jG g) = 0 := by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]
    show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, show abI (adelicDet g) = 1 from g1, Real.log_one]
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ho, hr, e⟩ := h4 _ ld
  have e' : jG (rationalToAdelicGL₄ F _ γ * g) = u * aT t * (LocalHarmonicAnalysis.Red.dU d * k) := by
    rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, ← e]; rfl
  have y1 : LocalHarmonicAnalysis.Red.dU d * k ∈ LocalHarmonicAnalysis.Red.dU '' E * (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F (Fin n) : Set _) := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  have up : ∀ i, mv (iT g) ≤ A * Real.exp (-t i) := fun i => by
    have := hA _ u hu t _ y1 ho e' i
    rwa [adelicInvTranspose_mul, iT_ratG, mv_rat] at this
  have dd2 : dd' h = mv (iT g) := by rw [dd', dd, pj_iT_fst]
  rw [dd2]
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ t ⟨0, Finset.mem_univ _⟩
  have s : -|r| ≤ t j0 := by
    have l1 : ∑ i, t i ≤ ∑ _i : Fin n, t j0 := Finset.sum_le_sum fun i _ => hj0 i (Finset.mem_univ _)
    have l2 := (abs_le.1 hr).1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at l1
    by_contra c
    push Not at c
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have r0 : 0 ≤ |r| := abs_nonneg r
    have : (n : ℝ) * t j0 ≤ t j0 := by nlinarith
    linarith [le_abs_self r]
  exact le_max_of_le_right ((up j0).trans (by gcongr; linarith))
theorem mv_iT_eq_mul_exp_neg (h : G' F n) : mv (iT h) = dd' h * Real.exp (-tG h) := by
  rw [mv_eq, dd', tG_iT_eq_neg]
theorem min_small2 (hn : 0 < n) : ∃ (P : ℕ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧ ∀ h : G' F n, (min 1 (mv (iT h))) ^ P ≤ C * small2 h := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨A, A1, hA⟩ := dd'_le (F := F) hn
  obtain ⟨c, c0, hc⟩ := exists_mul_sumSquaresSize_pow_le_small (F := F) hn
  set Q := n * dK F with hQ
  have Q0 : Q ≠ 0 := (Nat.mul_pos hn dK_pos).ne'
  have hQ' : nd F (Fin n) = Q := by rw [nd, Fintype.card_fin, hQ]; push_cast; rfl
  have Q1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 Q0
  have A0 : 0 < A := by linarith
  refine ⟨Q * n, A ^ (Q * n) / c, by positivity, by positivity, fun h => ?_⟩
  have a0 := ad_pos h
  have D0 := dd'_pos h
  have m0 := mv_pos (iT h)
  set X := min 1 (mv (iT h)) / A with hX
  have X0 : 0 < X := by positivity
  have hm : mv (iT h) = (ad h) ^ (-((Q : ℝ)⁻¹)) * dd' h := by
    rw [mv_iT_eq_mul_exp_neg, ad_eq, hQ', ← Real.exp_mul, mul_comm]
    congr 2
    field_simp
  have k1 : X ≤ 1 := (div_le_one A0).2 ((min_le_left _ _).trans A1)
  have k2 : X ≤ mv (iT h) / A := by rw [hX]; exact div_le_div_of_nonneg_right (min_le_right _ _) A0.le
  have e0 : 0 < (Q : ℝ)⁻¹ := by positivity
  have e1 : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ Q1
  have k3 : X ≤ (ad h) ^ (-((Q : ℝ)⁻¹)) := k2.trans (by
    rw [hm, mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one A0).2 (hA h)))
  have k4 : X ≤ (ad h) ^ (-((Q : ℝ)⁻¹)) * dd' h := hm ▸ k2.trans (div_le_self m0.le A1)
  have k5 := realS2 a0 D0 e0 e1 e0.le e1 _ le_rfl k1 k3 k4
  have S0 := sumSquaresSize_pos (F := F) hn h
  have k6 : X ^ Q ≤ SumSquaresSize h := by
    have : X ^ Q ≤ (SumSquaresSize h ^ ((Q : ℝ)⁻¹)) ^ Q := pow_le_pow_left₀ X0.le k5 Q
    rwa [Real.rpow_inv_natCast_pow S0.le Q0] at this
  have k7 : X ^ (Q * n) ≤ small2 h / c := by
    rw [pow_mul, le_div_iff₀ c0, mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) k6 n) c0.le).trans (hc h)
  calc min 1 (mv (iT h)) ^ (Q * n) = A ^ (Q * n) * X ^ (Q * n) := by
        rw [hX, div_pow]; field_simp
    _ ≤ A ^ (Q * n) * (small2 h / c) := by gcongr
    _ = _ := by ring
end gl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {FU : Set (SiegelUnipotentRadical n (AdeleRingProduct E))} {FX : Set (Fin n → AdeleRingProduct E)} {χ : AddChar (AdeleRingProduct E) ℂ}
theorem norm_unipotentAverage_le_of_forall_emb (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU) {φ : AdelicOddUnitary E n → ℂ} {g : AdelicOddUnitary E n} {C : ℝ}
    (hC : ∀ e : SiegelUnipotentRadical n (AdeleRingProduct E), ‖φ (emb e.1 * g)‖ ≤ C) : ‖unipotentAverage νU FU φ g‖ ≤ C := by
  have := norm_setIntegral_le_of_norm_le_const (μ := νU) (s := FU) (by simp [q.2.2.1]) (fun e _ => hC e)
  unfold unipotentAverage
  simpa [Measure.real, q.2.2.1] using this
theorem norm_cfX_le_of_forall_uX (hps : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1) {Φ : AdelicOddUnitary E n → ℂ} {g : AdelicOddUnitary E n} {C : ℝ}
    (hC : ∀ t, ‖Φ (uX t * g)‖ ≤ C) (y : Fin n → E) : ‖cfX χ FX Φ y g‖ ≤ C := by
  have := norm_setIntegral_le_of_norm_le_const (μ := RankinSelbergTheory.μV E (Fin n)) (s := FX) (C := C)
    (f := fun t => Φ (uX t * g) * conj (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ch χ y t)) (by simp [h1]) (fun t _ => by
      rw [norm_mul, Complex.norm_conj, hps.norm_dualCharacter, mul_one]; exact hC _)
  unfold cfX
  simpa [Measure.real, h1] using this
variable {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
theorem norm_cfX_unipotentAverage_le_small2_pow (base : Base) (hU : Unr E) (hpl : PlaceDecomposition ψ n) (hsm : SmoothedVectorProperties ψ m) (hn : 0 < n) {σ : Rep E n} {φ : AdelicOddUnitary E n → ℂ}
    (hσ : IsCusp m σ) (hφ : SmV m σ φ) (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU) (hps : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ)
    (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1) (N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (y : Fin n → E) (a : LA E n), ∀ k ∈ AdelicMaximalCompactH E n,
      ‖cfX χ FX (unipotentAverage νU FU φ) y (emb (mA a * k))‖ ≤ C * RankinSelbergTheory.small2 a ^ N := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨P, C2, P0, C20, hP⟩ := min_small2 (F := E) hn
  have hN : P * (N + 1) ≠ 0 := by positivity
  obtain ⟨K, K0, hK⟩ := dec_U base hU hpl hsm hn hσ hφ hN
  obtain ⟨B, hB⟩ := ((hsm σ hσ).1 φ φ 0 1 hφ hφ).2.2.2.2.1
  refine ⟨(K + |B|) * C2 ^ N, by positivity, fun y a k hk => ?_⟩
  set s := min 1 (RankinSelbergTheory.mv (RankinSelbergTheory.iT a)) with hs
  have s0 : 0 < s := lt_min one_pos (RankinSelbergTheory.mv_pos _)
  have s1 : s ≤ 1 := min_le_left _ _
  have sm := RankinSelbergTheory.C2.small2_nonneg hn a
  have key : s ^ (P * (N + 1)) ≤ C2 ^ N * RankinSelbergTheory.small2 a ^ N := by
    calc _ ≤ s ^ (P * N) := pow_le_pow_of_le_one s0.le s1 (Nat.mul_le_mul_left _ (Nat.le_succ _))
      _ = (s ^ P) ^ N := by rw [pow_mul]
      _ ≤ (C2 * RankinSelbergTheory.small2 a) ^ N := pow_le_pow_left₀ (by positivity) (hP a) N
      _ = _ := by rw [mul_pow]
  have b0 : ∀ g, ‖φ g‖ ≤ |B| := fun g => (hB g).trans (le_abs_self _)
  have main : ∀ (b : Skew n (AdeleRingProduct E)) (t : Fin n → AdeleRingProduct E), ‖φ (emb (UnitaryLift.nH b) * uX t * emb (mA a * k))‖ ≤ (K + |B|) * s ^ (P * (N + 1)) := fun b t => by
    have c1 := hK a k hk b t
    have c2 := b0 (emb (UnitaryLift.nH b) * uX t * emb (mA a * k))
    rcases min_choice 1 (RankinSelbergTheory.mv (RankinSelbergTheory.iT a)) with e | e
    · rw [hs, e, one_pow, mul_one]; linarith [abs_nonneg B]
    · rw [hs, e]
      have : 0 ≤ RankinSelbergTheory.mv (RankinSelbergTheory.iT a) ^ (P * (N + 1)) := pow_nonneg (RankinSelbergTheory.mv_nonneg _) _
      nlinarith [abs_nonneg B]
  rw [show (K + |B|) * C2 ^ N * RankinSelbergTheory.small2 a ^ N = (K + |B|) * (C2 ^ N * RankinSelbergTheory.small2 a ^ N) by ring]
  refine norm_cfX_le_of_forall_uX hps h1 (fun t => norm_unipotentAverage_le_of_forall_emb q fun e => ?_) y |>.trans (mul_le_mul_of_nonneg_left key (by positivity))
  obtain ⟨b, hb⟩ := mem_siegelRadical_iff₂.1 e.2
  rw [← hb, ← mul_assoc]
  exact main b t
end UnitaryWhittaker.UnfoldingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG ideleToAdele eV)
open UnitaryWhittaker.AdelicUnitaryHeight (PP lw fM one_le_archimedeanEntrySize one_le_finiteHeight norm_entry_le_localHeight one_le_localHeight exists_Off finiteHeight_eq_prod_localHeight lw_eq_one_of_not_mem localHeight_le)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem height_iT_inv_le_height_mA (b : LA E n) : ht (jG (RankinSelbergTheory.iT b))⁻¹ ≤ ht (mA b).1 := by
  classical
  set M := (jG b).val with hM
  have e : ((jG (RankinSelbergTheory.iT b))⁻¹).val = Mᵀ := by
    have : ((jG (RankinSelbergTheory.iT b))⁻¹).val = LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ (RankinSelbergTheory.iT b)⁻¹ := by rw [← map_inv]; rfl
    rw [this, ← RankinSelbergTheory.adelicInvTranspose_inv, RankinSelbergTheory.vG_iT_eq_transpose, inv_inv]; rfl
  set Bg := (mA b).1.val with hB
  have eB : ∀ i j, Bg (.inl i) (.inl j) = M i j := fun i j => rfl
  rw [UnitaryWhittaker.AdelicUnitaryHeight.ht_eq, UnitaryWhittaker.AdelicUnitaryHeight.ht_eq, e, ← hB]
  have r1 : UnitaryWhittaker.AdelicUnitaryHeight.RR Mᵀ ≤ UnitaryWhittaker.AdelicUnitaryHeight.RR Bg := by
    unfold UnitaryWhittaker.AdelicUnitaryHeight.RR
    simp only [Fintype.sum_sum_type, transpose_apply, eB]
    rw [Finset.sum_comm]
    have a1 : 0 ≤ ∑ x, ∑ y, ‖(Bg (.inl x) (.inr y)).1‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have a2 : 0 ≤ ∑ x, (∑ y, ‖(Bg (.inr x) (.inl y)).1‖ + ∑ y, ‖(Bg (.inr x) (.inr y)).1‖) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    simp only [Finset.sum_add_distrib] at a2 ⊢
    linarith
  have r2 : PP (fM Mᵀ) ≤ PP (fM Bg) := by
    obtain ⟨T, hT⟩ := exists_Off (fM Bg)
    have hT' : UnitaryWhittaker.AdelicUnitaryHeight.Off T (fM Mᵀ) := fun i j => hT (.inl j) (.inl i)
    rw [finiteHeight_eq_prod_localHeight hT, finiteHeight_eq_prod_localHeight hT']
    refine Finset.prod_le_prod₀ (fun w _ => by linarith [one_le_localHeight w (fM Mᵀ)]) fun w _ => localHeight_le (one_le_localHeight _ _) fun i j => ?_
    exact norm_entry_le_localHeight w (fM Bg) (.inl j) (.inl i)
  exact mul_le_mul r1 r2 (by linarith [one_le_finiteHeight (fM Mᵀ)]) (by linarith [one_le_archimedeanEntrySize Bg])
theorem nrm_low {a : LA E n} {γ₀ : GL (Fin n) E} {x : Fin n → E} (hx : x ≠ 0) {t : AutomorphicRepresentationsGL.IdeleGroup₃ E} (ht₀ : t ∈ AutomorphicRepresentationsGL.I1 E)
    (hl : RankinSelbergTheory.Lev 1 (RankinSelbergTheory.act (RankinSelbergTheory.rv x) (AutomorphicRepresentationsGL.scA t * RankinSelbergTheory.iT a))) :
    1 ≤ n * ‖RankinSelbergTheory.inf (RankinSelbergTheory.act (RankinSelbergTheory.rv x) (AutomorphicRepresentationsGL.scA t * RankinSelbergTheory.iT a))‖ *
      ht (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ₀ * a)).1 ^ (2 * Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) := by
  set z := RankinSelbergTheory.act (RankinSelbergTheory.rv x) (AutomorphicRepresentationsGL.scA t * RankinSelbergTheory.iT a) with hz
  set b := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ₀ * a with hb
  set δ := (RankinSelbergTheory.rationalInverseTranspose γ₀)⁻¹ with hδ
  set x' := x ᵥ* δ.val with hx'
  have ne : x' ≠ 0 := fun e => hx (by
    have : x' ᵥ* (δ⁻¹).val = x := by rw [hx', vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
    rw [← this, e, zero_vecMul])
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 ne
  set q : Eˣ := Units.mk0 (x' i0) hi0 with hq
  have e1 : z ᵥ* ((jG (RankinSelbergTheory.iT b))⁻¹).val = ideleToAdele t • RankinSelbergTheory.rv x' := by
    have a1 : ((jG (RankinSelbergTheory.iT b))⁻¹).val = LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ (RankinSelbergTheory.iT b)⁻¹ := by rw [← map_inv]; rfl
    have a2 : RankinSelbergTheory.iT a * (RankinSelbergTheory.iT b)⁻¹ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ := by
      rw [hb, RankinSelbergTheory.adelicInvTranspose_mul, RankinSelbergTheory.iT_ratG, hδ, map_inv]; group
    have a3 : z ᵥ* LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ (RankinSelbergTheory.iT b)⁻¹ = RankinSelbergTheory.act z (RankinSelbergTheory.iT b)⁻¹ := rfl
    rw [a1, a3, hz, ← RankinSelbergTheory.act_mul, mul_assoc, a2, RankinSelbergTheory.act_sc_mul, RankinSelbergTheory.act_rat]
  have he : (z ᵥ* ((jG (RankinSelbergTheory.iT b))⁻¹).val) i0 = ideleToAdele (t * AutomorphicRepresentationsGL.principalIdele₂ E q) := by
    rw [e1, map_mul, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; rfl
  have hu : 1 ≤ AutomorphicRepresentationsGL.abI (t * AutomorphicRepresentationsGL.principalIdele₂ E q) := by
    rw [AutomorphicRepresentationsGL.ideleNorm_mul₃, show AutomorphicRepresentationsGL.abI t = 1 from ht₀, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one, one_mul]
  have hl' : ∀ j (v : AdelicSymplecticBasics.Pl E), ‖AutomorphicRepresentationsGL.ev v (z j).2‖ ≤ 1 := fun j v => by
    have := hl j
    rw [Nat.cast_one, one_mul] at this
    exact this v
  have key := vec_bd (h := jG (RankinSelbergTheory.iT b)) hu he hl'
  set v := ∑ j, ‖(z j).1‖ with hv
  have v0 : 0 ≤ v := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have vn : v ≤ n * ‖RankinSelbergTheory.inf z‖ := by
    calc v ≤ ∑ j : Fin n, ‖RankinSelbergTheory.inf z‖ := Finset.sum_le_sum fun j _ => norm_le_pi_norm (RankinSelbergTheory.inf z) j
      _ = _ := by simp
  set T' := ht (jG (RankinSelbergTheory.iT b))⁻¹ with hT'
  set T := ht (mA b).1 with hT
  have T1 : 1 ≤ T' := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht _
  have TT : T' ≤ T := height_iT_inv_le_height_mA b
  have T2 : 1 ≤ T := T1.trans TT
  set d := 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) with hd
  have d1 : 1 ≤ d := one_le_card
  have Tp : 1 ≤ T ^ (d + 1) := one_le_pow₀ T2
  by_cases hv1 : 1 ≤ v
  · calc (1 : ℝ) ≤ v * 1 := by linarith
      _ ≤ _ := mul_le_mul vn Tp zero_le_one (by positivity)
  · have hv1' : v ≤ 1 := (not_le.1 hv1).le
    calc (1 : ℝ) ≤ (v * T') ^ d * T' := key
      _ = v ^ d * T' ^ (d + 1) := by rw [mul_pow, pow_succ]; ring
      _ ≤ v * T ^ (d + 1) := mul_le_mul (pow_le_of_le_one v0 hv1' (by omega)) (pow_le_pow_left₀ (by linarith) TT _)
          (by positivity) v0
      _ ≤ _ := mul_le_mul_of_nonneg_right vn (by positivity)
end UnitaryWhittaker.UnfoldingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG ideleToAdele eV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} {f : AdelicUnitaryNN E n → ℂ}
theorem sec_D (hA : SiegelSectionAdmissibility) (hB : TBasic) (hL : SiegelLeviProperty) (base : Base) (hU : Unr E) (hn : 1 ≤ n) (hst : SiegelHeightProperties E n)
    (cen : AutomorphicRepresentationsGL.Cen π.1 0) (hf : Sec π du f) : ∃ (μL : Measure (L1 E n)) (DL : Set (L1 E n)),
      ∀ x, restrictToSiegelLevi f x ∈ C2 (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) μL DL ∧ Rapid (restrictToSiegelLevi f x) := by
  obtain ⟨S⟩ := SiegelEisensteinContinuation.exists_setup base hU hn π cen
  have a := hA base E n hU hn hst π S du f hf
  obtain ⟨b, s, -⟩ := hB base E n hU hn hst π S du f hf a
  have l := hL base E n hU hn hst π S du f hf a s.bd
  have hW : f ∈ (S.data f).𝒲 := by
    cases du
    · exact Submodule.mem_sup_left (SiegelEisensteinContinuation.self_W hf)
    · exact Submodule.mem_sup_right (SiegelEisensteinContinuation.self_W hf)
  exact ⟨S.μL, S.DL, (SiegelLeviData.D_props (l.W_le hW)).2.2⟩
def NormalisedLeviRestriction (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) (a : LA E n) : ℂ := ((adL a ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * f (mA a * x)
theorem Bt_eq_apply_ite_stA {x : AdelicUnitaryNN E n} {φ : LA E n → ℂ} (e : ∀ a, f (mA a * x) = (adL a ^ ((n : ℝ) / 2) : ℝ) * φ (if du then stA a else a))
    (a : LA E n) : NormalisedLeviRestriction f x a = φ (if du then stA a else a) := by
  have p := Hh.leviAbsDet_pos a
  rw [NormalisedLeviRestriction, e, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add p]
  simp
theorem Bt_central_mul (hf : Sec π du f) (cen : AutomorphicRepresentationsGL.Cen π.1 0) (x : AdelicUnitaryNN E n) (τ : ℝ) (a : LA E n) :
    NormalisedLeviRestriction f x (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI τ) * a) = NormalisedLeviRestriction f x a := by
  obtain ⟨φ, hφ, e⟩ := hf.2.2.2 x
  rw [Bt_eq_apply_ite_stA e, Bt_eq_apply_ite_stA e]
  cases du
  · simp only [Bool.false_eq_true, if_false]
    simpa using cen φ hφ τ a
  · simp only [if_true]
    rw [CuspidalAdmissibility.leviInvolution_mul, show stA (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI τ) : LA E n) = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (-τ)) from CuspidalAdmissibility.leviInvolution_leviCentral τ]
    simpa using cen φ hφ (-τ) (stA a)
theorem Bt_eq_apply_mA_pj_mul (hf : Sec π du f) (cen : AutomorphicRepresentationsGL.Cen π.1 0) (x : AdelicUnitaryNN E n) (g : LA E n) : NormalisedLeviRestriction f x g = f (mA (AutomorphicRepresentationsGL.pj g).1 * x) := by
  conv_lhs => rw [← AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj g]
  rw [Bt_central_mul hf cen, NormalisedLeviRestriction, show adL (AutomorphicRepresentationsGL.pj g).1 = 1 from AutomorphicRepresentationsGL.mem_normOneSubgroup.1 (AutomorphicRepresentationsGL.pj g).2]
  simp
theorem rapid_decay_uniform_on_maximalCompact (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) (hf : Sec π du f) (hR : ∀ x, Rapid (restrictToSiegelLevi f x)) (r : ℝ) :
    ∃ B, ∀ (a : L1 E n), ∀ k ∈ AdelicMaximalCompactH E n, ‖f (mA a.1 * k)‖ ≤ B * leviQuotientHeight a ^ r := by
  classical
  have : CompactSpace (AdelicMaximalCompactH E n) := isCompact_iff_compactSpace.1 hK
  have hT : FiniteDimensional ℂ (𝒯 f) := UnitaryWhittaker.CuspidalAdmissibility.T_fd hf.2.1
  have he : HasCompactTypeInTranslateSpan f f := fun x => Submodule.subset_span ⟨(x, 1), funext fun k => by simp [onK, SymplecticTransfer.rt]⟩
  obtain ⟨m, t, c, hl⟩ := @E4.exists_lagrange_dual_expansion _ _ (fun p : AdelicUnitaryNN E n × AdelicMaximalCompactH E n => onK (rt p.2.1 f) p.1) hT
  have hG : ∀ j, ∃ G, 0 ≤ G ∧ ∀ k : AdelicMaximalCompactH E n, ‖onK (rt (t j).2.1 f) (t j).1 k‖ ≤ G := fun j => by
    have cj : Continuous (onK (rt (t j).2.1 f) (t j).1) :=
      hf.1.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    obtain ⟨G, hG⟩ := (isCompact_range cj).isBounded.exists_norm_le
    exact ⟨|G|, abs_nonneg _, fun k => (hG _ ⟨k, rfl⟩).trans (le_abs_self _)⟩
  choose G G0 hG using hG
  have hq : ∀ q : AdelicMaximalCompactH E n, ∃ B, 0 ≤ B ∧ ∀ a : L1 E n, ‖f (mA a.1 * q.1)‖ ≤ B * leviQuotientHeight a ^ r := fun q => by
    obtain ⟨B, hB⟩ := hR q.1 r
    refine ⟨|B|, abs_nonneg _, fun a => (hB a).trans ?_⟩
    have := (Real.rpow_nonneg (zero_le_one.trans (SiegelLeviData.one_le_nrmL (fun g => UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht g) a)) r)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) this
  choose Bq Bq0 hBq using hq
  refine ⟨∑ j, (∑ q ∈ (c j).support, ‖c j q‖ * Bq q) * G j, fun a k hk => ?_⟩
  have e1 := congrFun (hl (onK f (mA a.1)) (he (mA a.1))) ⟨k, hk⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1
  change f (mA a.1 * k) = _ at e1
  have n0 := Real.rpow_nonneg (zero_le_one.trans (SiegelLeviData.one_le_nrmL (fun g => UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht g) a)) r
  rw [e1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, show (∑ q ∈ (c j).support, ‖c j q‖ * Bq q) * G j * leviQuotientHeight a ^ r =
    ((∑ q ∈ (c j).support, ‖c j q‖ * Bq q) * leviQuotientHeight a ^ r) * G j by ring]
  have h1 : ‖(c j).sum fun x z => z * onK f (mA a.1) x‖ ≤ (∑ q ∈ (c j).support, ‖c j q‖ * Bq q) * leviQuotientHeight a ^ r := by
    rw [Finsupp.sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBq q a) (norm_nonneg _)
  exact mul_le_mul h1 (hG j _) (norm_nonneg _) ((norm_nonneg _).trans h1)
theorem rapid_decay_shortest_vector_dual_lattice (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) (hn : 0 < n) (hf : Sec π du f) (hR : ∀ x, Rapid (restrictToSiegelLevi f x)) (M : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (a : L1 E n), ∀ k ∈ AdelicMaximalCompactH E n, ‖f (mA a.1 * k)‖ ≤ C * RankinSelbergTheory.mv (RankinSelbergTheory.iT a.1) ^ M := by
  have : NeZero n := ⟨hn.ne'⟩
  set d := 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) + 1 with hd
  have d0 : d ≠ 0 := by omega
  obtain ⟨B, hB⟩ := rapid_decay_uniform_on_maximalCompact hK hf hR (-((d * M : ℕ) : ℝ))
  have n1 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨|B| * n ^ M, by positivity, fun a k hk => ?_⟩
  set μ := RankinSelbergTheory.mv (RankinSelbergTheory.iT a.1) with hμ
  have μ0 : 0 < μ := RankinSelbergTheory.mv_pos _
  set W := ((n * μ)⁻¹ : ℝ) ^ ((d : ℝ)⁻¹) with hW
  have W0 : 0 < W := by positivity
  have Wd : W ^ d = (n * μ)⁻¹ := Real.rpow_inv_natCast_pow (by positivity) d0
  have hT : ∀ γ : AutomorphicRepresentationsGL.Γ1 E (Fin n), W ≤ ht (mA (γ.1.1 * a.1)).1 := fun γ => by
    obtain ⟨γ₀, e⟩ := Subgroup.mem_subgroupOf.1 γ.2
    set T := ht (mA (γ.1.1 * a.1)).1 with hT
    have T0 : 0 < T := by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (mA (γ.1.1 * a.1)).1]
    have key : (n * T ^ d : ℝ)⁻¹ ≤ μ := RankinSelbergTheory.le_mv fun x hx t ht₀ hl => by
      have := nrm_low (γ₀ := γ₀) hx ht₀ hl
      rw [e] at this
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      calc (1 : ℝ) ≤ _ := this
        _ = _ := by ring
    refine (pow_le_pow_iff_left₀ W0.le T0.le d0).1 ?_
    rw [Wd]
    have k1 : 1 ≤ μ * (n * T ^ d) := (inv_le_iff_one_le_mul₀ (by positivity)).1 key
    exact (inv_le_iff_one_le_mul₀ (by positivity)).2 (k1.trans_eq (by ring))
  have hN : W ≤ leviQuotientHeight a := le_ciInf hT
  have b1 := hB a k hk
  have b2 : leviQuotientHeight a ^ (-((d * M : ℕ) : ℝ)) ≤ W ^ (-((d * M : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos W0 hN (neg_nonpos.2 (Nat.cast_nonneg _))
  have b3 : W ^ (-((d * M : ℕ) : ℝ)) = (n * μ) ^ M := by
    rw [Real.rpow_neg W0.le, Real.rpow_natCast, pow_mul, Wd, inv_pow, inv_inv]
  have p0 : 0 ≤ leviQuotientHeight a ^ (-((d * M : ℕ) : ℝ)) := Real.rpow_nonneg (W0.le.trans hN) _
  calc _ ≤ B * leviQuotientHeight a ^ (-((d * M : ℕ) : ℝ)) := b1
    _ ≤ |B| * leviQuotientHeight a ^ (-((d * M : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self _) p0
    _ ≤ |B| * (n * μ) ^ M := by rw [← b3]; exact mul_le_mul_of_nonneg_left b2 (abs_nonneg _)
    _ = _ := by rw [mul_pow]; ring
end UnitaryWhittaker.UnfoldingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG ideleToAdele eV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} {f : AdelicUnitaryNN E n → ℂ}
theorem B_bd (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) (hst : SiegelHeightProperties E n) (hn : 0 < n) (hf : Sec π du f) (cen : AutomorphicRepresentationsGL.Cen π.1 0)
    (hb : ∃ B, ∀ x, ‖f x‖ ≤ B * hH x ^ ((n : ℝ) / 2)) (hR : ∀ x, Rapid (restrictToSiegelLevi f x)) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ k ∈ AdelicMaximalCompactH E n, ∀ g, ‖NormalisedLeviRestriction f k g‖ ≤ C * (min 1 (RankinSelbergTheory.dd g)) ^ N := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C₁, C₁0, h1⟩ := rapid_decay_shortest_vector_dual_lattice hK hn hf hR (n * N)
  obtain ⟨B, hB⟩ := hb
  obtain ⟨C, C0, hC⟩ := RankinSelbergTheory.C2.trans (F := E) hn
  set C' := max 1 C with hC'
  have C'1 : 1 ≤ C' := le_max_left _ _
  refine ⟨(C₁ + |B|) * C' ^ N, by positivity, fun k hk g => ?_⟩
  rw [Bt_eq_apply_mA_pj_mul hf cen]
  set a := AutomorphicRepresentationsGL.pj g with ha
  have a1 : adL a.1 = 1 := AutomorphicRepresentationsGL.mem_normOneSubgroup.1 a.2
  have e1 : RankinSelbergTheory.mv (RankinSelbergTheory.iT a.1) = RankinSelbergTheory.dd' g := by rw [RankinSelbergTheory.dd', RankinSelbergTheory.dd, RankinSelbergTheory.pj_iT_fst]
  have b1 := h1 a k hk
  rw [e1] at b1
  have b2 : ‖f (mA a.1 * k)‖ ≤ |B| := by
    refine (hB _).trans ?_
    have : hH (mA a.1 * k) = 1 := by
      have := CuspidalAdmissibility.hH_iwasawa_eq_adL hst a.1 (one_mem _) hk
      rwa [mul_one, a1] at this
    rw [this, Real.one_rpow, mul_one]
    exact le_abs_self _
  set s := min 1 (RankinSelbergTheory.dd' g) with hs
  have d0 := RankinSelbergTheory.dd'_pos g
  have s0 : 0 < s := lt_min one_pos d0
  have s1 : s ≤ 1 := min_le_left _ _
  have m : ‖f (mA a.1 * k)‖ ≤ (C₁ + |B|) * s ^ (n * N) := by
    rcases min_choice 1 (RankinSelbergTheory.dd' g) with e | e
    · rw [hs, e, one_pow, mul_one]; linarith
    · rw [hs, e]
      have : 0 ≤ RankinSelbergTheory.dd' g ^ (n * N) := by positivity
      nlinarith [abs_nonneg B]
  have d1 := RankinSelbergTheory.normalizedMinimalVector_pos g
  have q : s ^ n ≤ C' * min 1 (RankinSelbergTheory.dd g) := by
    rcases min_choice 1 (RankinSelbergTheory.dd g) with e | e
    · rw [e, mul_one]; exact (pow_le_one₀ s0.le s1).trans C'1
    · rw [e]
      calc s ^ n ≤ s ^ (n - 1) := pow_le_pow_of_le_one s0.le s1 (by omega)
        _ ≤ RankinSelbergTheory.dd' g ^ (n - 1) := pow_le_pow_left₀ s0.le (min_le_right _ _) _
        _ ≤ C * RankinSelbergTheory.dd g := hC g
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) d1.le
  have p : 0 < min 1 (RankinSelbergTheory.dd g) := lt_min one_pos d1
  calc _ ≤ (C₁ + |B|) * s ^ (n * N) := m
    _ = (C₁ + |B|) * (s ^ n) ^ N := by rw [pow_mul]
    _ ≤ (C₁ + |B|) * (C' * min 1 (RankinSelbergTheory.dd g)) ^ N := by
      have : 0 ≤ C₁ + |B| := by positivity
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q N) this
    _ = _ := by rw [mul_pow]; ring
theorem continuous_Bt (hf : Sec π du f) (x : AdelicUnitaryNN E n) : Continuous (NormalisedLeviRestriction f x) := by
  refine (Complex.continuous_ofReal.comp ?_).mul (hf.1.comp (continuous_adelicSiegelLevi₂.mul continuous_const))
  exact RankinSelbergTheory.ad_cont.rpow_const fun a => Or.inl (Hh.leviAbsDet_pos a).ne'
theorem cuspidal_normalisedLeviRestriction (hf : Sec π du f) {μL : Measure (L1 E n)} {DL : Set (L1 E n)}
    (hC : ∀ x, restrictToSiegelLevi f x ∈ C2 (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) μL DL) (k : AdelicUnitaryNN E n) : RankinSelbergTheory.Cu (NormalisedLeviRestriction f k) := by
  refine ⟨⟨continuous_Bt hf k, fun γ g => ?_⟩, fun g => ?_⟩
  · rw [NormalisedLeviRestriction, NormalisedLeviRestriction, map_mul, mul_assoc, UnfoldingPlaceByPlace.sec_rat hf, Hh.leviAbsDet_mul, UnfoldingPlaceByPlace.adL_ratG_eq_one, one_mul]
  · intro b hb ν D q g'
    set c : ℂ := ((adL g ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) with hc
    have e : ∀ u : AutomorphicRepresentationsGL.G1 E (Fin n), AutomorphicRepresentationsGL.res1 (rt g (NormalisedLeviRestriction f k)) u = c * restrictToSiegelLevi f (mA g * k) u := fun u => by
      have u1 : adL u.1 = 1 := AutomorphicRepresentationsGL.mem_normOneSubgroup.1 u.2
      show NormalisedLeviRestriction f k (u.1 * g) = c * f (mA u.1 * (mA g * k))
      rw [NormalisedLeviRestriction, Hh.leviAbsDet_mul, u1, one_mul, map_mul, mul_assoc]
    simp only [e]
    rw [integral_const_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.cuspidal_of_mem_cuspidal_L2 (hC (mA g * k)) b hb ν D q g', mul_zero]
end UnitaryWhittaker.UnfoldingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Function
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding UnitaryWhittaker.Four
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG ideleToAdele eV)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ch IsNondegenerateAdeleCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {χ : AddChar (AdeleRingProduct E) ℂ}
  {FX : Set (Fin n → AdeleRingProduct E)} {νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {FU : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
section abs
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul H] {Γ : Subgroup H} [Countable Γ] {μ : Measure H}
  [μ.IsMulLeftInvariant] {D : Set H}
theorem int_conj (hD : IsFundamentalDomain Γ D μ) (c d : H →* H) (hcd : ∀ x, c (d x) = x) (hdc : ∀ x, d (c x) = x)
    (hm : MeasurePreserving c μ μ) (hm' : MeasurePreserving d μ μ) (he : MeasurableEmbedding c) (h1 : ∀ g ∈ Γ, c g ∈ Γ)
    (h2 : ∀ g ∈ Γ, d g ∈ Γ) {f : H → ℂ} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) :
    ∫ x in D, f (c x) ∂μ = ∫ x in D, f x ∂μ := by
  let e : Γ → Γ := fun x => ⟨c x.1, h1 _ x.2⟩
  have hb : Bijective e := bijective_iff_has_inverse.2 ⟨fun x => ⟨d x.1, h2 _ x.2⟩,
    fun x => Subtype.ext (hdc _), fun x => Subtype.ext (hcd _)⟩
  have hS : IsFundamentalDomain Γ (d ⁻¹' D) μ := hD.preimage_of_equiv hm'.quasiMeasurePreserving hb fun x y => by
    show d (c x.1 * y) = x.1 * d y
    rw [map_mul, hdc]
  have ee : c ⁻¹' (d ⁻¹' D) = D := by ext x; simp only [Set.mem_preimage, hdc]
  have := hm.setIntegral_preimage_emb he f (d ⁻¹' D)
  rw [ee] at this
  rw [this]
  exact hS.setIntegral_eq hD fun g x => hf _ g.2 x
end abs
theorem mp_act (δ : GL (Fin n) E) : MeasurePreserving (fun x => RankinSelbergTheory.act x (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ)) (RankinSelbergTheory.μV E (Fin n)) (RankinSelbergTheory.μV E (Fin n)) := by
  have m : Measurable fun x : Fin n → AdeleRingProduct E => RankinSelbergTheory.act x (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ) := (RankinSelbergTheory.act_cont continuous_id continuous_const).measurable
  refine ⟨m, Measure.ext fun X hX => ?_⟩
  rw [Measure.map_apply m hX]
  have h := addEquivAddHaarChar_smul_preimage (RankinSelbergTheory.μV E (Fin n)) (X := X) (RankinSelbergTheory.actContinuousAddEquiv (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ))
  have c1 : addEquivAddHaarChar (RankinSelbergTheory.actContinuousAddEquiv (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) δ)) = 1 := NNReal.eq (by
    have := RankinSelbergTheory.Δ_rat (K := E) (ι := Fin n) δ
    simpa [RankinSelbergTheory.Δ] using this)
  rw [c1, one_smul] at h
  exact h
theorem int_act_fd (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) {f : AdelicVector₂ E n → ℂ} (hf : IsRationallyPeriodic f)
    (δ : GL (Fin n) E) : ∫ t in FX, f (RankinSelbergTheory.act t (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ)) ∂(RankinSelbergTheory.μV E (Fin n)) = ∫ t in FX, f t ∂(RankinSelbergTheory.μV E (Fin n)) := by
  set g := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) δ with hg
  set T : AdelicVector₂ E n → AdelicVector₂ E n := fun x => RankinSelbergTheory.act x g with hT
  set Ti : AdelicVector₂ E n → AdelicVector₂ E n := fun x => RankinSelbergTheory.act x g⁻¹ with hTi
  have mi : MeasurePreserving Ti (RankinSelbergTheory.μV E (Fin n)) (RankinSelbergTheory.μV E (Fin n)) := by
    have := mp_act (n := n) δ⁻¹
    rwa [map_inv] at this
  have mem : ∀ (δ' : GL (Fin n) E) (x : rationalVectorLattice E n), RankinSelbergTheory.act x.1 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ') ∈ rationalVectorLattice E n := fun δ' x => by
    obtain ⟨_, q, rfl⟩ := x
    exact ⟨q ᵥ* δ'.val, (RankinSelbergTheory.act_rat q δ').symm⟩
  let e : rationalVectorLattice E n → rationalVectorLattice E n := fun x => ⟨T x.1, mem δ x⟩
  have he : Bijective e := by
    refine bijective_iff_has_inverse.2 ⟨fun x => ⟨Ti x.1, by rw [hTi, hg, ← map_inv]; exact mem δ⁻¹ x⟩, fun x => ?_, fun x => ?_⟩
    · exact Subtype.ext (RankinSelbergTheory.act_inv x.1 g)
    · exact Subtype.ext (RankinSelbergTheory.act_inv' x.1 g)
  have hS : IsAddFundamentalDomain (rationalVectorLattice E n) (Ti ⁻¹' FX) (RankinSelbergTheory.μV E (Fin n)) :=
    hF.preimage_of_equiv mi.quasiMeasurePreserving he fun x y => by
      show Ti (T x.1 + y) = x.1 + Ti y
      rw [hTi]; simp only [RankinSelbergTheory.act_add]; rw [hT]; simp only [RankinSelbergTheory.act_inv]
  have ee : T ⁻¹' (Ti ⁻¹' FX) = FX := by
    ext x; simp only [Set.mem_preimage, hT, hTi, RankinSelbergTheory.act_inv]
  have emb' : MeasurableEmbedding T := (RankinSelbergTheory.actContinuousAddEquiv g).toHomeomorph.measurableEmbedding
  have := (mp_act (n := n) δ).setIntegral_preimage_emb emb' f (Ti ⁻¹' FX)
  rw [ee] at this
  rw [this]
  exact hS.setIntegral_eq hF hf.vadd
theorem mA_ratG_mem_rationalPoints (γ : GL (Fin n) E) : mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ) ∈ ΓH E n := UnitaryWhittaker.SiegelBruhatDecomposition.mem_ΓH.2 ⟨UnitaryLift.mH γ, UnfoldingPlaceByPlace.iH_mH_eq_mA_ratG γ⟩
theorem cU_cU_inv (a : LA E n) (x : SiegelUnipotentRadical n (AdeleRingProduct E)) : Hh.cU a (Hh.cU a⁻¹ x) = x :=
  Subtype.ext (by rw [Hh.leviConjRadical_val, Hh.leviConjRadical_val, map_inv]; group)
theorem cU_inv_cU (a : LA E n) (x : SiegelUnipotentRadical n (AdeleRingProduct E)) : Hh.cU a⁻¹ (Hh.cU a x) = x :=
  Subtype.ext (by rw [Hh.leviConjRadical_val, Hh.leviConjRadical_val, map_inv]; group)
theorem measurePreserving_cU (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU) {a : LA E n} (ha : adL a = 1) : MeasurePreserving (Hh.cU a) νU νU :=
  ⟨ParabolicIntegrationFormulas.measurable_cU _, by rw [ParabolicIntegrationFormulas.map_conj_eq_modulus_smul q, ha]; simp⟩
theorem cU_ratG_mem (δ : GL (Fin n) E) (x : (ΓH E n).subgroupOf (SiegelUnipotentRadical n (AdeleRingProduct E))) : (Hh.cU (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ) x.1).1 ∈ ΓH E n := by
  rw [Hh.leviConjRadical_val]
  exact mul_mem (mul_mem (mA_ratG_mem_rationalPoints δ) x.2) (inv_mem (mA_ratG_mem_rationalPoints δ))
theorem unipotentAverage_rational_levi_mul (hG : ΓG E n = ΓU _) (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU) {φ : AdelicOddUnitary E n → ℂ} (h : Bc φ)
    (γ : GL (Fin n) E) (g : AdelicOddUnitary E n) : unipotentAverage νU FU φ (emb (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ)) * g) = unipotentAverage νU FU φ g := by
  have := q.1
  set a := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ with ha
  have e1 : ∀ e : SiegelUnipotentRadical n (AdeleRingProduct E), φ (emb e.1 * (emb (mA a) * g)) = φ (emb (Hh.cU a⁻¹ e).1 * g) := fun e => by
    have hΓ := emb_Γ q h.inv hG (mA_ratG_mem_rationalPoints γ) (emb (Hh.cU a⁻¹ e).1 * g)
    rw [← hΓ, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← ParabolicIntegrationFormulas.um]
  have a1 : adL a = 1 := UnfoldingPlaceByPlace.adL_ratG_eq_one γ
  have a2 : adL a⁻¹ = 1 := by rw [Hh.leviAbsDet_inv, a1, inv_one]
  unfold unipotentAverage
  simp only [e1]
  refine int_conj (H := SiegelUnipotentRadical n (AdeleRingProduct E)) q.2.1 (Hh.cU a⁻¹ : SiegelUnipotentRadical n (AdeleRingProduct E) →* SiegelUnipotentRadical n (AdeleRingProduct E)) (Hh.cU a : SiegelUnipotentRadical n (AdeleRingProduct E) →* SiegelUnipotentRadical n (AdeleRingProduct E)) (cU_inv_cU _) (cU_cU_inv _)
    (measurePreserving_cU q a2) (measurePreserving_cU q a1) (Hh.cU a⁻¹).toHomeomorph.measurableEmbedding (fun x hx => ?_) (fun x hx => ?_)
    (f := fun e : SiegelUnipotentRadical n (AdeleRingProduct E) => φ (emb e.1 * g)) fun x hx y => ?_
  · show (Hh.cU a⁻¹ x).1 ∈ ΓH E n
    have := cU_ratG_mem γ⁻¹ ⟨x, hx⟩
    rwa [map_inv] at this
  · exact cU_ratG_mem γ ⟨x, hx⟩
  · show φ (emb (x.1 * y.1) * g) = φ (emb y.1 * g)
    rw [map_mul, mul_assoc]
    exact emb_Γ q h.inv hG hx _
def ct (γ : GL (Fin n) E) : GL (Fin n) E := ⟨γ.valᴴ, (γ⁻¹).valᴴ,
  by rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one], by rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]⟩
theorem ch_act_ratG_ct (y : Fin n → E) (γ : GL (Fin n) E) (s : Fin n → AdeleRingProduct E) :
    ch χ y (RankinSelbergTheory.act s (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (ct γ))) = ch χ (y ᵥ* γ.val.map star) s := by
  unfold ch
  congr 1
  have e : ∀ i, RankinSelbergTheory.act s (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (ct γ)) i = ∑ j, s j * φK E (star (γ.val i j)) := fun i => rfl
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : φK E ((y ᵥ* γ.val.map star) j) = ∑ i, φK E (y i) * φK E (star (γ.val i j)) := by
    simp [vecMul, dotProduct, map_sum]
  rw [this, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring
theorem cfX_unipotentAverage_rational_levi_mul (hps : IsNondegenerateAdeleCharacter χ) (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) (hG : ΓG E n = ΓU _)
    (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU) {φ : AdelicOddUnitary E n → ℂ} (h : Bc φ) (γ : GL (Fin n) E) (y : Fin n → E) (g : AdelicOddUnitary E n) :
    cfX χ FX (unipotentAverage νU FU φ) y (emb (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ)) * g) = cfX χ FX (unipotentAverage νU FU φ) (y ᵥ* γ.val.map star) g := by
  set g' := emb (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ)) * g with hg'
  have hP : IsRationallyPeriodic fun t => unipotentAverage νU FU φ (uX t * g') * conj (ch χ y t) :=
    (isRationallyPeriodic_unipotentAverage q hG h.inv g').mul ((isRationallyPeriodic_ch hps y 0).conj)
  unfold cfX
  rw [← int_act_fd hF hP (ct γ)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have e : RankinSelbergTheory.act s (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (ct γ)) = s ᵥ* (jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ)).valᴴ := by
    have e0 : ((ct γ).val).map (φK E) = (jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ)).valᴴ := by
      refine Matrix.ext fun i j => ?_
      show φK E (star (γ.val j i)) = star (φK E (γ.val j i))
      exact φK_star _
    rw [RankinSelbergTheory.act, RankinSelbergTheory.adelicMatrix_rationalGL, e0]
  beta_reduce
  rw [ch_act_ratG_ct, e, hg', ← mul_assoc, show emb (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ)) = emb (mH (jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ))) from rfl,
    vectorUnipotent_vecMul_mul_emb_evenLevi, mul_assoc, ← show emb (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ)) = emb (mH (jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ))) from rfl, unipotentAverage_rational_levi_mul hG q h]
theorem continuous_cfX (hps : IsNondegenerateAdeleCharacter χ) (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1) {Φ : AdelicOddUnitary E n → ℂ} (c : Continuous Φ) {C : ℝ} (hC : ∀ g, ‖Φ g‖ ≤ C)
    (y : Fin n → E) : Continuous (cfX χ FX Φ y) := by
  have : IsFiniteMeasure ((RankinSelbergTheory.μV E (Fin n)).restrict FX) := ⟨by simp [h1]⟩
  refine continuous_of_dominated (bound := fun _ => C) (fun g => ?_) (fun g => .of_forall fun t => ?_) (integrable_const _) ?_
  · exact ((c.comp (Four.continuous_uX.mul continuous_const)).mul (Complex.continuous_conj.comp (hps.continuous_dualCharacter y))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_conj, hps.norm_dualCharacter, mul_one]; exact hC _
  · exact .of_forall fun t => (c.comp (continuous_const.mul continuous_id)).mul continuous_const
end UnitaryWhittaker.UnfoldingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Function
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding UnitaryWhittaker.Four
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG ideleToAdele eV)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ch IsNondegenerateAdeleCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem star_adelicDiagonalElement_eq_self (i : Fin n) : star (SymplecticTransfer.eA n E i) = SymplecticTransfer.eA n E i := by
  unfold SymplecticTransfer.eA
  split_ifs <;> simp
theorem ya_eA_eq_star_lr (a : LA E n) : ya (SymplecticTransfer.eA n E) a = star (RankinSelbergTheory.lr a) := by
  funext j
  show ∑ i, φK E (SymplecticTransfer.eA n E i) * star ((jG a).val i j) = star (∑ i, φK E (SymplecticTransfer.eA n E i) * (jG a).val i j)
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul', ← φK_star, star_adelicDiagonalElement_eq_self]
theorem inf_star (x : Fin n → AdeleRingProduct E) : ‖RankinSelbergTheory.inf (star x)‖ = ‖RankinSelbergTheory.inf x‖ := by
  have k : ∀ y : Fin n → AdeleRingProduct E, ‖RankinSelbergTheory.inf (star y)‖ ≤ ‖RankinSelbergTheory.inf y‖ := fun y =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      show ‖star (y i).1‖ ≤ _
      rw [norm_star]
      exact norm_le_pi_norm (RankinSelbergTheory.inf y) i
  refine le_antisymm (k x) ?_
  simpa using k (star x)
theorem lev_star {L : ℕ} {x : Fin n → AdeleRingProduct E} (h : RankinSelbergTheory.Lev L (star x)) : RankinSelbergTheory.Lev L x := fun i => by
  have := star_mem_Ohat (h i)
  rw [star_mul', star_natCast] at this
  simpa using this
theorem vec_star (y : Fin n → E) (M : Matrix (Fin n) (Fin n) E) : y ᵥ* M.map star = star (star y ᵥ* M) := by
  funext j
  simp [vecMul, dotProduct, star_sum]
theorem gm {a C₁ C₂ s w : ℝ} (a0 : 0 ≤ a) (C1 : 0 ≤ C₁) (C2 : 0 ≤ C₂) (s0 : 0 ≤ s) (w0 : 0 ≤ w)
    (h1 : a ≤ C₁ * s ^ 2) (h2 : a ≤ C₂ * w ^ 2) : a ≤ (C₁ + C₂) * s * w := by
  refine (pow_le_pow_iff_left₀ a0 (by positivity) two_ne_zero).1 ?_
  calc a ^ 2 = a * a := sq a
    _ ≤ (C₁ * s ^ 2) * (C₂ * w ^ 2) := mul_le_mul h1 h2 a0 (by positivity)
    _ = (C₁ * C₂) * (s * w) ^ 2 := by ring
    _ ≤ (C₁ + C₂) ^ 2 * (s * w) ^ 2 := by
      gcongr
      nlinarith [mul_nonneg C1 C2, sq_nonneg C₁, sq_nonneg C₂]
    _ = _ := by ring
variable {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} {f : AdelicUnitaryNN E n → ℂ}
  {FX : Set (Fin n → AdeleRingProduct E)} {νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {FU : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
theorem dat_ex (base : Base) (hU : Unr E) (hpl : PlaceDecomposition ψ n) (hsm : SmoothedVectorProperties ψ m) (hn : 0 < n) (four : StFour ψ m)
    {σ : Rep E n} {φ : AdelicOddUnitary E n → ℂ} (hσ : IsCusp m σ) (hφ : SmV m σ φ) (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU)
    (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1)
    (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) (hst : SiegelHeightProperties E n) (hf : Sec π du f) (cen : AutomorphicRepresentationsGL.Cen π.1 0)
    (hb : ∃ B, ∀ x, ‖f x‖ ≤ B * hH x ^ ((n : ℝ) / 2)) {μL : Measure (L1 E n)} {DL : Set (L1 E n)}
    (hC : ∀ x, restrictToSiegelLevi f x ∈ C2 (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) μL DL) (hR : ∀ x, Rapid (restrictToSiegelLevi f x)) :
    ∃ (L : ℕ) (CA CB : ℕ → ℝ), 0 < L ∧ (∀ N, 0 ≤ CA N) ∧ (∀ N, 0 ≤ CB N) ∧ ∀ k ∈ AdelicMaximalCompactH E n,
      Dat (ψ.χ)⁻¹ L CA CB (fun a => unipotentAverage νU FU φ (emb (mA a * k)))
        (fun a => cfX ψ.χ FX (unipotentAverage νU FU φ) (SymplecticTransfer.eA n E) (emb (mA a * k))) (NormalisedLeviRestriction f k) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hG : ΓG E n = ΓU _ := hpl.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Bφ, hBφ⟩ := ((hsm σ hσ).1 φ φ 0 1 hφ hφ).2.2.2.2.1
  have bc : Bc φ := ⟨cusp_cont hσ hφ.1, ⟨Bφ, hBφ⟩, fun γ h g => cusp_inv hσ hφ.1 h g⟩
  obtain ⟨g1, g2, L, L0, g3⟩ := four σ φ hσ hφ νU FU q FX hF h1
  have ps := ψ.ps
  have hA : ∀ N : ℕ, ∃ C, 0 ≤ C ∧ ∀ k ∈ AdelicMaximalCompactH E n, ∀ a : LA E n,
      ‖cfX ψ.χ FX (unipotentAverage νU FU φ) (SymplecticTransfer.eA n E) (emb (mA a * k))‖ ≤ C * RankinSelbergTheory.small2 a ^ N * RankinSelbergTheory.wt L N (RankinSelbergTheory.lr a) := fun N => by
    obtain ⟨C₁, C₁0, c1⟩ := norm_cfX_unipotentAverage_le_small2_pow base hU hpl hsm hn hσ hφ q ps h1 (2 * N)
    obtain ⟨C₂, c2⟩ := g3 (2 * N : ℕ)
    refine ⟨C₁ + |C₂|, by positivity, fun k hk a => ?_⟩
    set x := RankinSelbergTheory.lr a
    have s0 := RankinSelbergTheory.C2.small2_nonneg hn a
    by_cases e : RankinSelbergTheory.Lev L x
    · have hw : RankinSelbergTheory.wt L N x = (1 + ‖RankinSelbergTheory.inf x‖) ^ (-(N : ℝ)) := by rw [RankinSelbergTheory.wt, if_pos e]
      have w0 : 0 < 1 + ‖RankinSelbergTheory.inf x‖ := by positivity
      rw [hw]
      refine gm (norm_nonneg _) C₁0 (abs_nonneg _) (by positivity) (by positivity) ?_ ?_
      · rw [← pow_mul, mul_comm N 2]; exact c1 _ a k hk
      · have := (c2 (SymplecticTransfer.eA n E) a k hk).1
        rw [ya_eA_eq_star_lr, inf_star] at this
        refine this.trans ?_
        have e2 : ((1 + ‖RankinSelbergTheory.inf x‖) ^ (-(N : ℝ))) ^ 2 = (1 + ‖RankinSelbergTheory.inf x‖) ^ (-((2 * N : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul w0.le]; congr 1; push_cast; ring
        rw [e2]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    · have : cfX ψ.χ FX (unipotentAverage νU FU φ) (SymplecticTransfer.eA n E) (emb (mA a * k)) = 0 := by
        by_contra c
        have := (c2 (SymplecticTransfer.eA n E) a k hk).2 c
        rw [ya_eA_eq_star_lr] at this
        exact e (lev_star this)
      rw [this, RankinSelbergTheory.wt, if_neg e]; simp
  choose CA CA0 hCA using hA
  have hB := fun N : ℕ => B_bd hK hst hn hf cen hb hR N
  choose CB CB0 hCB using hB
  refine ⟨L, CA, CB, L0, CA0, CB0, fun k hk => ?_⟩
  have hcu := cuspidal_normalisedLeviRestriction hf hC k
  have em : ∀ (γ : GL (Fin n) E) (g : LA E n) (y : Fin n → E),
      cfX ψ.χ FX (unipotentAverage νU FU φ) y (emb (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * g) * k)) =
      cfX ψ.χ FX (unipotentAverage νU FU φ) (y ᵥ* γ.val.map star) (emb (mA g * k)) := fun γ g y => by
    rw [← cfX_unipotentAverage_rational_levi_mul ps hF hG q bc, map_mul, map_mul, map_mul, mul_assoc, map_mul]
  refine ⟨?_, hcu.cont, ?_, fun γ g => hcu.inv γ g, RankinSelbergTheory.C2.mirabolicCuspidal_of_cusp (RankinSelbergTheory.C2.ps_inv (RankinSelbergTheory.C2.ps_inv ps)) ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_cfX ps h1 (continuous_unipotentAverage q bc) (norm_unipotentAverage_le q hBφ) _).comp (emb_cont.comp (continuous_adelicSiegelLevi₂.mul continuous_const))
  · rintro _ ⟨γ, a, rfl⟩ g
    show cfX ψ.χ FX (unipotentAverage νU FU φ) (SymplecticTransfer.eA n E) (emb (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * g) * k)) = _
    have se : star (SymplecticTransfer.eA n E) = SymplecticTransfer.eA n E := funext star_adelicDiagonalElement_eq_self
    rw [em, vec_star, se, (RankinSelbergTheory.C2.lastBasisVector_vecMul_eq_iff hn).2 a, se]
  · exact hcu
  · intro g c
    obtain ⟨C₀, c0⟩ := g3 0
    have := (c0 (SymplecticTransfer.eA n E) g k hk).2 c
    rw [ya_eA_eq_star_lr] at this
    exact lev_star this
  · exact fun N g => hCA N k hk g
  · exact fun N g => hCB N k hk g
  · intro γ hγ g
    set g' := emb (mA g * k) with hg'
    have se : star (SymplecticTransfer.eA n E) = SymplecticTransfer.eA n E := funext star_adelicDiagonalElement_eq_self
    have e1 : ∀ ξ : {ξ : Fin n → E // ξ ≠ 0}, cfX ψ.χ FX (unipotentAverage νU FU φ) (SymplecticTransfer.eA n E) (emb (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (γ ξ) * g) * k)) =
        cfX ψ.χ FX (unipotentAverage νU FU φ) (star ξ.1) g' := fun ξ => by
      rw [em, vec_star, se, hγ]
    simp only [e1]
    have inj : Injective fun ξ : {ξ : Fin n → E // ξ ≠ 0} => star ξ.1 := fun a b e => Subtype.ext (star_injective e)
    refine (inj.hasSum_iff fun y hy => ?_).2 (g1 g')
    have y0 : y = 0 := by
      by_contra c
      exact hy ⟨⟨star y, fun e => c (by simpa using congrArg star e)⟩, star_star y⟩
    rw [y0]; exact g2 g'
end UnitaryWhittaker.UnfoldingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Function
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding UnitaryWhittaker.Four
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG ideleToAdele eV)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ch IsNondegenerateAdeleCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section
variable {A : Type} [CommRing A] [StarRing A] [Invertible (2 : A)]
theorem mat_P (b : Skew n A) (t : Fin n → A) (c : GL (Fin n) A) (i j : Fin n) :
    UnitaryLift.mat (emb (UnitaryLift.nH b) * uX t * mG c) (.inl (.inl i)) (.inl (.inl j)) = c.val i j := by
  have e : UnitaryLift.mat (emb (UnitaryLift.nH b) * uX t * mG c) = (fromBlocks (fromBlocks 1 b.1 0 1) 0 0 1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) * UnitaryLift.mat (uX t) *
    fromBlocks (fromBlocks c.val 0 0 (c⁻¹).valᴴ) 0 0 1 := rfl
  rw [e, UnitaryWhittaker.Four.uX_eq_uG, UnitaryWhittaker.Four.mat_heisenbergElement]
  simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]
theorem mat_P' (b : Skew n A) (t : Fin n → A) (c : GL (Fin n) A) (i : Fin n) :
    UnitaryLift.mat (emb (UnitaryLift.nH b) * uX t * mG c) (.inl (.inl i)) (.inr ()) = -star (t i) := by
  have e : UnitaryLift.mat (emb (UnitaryLift.nH b) * uX t * mG c) = (fromBlocks (fromBlocks 1 b.1 0 1) 0 0 1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) * UnitaryLift.mat (uX t) *
    fromBlocks (fromBlocks c.val 0 0 (c⁻¹).valᴴ) 0 0 1 := rfl
  rw [e, UnitaryWhittaker.Four.uX_eq_uG, UnitaryWhittaker.Four.mat_heisenbergElement]
  simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]
theorem argN_emb_nH_mul_uX_mul_mG (b : Skew n A) (t : Fin n → A) (c : GL (Fin n) A) :
    UnitaryLift.whittakerArgument (emb (UnitaryLift.nH b) * uX t * mG c) = supA c.val - ∑ i, SymplecticTransfer.eA n A i * star (t i) := by
  have e1 : (UnitaryLift.mat (emb (UnitaryLift.nH b) * uX t * mG c)).toBlocks₁₁.toBlocks₁₁ = c.val := Matrix.ext fun i j => mat_P b t c i j
  rw [UnitaryLift.whittakerArgument, e1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mat_P', mul_neg]
end
variable {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} {f : AdelicUnitaryNN E n → ℂ}
  {FX : Set (Fin n → AdeleRingProduct E)} {νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {FU : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
theorem chi_t (t : Fin n → AdeleRingProduct E) : ψ.χ (-∑ i, SymplecticTransfer.eA n (AdeleRingProduct E) i * star (t i)) = conj (ch ψ.χ (SymplecticTransfer.eA n E) t) := by
  have e : ∑ i, SymplecticTransfer.eA n (AdeleRingProduct E) i * star (t i) = star (∑ i, φK E (SymplecticTransfer.eA n E i) * t i) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul', ← φK_star, star_adelicDiagonalElement_eq_self]
    exact congrArg (· * star (t i)) (congrFun (RankinSelbergTheory.C2.rationalVector_lastBasisVector (F := E) (n := n)) i).symm
  rw [e, AddChar.map_neg_eq_inv, ψ.cj]
  exact Complex.inv_eq_conj (ψ.ps.nrm _)
theorem W_A (hMN : StMeasN' E n) {φ : AdelicOddUnitary E n → ℂ} (hc : Continuous φ) (hi : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g)
    (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU) (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n)))
    (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1) (k : AdelicUnitaryNN E n) (a : LA E n) :
    RankinSelbergTheory.PartialWhittakerCoefficient (ψ.χ)⁻¹ 1 (fun a => cfX ψ.χ FX (unipotentAverage νU FU φ) (SymplecticTransfer.eA n E) (emb (mA a * k))) a = UnitaryLift.Wφ ψ m φ (emb (mA a * k)) := by
  set g' := emb (mA a * k) with hg'
  have key := hMN m.ν m.F m.q νU FU q FX hF h1 (fun u => φ (u * g') * ψ.χ (UnitaryLift.whittakerArgument u))
    ((hc.comp (continuous_id.mul continuous_const)).mul FlathDecomposition.chi_cont) (fun γ hγ g hg => by
      show φ (γ * g * g') * ψ.χ (UnitaryLift.whittakerArgument (γ * g)) = φ (g * g') * ψ.χ (UnitaryLift.whittakerArgument g)
      rw [FlathDecomposition.chi_mul hγ.2 hg, FlathDecomposition.chi_rat hγ.1, one_mul, mul_assoc, hi _ hγ.1])
  rw [UnitaryLift.Wφ]
  refine Eq.trans ?_ key.symm
  rw [RankinSelbergTheory.PartialWhittakerCoefficient]
  refine integral_congr_ae (.of_forall fun v => ?_)
  set c := ψ.χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v.1) with hcv
  have ec : conj ((ψ.χ)⁻¹ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v.1)) = c := by
    rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, ← Complex.inv_eq_conj (by simp [ψ.ps.nrm]), inv_inv]
  have eg : emb (mA (v.1.1 * a) * k) = mG (jG v.1.1) * g' := by
    rw [hg', map_mul, map_mul, map_mul, mul_assoc, map_mul]; rfl
  beta_reduce
  rw [ec, eg, cfX, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t => ?_)
  beta_reduce
  have e1 : ∀ e : SiegelUnipotentRadical n (AdeleRingProduct E), φ (emb e.1 * uX t * mG (jG v.1.1) * g') * ψ.χ (UnitaryLift.whittakerArgument (emb e.1 * uX t * mG (jG v.1.1))) =
      φ (emb e.1 * (uX t * (mG (jG v.1.1) * g'))) * (c * conj (ch ψ.χ (SymplecticTransfer.eA n E) t)) := fun e => by
    obtain ⟨b, hb⟩ := UnitaryWhittaker.mem_siegelRadical_iff₂.1 e.2
    rw [← hb, argN_emb_nH_mul_uX_mul_mG, sub_eq_add_neg, AddChar.map_add_eq_mul, chi_t]
    simp only [mul_assoc]
    rfl
  simp only [e1]
  rw [integral_mul_const, unipotentAverage, mul_assoc, mul_comm (conj _)]
theorem W_B (hf : Sec π du f) (k : AdelicUnitaryNN E n) (a : LA E n) :
    RankinSelbergTheory.PartialWhittakerCoefficient ((ψ.χ)⁻¹)⁻¹ 1 (NormalisedLeviRestriction f k) a = ((adL a ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * SectionWhittakerValue₂ ψ f (mA a * k) := by
  rw [inv_inv, UnfoldingPlaceByPlace.sectionWhittakerValue_eq_integral, RankinSelbergTheory.PartialWhittakerCoefficient, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have v1 : adL v.1.1 = 1 := AutomorphicRepresentationsGL.mem_normOneSubgroup.1 v.1.2
  beta_reduce
  rw [NormalisedLeviRestriction, Hh.leviAbsDet_mul, v1, one_mul, map_mul, mul_assoc, mul_assoc]
end UnitaryWhittaker.UnfoldingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Function
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding UnitaryWhittaker.Four
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG ideleToAdele eV)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ch IsNondegenerateAdeleCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} {f : AdelicUnitaryNN E n → ℂ}
  {FX : Set (Fin n → AdeleRingProduct E)} {νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {FU : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
theorem cpow_mul_rpow_neg_eq_half_shift {a : ℝ} (a0 : 0 < a) (s : ℂ) : (a : ℂ) ^ s * ((a ^ (-(n : ℝ)) : ℝ) : ℂ) =
    ((a ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * (a : ℂ) ^ (s - (n : ℂ) / 2) := by
  have c0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 a0.ne'
  have e : ((a ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) = (a : ℂ) ^ (-((n : ℂ) / 2)) := by
    rw [Complex.ofReal_cpow a0.le]; push_cast; rfl
  have e2 : ((a ^ (-(n : ℝ)) : ℝ) : ℂ) = (a : ℂ) ^ (-((n : ℂ) / 2)) * (a : ℂ) ^ (-((n : ℂ) / 2)) := by
    rw [← Complex.cpow_add _ _ c0, Complex.ofReal_cpow a0.le]; push_cast; congr 1; ring
  rw [e, e2, sub_eq_add_neg s, Complex.cpow_add _ _ c0]; ring
theorem hH_mA_mul_eq_adL (hst : SiegelHeightProperties E n) (a : LA E n) {k : AdelicUnitaryNN E n} (hk : k ∈ AdelicMaximalCompactH E n) : hH (mA a * k) = adL a := by
  have := CuspidalAdmissibility.hH_iwasawa_eq_adL hst a (one_mem _) hk
  rwa [mul_one] at this
theorem in1 (hst : SiegelHeightProperties E n) (hf : Sec π du f) {φ : AdelicOddUnitary E n → ℂ} (s : ℂ) (a : LA E n) {k : AdelicUnitaryNN E n} (hk : k ∈ AdelicMaximalCompactH E n) :
    ∫ e in FU, φ (emb (e.1 * mA a * k)) * fl s f (e.1 * mA a * k) * ((adL a ^ (-(n : ℝ)) : ℝ) : ℂ) ∂νU =
      unipotentAverage νU FU φ (emb (mA a * k)) * NormalisedLeviRestriction f k a * (RankinSelbergTheory.ad a : ℂ) ^ (s - (n : ℂ) / 2) := by
  have p := Hh.leviAbsDet_pos a
  have e1 : ∀ e : SiegelUnipotentRadical n (AdeleRingProduct E), φ (emb (e.1 * mA a * k)) * fl s f (e.1 * mA a * k) * ((adL a ^ (-(n : ℝ)) : ℝ) : ℂ) =
      φ (emb e.1 * emb (mA a * k)) * (NormalisedLeviRestriction f k a * (RankinSelbergTheory.ad a : ℂ) ^ (s - (n : ℂ) / 2)) := fun e => by
    have h1 : hH (e.1 * mA a * k) = adL a := by
      rw [ParabolicIntegrationFormulas.um, CuspidalAdmissibility.hH_iwasawa_eq_adL hst a (Hh.cU a⁻¹ e).2 hk]
    have h2 : f (e.1 * mA a * k) = f (mA a * k) := by rw [mul_assoc]; exact hf.2.2.1 _ e.2 _
    rw [fl, h1, h2, mul_assoc e.1, map_mul]
    have := cpow_mul_rpow_neg_eq_half_shift (n := n) p s
    show _ = φ _ * (((adL a ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * f (mA a * k) * (adL a : ℂ) ^ (s - (n : ℂ) / 2))
    calc _ = φ (emb e.1 * emb (mA a * k)) * f (mA a * k) * ((adL a : ℂ) ^ s * ((adL a ^ (-(n : ℝ)) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [this]; ring
  simp only [e1]
  rw [integral_mul_const, unipotentAverage, mul_assoc]
def UnfoldedIntegrand (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (φ : AdelicOddUnitary E n → ℂ) (f : AdelicUnitaryNN E n → ℂ) (s : ℂ) (h : AdelicUnitaryNN E n) : ℂ :=
  UnitaryLift.Wφ ψ m φ (emb h) * ((hH h : ℂ) ^ s * SectionWhittakerValue₂ ψ f h)
theorem Gw_unipotent_mul (me : StMeas (unitaryDatumG E n)) (hst : SiegelHeightProperties E n) (hf : Sec π du f) {φ : AdelicOddUnitary E n → ℂ} (hi : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g)
    (s : ℂ) {ν : AdelicUnitaryNN E n} (hν : ν ∈ EvenUnitaryBorelRadical n (AdeleRingProduct E)) (x : AdelicUnitaryNN E n) : UnfoldedIntegrand ψ m φ f s (ν * x) = UnfoldedIntegrand ψ m φ f s x := by
  have c : ψ.χ (UnitaryLift.whittakerArgument (emb ν)) ≠ 0 := ψ.ps.ne _
  rw [UnfoldedIntegrand, UnfoldedIntegrand, map_mul, ZetaIntegralNonvanishing₂.W_left me hi (Cv.emb_mem_unipotent hν), ZetaIntegralNonvanishing₂.whittaker_mul_left_of_mem_NH hf hν, ZetaIntegralNonvanishing₂.hH_mul_left_of_mem_NH hst hν]
  field_simp
theorem mem_NH_of_mem_UH_unipotent {e : AdelicUnitaryNN E n} (h : e ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : e ∈ EvenUnitaryBorelRadical n (AdeleRingProduct E) := by
  obtain ⟨b, hb⟩ := UnitaryWhittaker.mem_siegelRadical_iff₂.1 h
  exact mem_evenUnitaryBorelRadical_iff.2 ⟨1, b, fun i j _ => rfl, by rw [← hb]; simp⟩
theorem Gw_levi_mul_compact_eq (me : StMeas (unitaryDatumG E n)) (hst : SiegelHeightProperties E n) (hf : Sec π du f) (hMN : StMeasN' E n) {φ : AdelicOddUnitary E n → ℂ} (hc : Continuous φ)
    (hi : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU)
    (hF : IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n))) (h1 : RankinSelbergTheory.μV E (Fin n) FX = 1) (s : ℂ) (a : LA E n)
    {k : AdelicUnitaryNN E n} (hk : k ∈ AdelicMaximalCompactH E n) (e : SiegelUnipotentRadical n (AdeleRingProduct E)) :
    UnfoldedIntegrand ψ m φ f s (e.1 * mA a * k) * ((adL a ^ (-(n : ℝ)) : ℝ) : ℂ) =
      RankinSelbergTheory.PartialWhittakerCoefficient (ψ.χ)⁻¹ 1 (fun a => cfX ψ.χ FX (unipotentAverage νU FU φ) (SymplecticTransfer.eA n E) (emb (mA a * k))) a *
        RankinSelbergTheory.PartialWhittakerCoefficient ((ψ.χ)⁻¹)⁻¹ 1 (NormalisedLeviRestriction f k) a * (RankinSelbergTheory.ad a : ℂ) ^ (s - (n : ℂ) / 2) := by
  have p := Hh.leviAbsDet_pos a
  rw [W_A hMN hc hi q hF h1, W_B hf, mul_assoc e.1, Gw_unipotent_mul me hst hf hi s (mem_NH_of_mem_UH_unipotent e.2), UnfoldedIntegrand, hH_mA_mul_eq_adL hst a hk]
  have := cpow_mul_rpow_neg_eq_half_shift (n := n) p s
  show _ = UnitaryLift.Wφ ψ m φ (emb (mA a * k)) * (((adL a ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * SectionWhittakerValue₂ ψ f (mA a * k)) * (adL a : ℂ) ^ (s - (n : ℂ) / 2)
  calc _ = UnitaryLift.Wφ ψ m φ (emb (mA a * k)) * SectionWhittakerValue₂ ψ f (mA a * k) * ((adL a : ℂ) ^ s * ((adL a ^ (-(n : ℝ)) : ℝ) : ℂ)) := by ring
    _ = _ := by rw [this]; ring
theorem S_inv (hst : SiegelHeightProperties E n) {x : ℝ} (γ : AdelicUnitaryNN E n) (hγ : γ ∈ ΓH E n) (h : AdelicUnitaryNN E n) :
    ∑' q : RationalSiegelCosets E n, hH (q.out.1 * (γ * h)) ^ x = ∑' q : RationalSiegelCosets E n, hH (q.out.1 * h) ^ x := by
  have e : ∀ q : RationalSiegelCosets E n, hH ((rmul ⟨γ, hγ⟩ q).out.1 * h) ^ x = hH (q.out.1 * (γ * h)) ^ x := fun q => by
    obtain ⟨p, hp, e⟩ := out_rmul ⟨γ, hγ⟩ q
    rw [e, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc, UnfoldingPlaceByPlace.siegelHeight_rationalParabolic_mul hst hp, mul_assoc]
  simp only [← e]
  exact (rmul ⟨γ, hγ⟩).tsum_eq fun q => hH (q.out.1 * h) ^ x
theorem sum_bd (base : Base) (hU : Unr E) (hst : SiegelHeightProperties E n) (hpl : PlaceDecomposition ψ n) (hsm : SmoothedVectorProperties ψ m) {σ : Rep E n} {φ : AdelicOddUnitary E n → ℂ} (hσ : IsCusp m σ) (hφ : SmV m σ φ)
    {x : ℝ} (hx : (n : ℝ) < x) : ∃ K₀ : ℝ, ∀ h, ‖φ (emb h)‖ * ∑' q : RationalSiegelCosets E n, hH (q.out.1 * h) ^ x ≤ K₀ := by
  obtain ⟨B, r, hBr⟩ := tsum_hH_rpow_le_height hst hx
  obtain ⟨hI, hS, hHt, -, -, -⟩ := base
  have hIwa := hI E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU
  obtain ⟨Ω, c, hΩ, hcov⟩ := hS E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU
  obtain ⟨C1, hC1, hht⟩ := ht_sieg (unitaryDatumH E n) hIwa (hHt E (EvenUnitaryIndex n)) hΩ c
  set M := max r 0 with hM
  obtain ⟨C, hC⟩ := ((hsm σ hσ).1 φ φ 0 1 hφ hφ).2.2.2.2.2 (emb '' Ω) |c| M (isΩ_emb hΩ)
  refine ⟨|C| * |B| * C1 ^ M, fun h => ?_⟩
  obtain ⟨γ, hγ, t, hs⟩ := hcov h
  have hΓ : emb γ ∈ ΓG E n := by rw [hpl.2.2.2.2.2.2.2.2.2.2.1]; exact emb_ΓU hγ
  have e1 : φ (emb h) = φ (emb (γ * h)) := by rw [map_mul, cusp_inv hσ hφ.1 hΓ]
  have d1 := hC _ _ (sieg_emb hs)
  have m0 : 0 ≤ M := le_max_right _ _
  have d1' : ‖φ (emb h)‖ ≤ |C| * Real.exp (-M * ‖t‖) := by
    rw [e1]
    have : -M * ‖(Sum.elim t 0 : OddUnitaryIndex n → ℝ)‖ ≤ -M * ‖t‖ := by nlinarith [norm_elim_ge t]
    exact d1.trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 this) (Real.exp_pos _).le (abs_nonneg C))
  have h1 := (hHt E (EvenUnitaryIndex n)).1 (γ * h).1
  have d2 : ∑' q : RationalSiegelCosets E n, hH (q.out.1 * h) ^ x ≤ |B| * (C1 ^ M * Real.exp (M * ‖t‖)) := by
    rw [← S_inv hst γ hγ h]
    refine (hBr (γ * h)).trans ?_
    have a1 : ht (γ * h).1 ^ r ≤ ht (γ * h).1 ^ M := Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)
    have a2 : ht (γ * h).1 ^ M ≤ (C1 * Real.exp ‖t‖) ^ M := Real.rpow_le_rpow (by linarith) (hht _ _ hs) m0
    rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm ‖t‖] at a2
    have a0 : 0 ≤ ht (γ * h).1 ^ r := Real.rpow_nonneg (by linarith) r
    calc B * ht (γ * h).1 ^ r ≤ |B| * ht (γ * h).1 ^ r := mul_le_mul_of_nonneg_right (le_abs_self B) a0
      _ ≤ _ := mul_le_mul_of_nonneg_left (a1.trans a2) (abs_nonneg B)
  calc _ ≤ |C| * Real.exp (-M * ‖t‖) * (|B| * (C1 ^ M * Real.exp (M * ‖t‖))) :=
        mul_le_mul d1' d2 (tsum_nonneg fun q => Real.rpow_nonneg (hst.2.1 _).le _) (by positivity)
    _ = |C| * |B| * C1 ^ M * (Real.exp (-M * ‖t‖) * Real.exp (M * ‖t‖)) := by ring
    _ = _ := by rw [← Real.exp_add, show -M * ‖t‖ + M * ‖t‖ = 0 by ring, Real.exp_zero, mul_one]
end UnitaryWhittaker.UnfoldingIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Function
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding UnitaryWhittaker.Four
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG ideleToAdele eV)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (ch IsNondegenerateAdeleCharacter)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem isAddFundamentalDomain_adelic_vectors : IsAddFundamentalDomain (rationalVectorLattice E n) (RankinSelbergTheory.AdelicVectorFundamentalDomain E (Fin n)) (RankinSelbergTheory.μV E (Fin n)) :=
  .mk' RankinSelbergTheory.measurableSet_DV.nullMeasurableSet fun x => by
    obtain ⟨ξ, h1, h2⟩ := RankinSelbergTheory.existsUnique_add_mem_DV (K := E) (ι := Fin n) x
    refine ⟨⟨RankinSelbergTheory.rv ξ, ξ, rfl⟩, h1, ?_⟩
    rintro ⟨_, η, rfl⟩ h
    exact Subtype.ext (congrArg RankinSelbergTheory.rv (h2 η h))
theorem haar_prob {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [CompactSpace H] : ∃ κ : Measure H, κ.IsHaarMeasure ∧ IsProbabilityMeasure κ := by
  let K₀ : TopologicalSpace.PositiveCompacts H := ⊤
  refine ⟨Measure.haarMeasure K₀, inferInstance, ⟨?_⟩⟩
  have := Measure.haarMeasure_self (K₀ := K₀)
  simpa [K₀] using this
theorem exκ (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) : ∃ κ : Measure (AdelicMaximalCompactH E n), κ.IsHaarMeasure ∧ IsProbabilityMeasure κ := by
  have : CompactSpace (AdelicMaximalCompactH E n) := isCompact_iff_compactSpace.1 hK
  exact haar_prob
theorem exQ (base : Base) (hU : Unr E) (hn : 1 ≤ n) : ∃ νU FU, IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU := by
  have hm := base.2.2.2.1 E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU
  have e : SiegelUnipotentRadical n (AdeleRingProduct E) = unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) ((unitaryDatumH E n).maximalParabolicCocharacter₂ n) := by rw [unitaryDatumH_wQ (E := E) n n le_rfl]
  rw [e]
  exact (hm.2.2.2.2 _ (SiegelEisensteinContinuation.unitaryDatumH_parabolicWeight_neg le_rfl) (SiegelEisensteinContinuation.unitaryDatumH_parabolicWeight_mono n)).1
variable {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
theorem fin_pair (base : Base) (hU : Unr E) (hst : SiegelHeightProperties E n) (hpl : PlaceDecomposition ψ n) (hsm : SmoothedVectorProperties ψ m) {σ : Rep E n} {φ : AdelicOddUnitary E n → ℂ}
    (hσ : IsCusp m σ) (hφ : SmV m σ φ) {f : AdelicUnitaryNN E n → ℂ} {B : ℝ} (hBd : ∀ x, ‖f x‖ ≤ B * hH x ^ ((n : ℝ) / 2)) {s : ℂ}
    (hsn : (n : ℝ) / 2 < s.re) {μ : Measure (AdelicUnitaryNN E n)} (hμ : μ.IsHaarMeasure) {D : Set (AdelicUnitaryNN E n)} (hD : IsSubgroupFundamentalDomain (ΓH E n) D μ) :
    ∫⁻ h in D, ∑' q : RationalSiegelCosets E n, ‖φ (emb (q.out.1 * h)) * fl s f (q.out.1 * h)‖ₑ ∂μ ≠ ⊤ := by
  have hx : (n : ℝ) < s.re + n / 2 := by linarith
  obtain ⟨K₀, hK₀⟩ := sum_bd base hU hst hpl hsm hσ hφ hx
  have fin : μ D < ⊤ := ((base.2.2.2.1 E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU).2.2.2.1 μ hμ).2.2 D hD
  have hΓ : ∀ γ : ΓH E n, emb γ.1 ∈ ΓG E n := fun γ => by rw [hpl.2.2.2.2.2.2.2.2.2.2.1]; exact emb_ΓU γ.2
  have bd : ∀ h, ∑' q : RationalSiegelCosets E n, ‖φ (emb (q.out.1 * h)) * fl s f (q.out.1 * h)‖ₑ ≤ ENNReal.ofReal (|B| * K₀) := fun h => by
    have sm := summable_hH_rpow hst hx h
    have e : ∀ q : RationalSiegelCosets E n, ‖φ (emb (q.out.1 * h)) * fl s f (q.out.1 * h)‖ₑ ≤
        ENNReal.ofReal (|B| * ‖φ (emb h)‖ * hH (q.out.1 * h) ^ (s.re + n / 2)) := fun q => by
      rw [← ofReal_norm, norm_mul, map_mul, cusp_inv hσ hφ.1 (hΓ q.out)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ ‖φ (emb h)‖ * (|B| * hH (q.out.1 * h) ^ (s.re + n / 2)) :=
            mul_le_mul_of_nonneg_left (norm_fl_le_mul_hH_rpow hst hBd s _) (norm_nonneg _)
        _ = _ := by ring
    refine (ENNReal.tsum_le_tsum e).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg (by positivity) (Real.rpow_nonneg (hst.2.1 _).le _)) (sm.mul_left _),
      tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK₀ h) (abs_nonneg _)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono bd)
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin.ne
set_option maxHeartbeats 2000000 in
theorem unfoldingToUnipotent_of_fourier_of_measures (hA : SiegelSectionAdmissibility) (hB : TBasic) (hL : SiegelLeviProperty) (base : Base) (hU : Unr E) (hn : 1 ≤ n) (hpl : PlaceDecomposition ψ n) (hsm : SmoothedVectorProperties ψ m)
    (hst : SiegelHeightProperties E n) (four : StFour ψ m) (mn : StMeasN' E n) (mh : StMeasH E n) : UnfoldingToUnipotent ψ m := by
  intro μ D DN hμ hD hDN
  have hn0 : 0 < n := hn
  have : NeZero n := ⟨hn0.ne'⟩
  have hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) := (base.1 E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU).1
  have me : StMeas (unitaryDatumG E n) := base.2.2.2.1 E (OddUnitaryIndex n) _ (unitaryDatumG E n) hU
  obtain ⟨νU, FU, q⟩ := exQ (E := E) (n := n) base hU hn
  have hF := isAddFundamentalDomain_adelic_vectors (E := E) (n := n)
  have h1 : RankinSelbergTheory.μV E (Fin n) (RankinSelbergTheory.AdelicVectorFundamentalDomain E (Fin n)) = 1 := RankinSelbergTheory.measure_DV_eq_one
  obtain ⟨κ, κ1, κ2⟩ := exκ hK
  let μL : Measure (LA E n) := Measure.haar
  obtain ⟨DGL, hDG⟩ := RankinSelbergTheory.L2.exists_FD (K := E) (n := n) n μL
  obtain ⟨DP, hDP⟩ := RankinSelbergTheory.L2.exists_FD (K := E) (n := n) (n - 1) μL
  obtain ⟨DNn, hDN'⟩ := RankinSelbergTheory.L2.exists_FD (K := E) (n := n) 0 μL
  obtain ⟨c, c0, M1, M2⟩ := mh μ D DN hμ hD hDN μL νU FU κ inferInstance q κ1 κ2
  obtain ⟨x₀, hx₀⟩ := core (χ := (ψ.χ)⁻¹) (RankinSelbergTheory.C2.ps_inv ψ.ps) hn0 hDG hDP hDN'
  refine ⟨max ((n : ℝ) / 2) (x₀ + (n : ℝ) / 2), fun σ φ π du f hσ hφ cen hsec s hs => ?_⟩
  have hsn : (n : ℝ) / 2 < s.re := (le_max_left _ _).trans_lt hs
  have hz : x₀ < (s - (n : ℂ) / 2).re := by
    have := (le_max_right _ _).trans_lt hs
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re]
    linarith
  have hb := UnfoldingPlaceByPlace.sec_bd' hst hK cen du f hsec
  obtain ⟨μ₂, D₂, hCR⟩ := sec_D hA hB hL base hU hn hst cen hsec
  obtain ⟨L, CA, CB, L0, CA0, CB0, hdat⟩ := dat_ex base hU hpl hsm hn0 four hσ hφ q hF h1 hK hst hsec cen hb
    (fun x => (hCR x).1) (fun x => (hCR x).2)
  obtain ⟨Mb, Mt, hM⟩ := hx₀ L CA CB L0 CA0 CB0 _ hz
  obtain ⟨B, hBd⟩ := hb
  obtain ⟨-, aut, gr⟩ := eis_props base hU hst hsec hBd hsn
  refine ⟨⟨aut, gr⟩, ?_⟩
  have φc := cusp_cont hσ hφ.1
  have φi : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g := fun γ h g => cusp_inv hσ hφ.1 h g
  have hΓ : ∀ γ : ΓH E n, emb γ.1 ∈ ΓG E n := fun γ => by rw [hpl.2.2.2.2.2.2.2.2.2.2.1]; exact emb_ΓU γ.2
  set G : AdelicUnitaryNN E n → ℂ := fun h => φ (emb h) * fl s f h with hG
  have mG : Measurable G := ((φc.comp emb_cont).mul (continuous_fl₃ hst hsec s)).measurable
  have iG : ∀ p ∈ PΓ E n, ∀ h, G (p.1 * h) = G h := fun p hp h => by
    simp only [hG]; rw [map_mul, φi _ (hΓ p), fl_rational_parabolic_mul hst hsec s hp]
  have mG' : Measurable (UnfoldedIntegrand ψ m φ f s) :=
    (((ZetaIntegralNonvanishing₂.W_cont φc).comp emb_cont).mul (((Complex.continuous_ofReal.comp hst.1).cpow continuous_const fun g =>
      Complex.ofReal_mem_slitPlane.2 (hst.2.1 g)).mul (ZetaIntegralNonvanishing₂.continuous_sectionWhittakerValue hsec.1))).measurable
  have iG' : ∀ p ∈ ΓH E n ⊓ EvenUnitaryBorelRadical n (AdeleRingProduct E), ∀ h, UnfoldedIntegrand ψ m φ f s (p * h) = UnfoldedIntegrand ψ m φ f s h :=
    fun p hp h => Gw_unipotent_mul me hst hsec φi s hp.2 h
  obtain ⟨-, e1⟩ := (M1 DGL hDG) G mG iG
  obtain ⟨l2, e2⟩ := (M2 DNn hDN') _ mG' iG'
  have hfin := fin_pair base hU hst hpl hsm hσ hφ hBd hsn hμ hD
  have e1 := e1 hfin
  have pt := fun (a : LA E n) (k : AdelicMaximalCompactH E n) (e : SiegelUnipotentRadical n (AdeleRingProduct E)) => Gw_levi_mul_compact_eq (ψ := ψ) (m := m) me hst hsec mn φc φi q hF h1 s a k.2 e
  have hk : ∀ k : AdelicMaximalCompactH E n, ∫ a in DGL, ∫ e in FU, G (e.1 * mA a * k.1) * ((adL a ^ (-(n : ℝ)) : ℝ) : ℂ) ∂νU ∂μL =
      ∫ a in DNn, ∫ e in FU, UnfoldedIntegrand ψ m φ f s (e.1 * mA a * k.1) * ((adL a ^ (-(n : ℝ)) : ℝ) : ℂ) ∂νU ∂μL := fun k => by
    simp only [hG, pt]
    simp only [in1 hst hsec s _ k.2]
    rw [(hM _ _ _ (hdat k.1 k.2)).2]
    refine integral_congr_ae (.of_forall fun a => ?_)
    simp [setIntegral_const, Measure.real, q.2.2.1]
  have l3 : ∫⁻ h in DN, ‖UnfoldedIntegrand ψ m φ f s h‖ₑ ∂μ ≠ ⊤ := by
    rw [l2]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top Mt ?_)
    have key : ∀ k : AdelicMaximalCompactH E n, ∫⁻ a in DNn, ∫⁻ e in FU, ‖UnfoldedIntegrand ψ m φ f s (e.1 * mA a * k.1)‖ₑ *
        ENNReal.ofReal (adL a ^ (-(n : ℝ))) ∂νU ∂μL ≤ Mb := fun k => by
      refine le_trans (le_of_eq ?_) (hM _ _ _ (hdat k.1 k.2)).1
      refine lintegral_congr fun a => ?_
      have : ∀ e : SiegelUnipotentRadical n (AdeleRingProduct E), ‖UnfoldedIntegrand ψ m φ f s (e.1 * mA a * k.1)‖ₑ * ENNReal.ofReal (adL a ^ (-(n : ℝ))) =
          ‖RankinSelbergTheory.PartialWhittakerCoefficient (ψ.χ)⁻¹ 1 (fun a => cfX ψ.χ (RankinSelbergTheory.AdelicVectorFundamentalDomain E (Fin n)) (unipotentAverage νU FU φ) (SymplecticTransfer.eA n E) (emb (mA a * k.1))) a *
            RankinSelbergTheory.PartialWhittakerCoefficient ((ψ.χ)⁻¹)⁻¹ 1 (NormalisedLeviRestriction f k.1) a * (RankinSelbergTheory.ad a : ℂ) ^ (s - (n : ℂ) / 2)‖ₑ := fun e => by
        rw [← pt a k e, enorm_mul, ← ofReal_norm (Complex.ofReal _), Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (Hh.leviAbsDet_pos a).le _)]
      simp only [this]
      rw [lintegral_const, Measure.restrict_apply_univ, q.2.2.1, mul_one]
    calc _ ≤ ∫⁻ _ : AdelicMaximalCompactH E n, Mb ∂κ := lintegral_mono key
      _ = Mb := by simp
  have iW : IntegrableOn (UnfoldedIntegrand ψ m φ f s) DN μ := ⟨mG'.aestronglyMeasurable, l3.lt_top⟩
  refine ⟨iW, ?_⟩
  have e0 : ∀ h, φ (emb h) * eis (fl s f) h = ∑' q : RationalSiegelCosets E n, G (q.out.1 * h) := fun h => by
    rw [eis, ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    simp only [hG]; rw [map_mul, φi _ (hΓ q.out)]
  have e3 : pairII μ D φ (eis (fl s f)) = ∫ h in D, ∑' q : RationalSiegelCosets E n, G (q.out.1 * h) ∂μ := by
    rw [pairII]; simp only [e0]
  rw [e3, e1]
  refine Eq.trans ?_ (e2 iW).symm
  congr 1
  exact integral_congr_ae (.of_forall hk)
end UnitaryWhittaker.UnfoldingIntegrals
namespace UnitaryWhittaker
theorem allEntireAndUnfolding_of_levi_fourier_measure (hA : SiegelSectionAdmissibility) (hB : TBasic) (hL : SiegelLeviProperty) (hF : UnitaryUnfolding.UnipotentFourierExpansionAll) (hM : UnfoldingIntegrals.TMeasN') : AllEntireAndUnfolding :=
  fun base E _ _ _ n ψ m hU hn hpl hsm hst => ⟨UnitaryUnfolding.stEnt base hU hpl hsm,
    UnfoldingIntegrals.unfoldingToUnipotent_of_fourier_of_measures hA hB hL base hU hn hpl hsm hst (hF base E n ψ m hU hn hpl hsm (allSmoothedVectorOfApproximation_holds base E n ψ m hU hn hpl))
      (hM base E n hU hn) (UnitaryUnfolding.tMeasH base E n hU hn hst)⟩
end UnitaryWhittaker
end
end
