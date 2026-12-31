import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaCoordinates
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.ProductTestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.HeightBound
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
section
open Matrix MeasureTheory NumberField
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ GA)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.Lr (gM dk)
open ArchimedeanWhittakerTheory.GodementSections (μG dt)
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E
namespace RowColumnOrbits
def aL (𝕜 : Type) [RCLike 𝕜] (n M : ℕ) (g : GL (Fin n) 𝕜) : ℝ :=
  ((1 + ‖(fun a b => g.val a b : Fin n → Fin n → 𝕜)‖) ^ M)⁻¹ * ‖g.val.det‖ ^ (dk 𝕜 * n)
theorem zero_le_aL_weight (𝕜 : Type) [RCLike 𝕜] (n M : ℕ) (g : GL (Fin n) 𝕜) : 0 ≤ aL 𝕜 n M g := by unfold aL; positivity
instance lgG (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : SimpleTraceFormula.LG (LocalHarmonicAnalysis.Lr.G 𝕜 n) := by constructor
theorem uhG (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : SimpleTraceFormula.IsTwoSidedHaarMeasure (μG 𝕜 n) := by
  obtain ⟨-, -, -, h1, h2, -⟩ := ArchimedeanWhittakerTheory.GodementSections.iwasawaMeasureFormula_holds 𝕜 n
  have : (μG 𝕜 n).IsHaarMeasure := by unfold μG; infer_instance
  constructor
theorem integrable_aL_weight (𝕜 : Type) [RCLike 𝕜] (n M : ℕ) (hM : Module.finrank ℝ (Fin n → Fin n → 𝕜) < M) : Integrable (aL 𝕜 n M) (μG 𝕜 n) := by
  obtain ⟨-, -, ⟨c, c0, c1, h⟩, -⟩ := ArchimedeanWhittakerTheory.GodementSections.iwasawaMeasureFormula_holds 𝕜 n
  have hi := integrable_one_add_norm (μ := (volume : Measure (Fin n → Fin n → 𝕜))) (r := M) (by exact_mod_cast hM)
  have cf : Continuous fun x : Fin n → Fin n → 𝕜 => ((1 + ‖x‖) ^ M)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => by have := norm_nonneg x; positivity
  have e0 : (fun x : Fin n → Fin n → 𝕜 => (1 + ‖x‖) ^ (-(M : ℝ))) = fun x => ((1 + ‖x‖) ^ M)⁻¹ := by
    funext x; rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [e0] at hi
  have := h (fun x => ENNReal.ofReal (((1 + ‖x‖) ^ M)⁻¹)) (ENNReal.measurable_ofReal.comp cf.measurable)
  have cg : Continuous (aL 𝕜 n M) := by
    have c1 : Continuous fun g : GL (Fin n) 𝕜 => g.val := Units.continuous_val
    have c2 : Continuous fun g : GL (Fin n) 𝕜 => (fun a b => g.val a b : Fin n → Fin n → 𝕜) :=
      continuous_pi fun a => continuous_pi fun b => (continuous_apply_apply a b).comp c1
    refine (cf.comp c2).mul ?_
    exact (c1.matrix_det.norm).pow _
  refine ⟨cg.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (zero_le_aL_weight 𝕜 n M))]
  have e1 : ∀ g, ENNReal.ofReal (aL 𝕜 n M g) = ENNReal.ofReal (((1 + ‖(fun a b => g.val a b : Fin n → Fin n → 𝕜)‖) ^ M)⁻¹) *
      ENNReal.ofReal (‖dt g‖ ^ (dk 𝕜 * n)) := fun g => by
    rw [aL, ENNReal.ofReal_mul (by positivity)]; rfl
  simp only [e1]
  refine lt_of_eq_of_lt this (ENNReal.mul_lt_top c1.lt_top hi.lintegral_lt_top)
section glob
variable (K : Type) [Field K] [NumberField K] (n M : ℕ)
def ArchimedeanWeight (x : ArchimedeanGL₃ K n) : ℝ := (∏ w, aL ℝ n M (x.1 w)) * ∏ w, aL ℂ n M (x.2 w)
def IntegralGLIndicator (z : GF K n) : ℝ := Set.indicator (AutomorphicRepresentationsGL.Loc.Kf K (Fin n) : Set (GF K n)) 1 z
theorem zero_le_Aw (x : ArchimedeanGL₃ K n) : 0 ≤ ArchimedeanWeight K n M x :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => zero_le_aL_weight _ _ _ _) (Finset.prod_nonneg fun _ _ => zero_le_aL_weight _ _ _ _)
theorem zero_le_Ki (z : GF K n) : 0 ≤ IntegralGLIndicator K n z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
instance lgPi (𝕜 : Type) [RCLike 𝕜] (W : Type) [Fintype W] : SimpleTraceFormula.LG (W → LocalHarmonicAnalysis.Lr.G 𝕜 n) := by constructor
theorem unimodularHaar_pi (𝕜 : Type) [RCLike 𝕜] (W : Type) [Fintype W] : SimpleTraceFormula.IsTwoSidedHaarMeasure (Measure.pi fun _ : W => μG 𝕜 n) := by
  have := uhG 𝕜 n
  constructor
omit [Field K] [NumberField K] in
theorem int_of {H A B : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] [Group A] [TopologicalSpace A]
    [MeasurableSpace A] [SimpleTraceFormula.LG A] [Group B] [TopologicalSpace B] [MeasurableSpace B] [SimpleTraceFormula.LG B] (e : H ≃ₜ* A × B) (μ : Measure H)
    (ν : Measure (A × B)) (hm : μ.map e = ν) {f : A × B → ℝ} (hf : Integrable f ν) : Integrable (fun x => f (e x)) μ := by
  have mp : MeasurePreserving (SimpleTraceFormula.TensorTestFunction.me e) μ ν := ⟨(SimpleTraceFormula.TensorTestFunction.me e).measurable, hm⟩
  exact mp.integrable_comp_of_integrable hf
theorem I0 (hR : Module.finrank ℝ (Fin n → Fin n → ℝ) < M) (hC : Module.finrank ℝ (Fin n → Fin n → ℂ) < M)
    (μ : Measure (G K n)) (hμ : μ.IsHaarMeasure) : ∫⁻ y, ENNReal.ofReal (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n y.2) ∂μ < ⊤ := by
  have sf := SimpleTraceFormula.soft K n
  letI : MeasurableSpace (GF K n) := borel _
  haveI : SimpleTraceFormula.LG (G K n) := sf.lgA
  haveI : SimpleTraceFormula.LG (ArchimedeanGL₃ K n) := sf.lgI
  haveI : SimpleTraceFormula.LG (GF K n) := sf.lgF
  haveI : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := sf.uhA μ hμ
  let m₁ : Measure (RP K → LocalHarmonicAnalysis.Lr.G ℝ n) := Measure.pi fun _ => μG ℝ n
  let m₂ : Measure (CP K → LocalHarmonicAnalysis.Lr.G ℂ n) := Measure.pi fun _ => μG ℂ n
  haveI : SimpleTraceFormula.IsTwoSidedHaarMeasure m₁ := unimodularHaar_pi n ℝ _
  haveI : SimpleTraceFormula.IsTwoSidedHaarMeasure m₂ := unimodularHaar_pi n ℂ _
  let m : Measure (ArchimedeanGL₃ K n) := Measure.haar
  let m' : Measure (GF K n) := Measure.haar
  haveI : SimpleTraceFormula.IsTwoSidedHaarMeasure m := sf.uhI m inferInstance
  haveI : SimpleTraceFormula.IsTwoSidedHaarMeasure m' := sf.uhF m' inferInstance
  let e0 : G K n ≃ₜ* ArchimedeanGL₃ K n × GF K n := ContinuousMulEquiv.refl _
  let e1 : ArchimedeanGL₃ K n ≃ₜ* (RP K → LocalHarmonicAnalysis.Lr.G ℝ n) × (CP K → LocalHarmonicAnalysis.Lr.G ℂ n) := ContinuousMulEquiv.refl _
  obtain ⟨c, c0, hc⟩ := SimpleTraceFormula.TensorTestFunction.ex_prod e0 μ m m'
  obtain ⟨d, d0, hd⟩ := SimpleTraceFormula.TensorTestFunction.ex_prod e1 m m₁ m₂
  have i1 : Integrable (fun b : RP K → LocalHarmonicAnalysis.Lr.G ℝ n => ∏ w, aL ℝ n M (b w)) m₁ := Integrable.fintype_prod_dep fun _ => integrable_aL_weight ℝ n M hR
  have i2 : Integrable (fun b : CP K → LocalHarmonicAnalysis.Lr.G ℂ n => ∏ w, aL ℂ n M (b w)) m₂ := Integrable.fintype_prod_dep fun _ => integrable_aL_weight ℂ n M hC
  have i3 := i1.mul_prod (i2.smul_measure (c := (d : ℝ≥0∞)) ENNReal.coe_ne_top)
  have i4 : Integrable (ArchimedeanWeight K n M) m := int_of e1 m _ hd i3
  have cK : IsCompact (AutomorphicRepresentationsGL.Loc.Kf K (Fin n) : Set (GF K n)) := AutomorphicRepresentationsGL.Loc.Kf_compact
  have i5 : Integrable (IntegralGLIndicator K n) (c • m') := by
    refine (integrable_indicator_iff cK.isClosed.measurableSet).2 ?_
    show IntegrableOn (fun _ => (1 : ℝ)) _ _
    exact integrableOn_const (C := (1 : ℝ)) (by
      rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (cK.measure_lt_top (μ := m')).ne) (by simp)
  have sfm : ∀ {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (ν : Measure H) [SimpleTraceFormula.IsTwoSidedHaarMeasure ν] (a : ℝ≥0),
      SFinite (a • ν) := by intro H _ _ _ _ ν _ a; infer_instance
  haveI : SFinite (c • m') := sfm m' c
  have i6 := i4.mul_prod i5
  have i7 : Integrable (fun y : G K n => ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n y.2) μ := int_of e0 μ _ hc i6
  exact i7.lintegral_lt_top
end glob
end RowColumnOrbits
end CyclicBaseChange.E
end
end
section
open Matrix MeasureTheory NumberField
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ GA reE coE)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.Lr (gM dk)
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E
namespace RowColumnOrbits
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def AbsFieldNorm (δ : K) : ℝ := |((Algebra.norm ℚ δ : ℚ) : ℝ)|
theorem absFieldNorm_nonneg (δ : K) : 0 ≤ AbsFieldNorm δ := abs_nonneg _
theorem nrm_eq (δ : K) (n : ℕ) : (∏ w : RP K, ‖reE w δ‖ ^ (dk ℝ * n)) * ∏ w : CP K, ‖coE w δ‖ ^ (dk ℂ * n) = AbsFieldNorm δ ^ n := by
  have h := InfinitePlace.prod_eq_abs_norm δ
  rw [AutomorphicRepresentationsGL.prod_inf] at h
  have r1 : ∀ w : RP K, w.1 δ ^ w.1.mult = ‖reE w δ‖ := fun w => by
    rw [InfinitePlace.mult_isReal w, pow_one, Real.norm_eq_abs, AutomorphicRepresentationsGL.abs_realEmbedding_eq_place]
  have c1 : ∀ w : CP K, w.1 δ ^ w.1.mult = ‖coE w δ‖ ^ 2 := fun w => by
    rw [InfinitePlace.mult_isComplex w, AutomorphicRepresentationsGL.norm_complexEmbedding_eq_place]
  simp only [r1, c1] at h
  have d1 : dk ℝ = 1 := Module.finrank_self ℝ
  have d2 : dk ℂ = 2 := Complex.finrank_real_complex
  simp only [d1, d2, pow_mul, one_mul]
  rw [Finset.prod_pow, Finset.prod_pow, ← mul_pow, AbsFieldNorm]
  rw [h]
  simp [Rat.cast_abs]
theorem absFieldNorm_natCast_mul (a : ℕ) (δ : K) : AbsFieldNorm ((a : K) * δ) = (a : ℝ) ^ Module.finrank ℚ K * AbsFieldNorm δ := by
  have : (a : K) = algebraMap ℚ K a := by simp
  rw [AbsFieldNorm, AbsFieldNorm, map_mul, this, Algebra.norm_algebraMap]
  simp [abs_mul, abs_pow]
theorem rk : Module.finrank ℚ K = Fintype.card (RP K) + 2 * Fintype.card (CP K) :=
  by
  have := InfinitePlace.card_add_two_mul_card_eq_rank K
  simp only [InfinitePlace.nrRealPlaces, InfinitePlace.nrComplexPlaces, Nat.card_eq_fintype_card] at this
  rw [← this]
  congr!
theorem absFieldNorm_le_pow_finrank (δ : K) {b : ℝ} (hb : 0 ≤ b) (h1 : ∀ w, ‖reE w δ‖ ≤ b) (h2 : ∀ w, ‖coE w δ‖ ≤ b) : AbsFieldNorm δ ≤ b ^ Module.finrank ℚ K := by
  have := nrm_eq δ 1
  have d1 : dk ℝ = 1 := Module.finrank_self ℝ
  have d2 : dk ℂ = 2 := Complex.finrank_real_complex
  rw [pow_one] at this
  rw [← this, rk, pow_add, pow_mul]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  · calc _ ≤ ∏ w : RP K, b := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => by simpa [d1] using h1 w
      _ = _ := by simp
  · calc _ ≤ ∏ w : CP K, b ^ 2 := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => by
          simpa [d2] using pow_le_pow_left₀ (norm_nonneg _) (h2 w) 2
      _ = _ := by simp
theorem ex_d (o : 𝓞 K) (ho : o ≠ 0) : ∃ (d : ℕ) (t : 𝓞 K), 0 < d ∧ (d : 𝓞 K) = t * o ∧ (d : ℝ) = AbsFieldNorm (o : K) := by
  have h1 := Ideal.absNorm_mem (Ideal.span {o})
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h1
  have h2 : Ideal.absNorm (Ideal.span {o}) = (Algebra.norm ℤ o).natAbs := Ideal.absNorm_span_singleton o
  refine ⟨_, t, ?_, ht.symm, ?_⟩
  · rw [h2]; exact Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 ho)
  · rw [h2, AbsFieldNorm, ← Algebra.coe_norm_int]
    simp
theorem le_aL_weight_of_entry_bound (𝕜 : Type) [RCLike 𝕜] (n M : ℕ) (g : GL (Fin n) 𝕜) {b t : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ t) (h1 : ∀ i j, ‖g.val i j‖ ≤ b)
    (h2 : t ≤ ‖g.val.det‖ * b) : ((2 * b) ^ (M + dk 𝕜 * n))⁻¹ * t ^ (dk 𝕜 * n) ≤ aL 𝕜 n M g := by
  have b0 : 0 < b := by linarith
  have h3 : ‖(fun a c => g.val a c : Fin n → Fin n → 𝕜)‖ ≤ b :=
    (pi_norm_le_iff_of_nonneg b0.le).2 fun a => (pi_norm_le_iff_of_nonneg b0.le).2 fun c => h1 a c
  have h4 : ((2 * b) ^ M)⁻¹ ≤ ((1 + ‖(fun a c => g.val a c : Fin n → Fin n → 𝕜)‖) ^ M)⁻¹ := by
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have h5 : ((2 * b) ^ (dk 𝕜 * n))⁻¹ * t ^ (dk 𝕜 * n) ≤ ‖g.val.det‖ ^ (dk 𝕜 * n) := by
    rw [← inv_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_mul_le_iff₀ (by positivity)]
    have := norm_nonneg g.val.det
    nlinarith
  rw [pow_add, mul_inv, mul_assoc, aL]
  exact mul_le_mul h4 h5 (by positivity) (by positivity)
theorem le_Aw_of_entry_bound (K : Type) [Field K] [NumberField K] (n M : ℕ) : ∃ W : ℕ, ∀ (x : ArchimedeanGL₃ K n) (b : ℝ) (δ : K), 1 ≤ b →
    (∀ w i j, ‖(x.1 w).val i j‖ ≤ b) → (∀ w i j, ‖(x.2 w).val i j‖ ≤ b) →
    (∀ w, ‖reE w δ‖ ≤ ‖(x.1 w).val.det‖ * b) → (∀ w, ‖coE w δ‖ ≤ ‖(x.2 w).val.det‖ * b) →
    ((2 * b) ^ W)⁻¹ * AbsFieldNorm δ ^ n ≤ ArchimedeanWeight K n M x := by
  refine ⟨(M + dk ℝ * n) * Fintype.card (RP K) + (M + dk ℂ * n) * Fintype.card (CP K), fun x b δ hb h1 h2 h3 h4 => ?_⟩
  have b0 : 0 < b := by linarith
  have p1 : ((2 * b) ^ ((M + dk ℝ * n) * Fintype.card (RP K)))⁻¹ * ∏ w : RP K, ‖reE w δ‖ ^ (dk ℝ * n) ≤ ∏ w, aL ℝ n M (x.1 w) := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (fun w _ => by positivity) fun w _ => le_aL_weight_of_entry_bound ℝ n M (x.1 w) hb (norm_nonneg (reE w δ)) (h1 w) (h3 w)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← inv_pow, ← pow_mul] at this
    rwa [inv_pow] at this
  have p2 : ((2 * b) ^ ((M + dk ℂ * n) * Fintype.card (CP K)))⁻¹ * ∏ w : CP K, ‖coE w δ‖ ^ (dk ℂ * n) ≤ ∏ w, aL ℂ n M (x.2 w) := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (fun w _ => by positivity) fun w _ => le_aL_weight_of_entry_bound ℂ n M (x.2 w) hb (norm_nonneg (coE w δ)) (h2 w) (h4 w)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← inv_pow, ← pow_mul] at this
    rwa [inv_pow] at this
  rw [← nrm_eq, pow_add, mul_inv]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul p1 p2 (by positivity) (Finset.prod_nonneg fun _ _ => zero_le_aL_weight _ _ _ _))
theorem arith {s c b A S0 N d ar : ℝ} {e W k r ρ m : ℕ} (hs : 1 ≤ s) (hc : 1 ≤ c) (hb : b = c * s ^ e)
    (hA : ((2 * b) ^ W)⁻¹ * N ^ m ≤ A) (hS1 : 1 ≤ S0) (hS : S0 ≤ 2 * b) (hd1 : 1 ≤ d) (hdb : d ≤ ar * (2 * b) ^ r) (hdN : d = ar * N)
    (har : 1 ≤ ar) (hN : 0 ≤ N) :
    (s ^ (e * (W + (k + r * ρ))))⁻¹ ≤ (2 * c) ^ (W + (k + r * ρ)) * ar ^ m * ar ^ ρ * A * (S0 ^ k)⁻¹ * (d ^ ρ)⁻¹ := by
  have s0 : 0 < s := by linarith
  have c0 : 0 < c := by linarith
  set T := 2 * b with hT
  have T0 : 0 < T := by rw [hT, hb]; positivity
  have e1 : (s ^ (e * (W + (k + r * ρ))))⁻¹ = (2 * c) ^ (W + (k + r * ρ)) * ((T ^ W)⁻¹ * (T ^ (k + r * ρ))⁻¹) := by
    have : T ^ (W + (k + r * ρ)) = (2 * c) ^ (W + (k + r * ρ)) * s ^ (e * (W + (k + r * ρ))) := by
      rw [hT, hb, ← mul_assoc, mul_pow _ (s ^ e), ← pow_mul]
    rw [← mul_inv, ← pow_add, this, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have x1 : (T ^ W)⁻¹ ≤ ar ^ m * A := by
    have : (1 : ℝ) ≤ (ar * N) ^ m := one_le_pow₀ (hdN ▸ hd1)
    calc (T ^ W)⁻¹ ≤ (T ^ W)⁻¹ * (ar * N) ^ m := le_mul_of_one_le_right (by positivity) this
      _ = ar ^ m * ((T ^ W)⁻¹ * N ^ m) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  have x2 : (T ^ (k + r * ρ))⁻¹ ≤ ar ^ ρ * ((S0 ^ k)⁻¹ * (d ^ ρ)⁻¹) := by
    have S0' : 0 < S0 := by linarith
    have d0 : 0 < d := by linarith
    have a0 : 0 < ar := by linarith
    have y : S0 ^ k * d ^ ρ ≤ ar ^ ρ * T ^ (k + r * ρ) := by
      have y1 : S0 ^ k ≤ T ^ k := pow_le_pow_left₀ S0'.le hS _
      have y2 : d ^ ρ ≤ (ar * T ^ r) ^ ρ := pow_le_pow_left₀ d0.le hdb _
      calc _ ≤ T ^ k * (ar * T ^ r) ^ ρ := mul_le_mul y1 y2 (by positivity) (by positivity)
        _ = _ := by ring
    rw [← mul_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact y
  rw [e1]
  calc _ ≤ (2 * c) ^ (W + (k + r * ρ)) * ((ar ^ m * A) * (ar ^ ρ * ((S0 ^ k)⁻¹ * (d ^ ρ)⁻¹))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul x1 x2 (by positivity) ?_) (by positivity)
        exact le_trans (by positivity) x1
    _ = _ := by ring
end RowColumnOrbits
end CyclicBaseChange.E
end
end
section
open Matrix MeasureTheory NumberField
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ GA reE coE IntegralFiniteAdeles₃ rationalToAdelicGL₄)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG eR eC)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.Lr (gM dk)
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E
namespace RowColumnOrbits
section g
variable {A : Type} [CommRing A] {j : ℕ}
theorem norm_row (p : X A j) (u y : GL (Fin j) A) (hu : u.val = CyclicRowMatrix₂ p) : CyclicRowMatrix₂ (act (u⁻¹ * y) p) = y.val := by
  rw [rowMatrix_act, Units.val_mul, ← Matrix.mul_assoc, ← hu, val_inv, Matrix.one_mul]
theorem determinantInvariants_mul_act (x : GL (Fin j) A) (p : X A j) : D1 (act x p) * D2 (act x p) = D1 p * D2 p := by
  rw [D1_eq, D2_eq, rowMatrix_act, Cm_act, det_mul, det_mul, D1_eq, D2_eq]
  have : x.val.det * (x⁻¹).val.det = 1 := by rw [← det_mul, val_inv, det_one]
  linear_combination (CyclicRowMatrix₂ p).det * (CyclicColumnMatrix p).det * this
end g
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def qy (p : X K n) (hp : Reg p) (y : G K n) : X (AdeleRingProduct K) n := act (jG ((rationalToAdelicGL₄ K _ (RowMatrixUnit p hp.1))⁻¹ * y)) (toA p)
theorem toA_eq (p : X K n) : toA p = pm (φK K) p := rfl
theorem Rm_qy_eq_jG (p : X K n) (hp : Reg p) (y : G K n) : CyclicRowMatrix₂ (qy p hp y) = (jG y).val := by
  rw [qy, map_mul, map_inv]
  refine norm_row _ _ _ ?_
  rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, toA_eq, Rm_pm_eq_mapMatrix]
  rfl
theorem determinantInvariants_mul_eq_algebraMap (p : X K n) (hp : Reg p) (y : G K n) : D1 (qy p hp y) * D2 (qy p hp y) = φK K (D1 p * D2 p) := by
  rw [qy, determinantInvariants_mul_act, toA_eq, D1_ringHomMap, D2_ringHomMap, map_mul]
theorem mm_qy_eq_map (p : X K n) (hp : Reg p) (y : G K n) (i : ℕ) : mm (qy p hp y) i = φK K (mm p i) := by
  rw [qy, mm_act_invariant, toA_eq, mm_pm_eq_map]
theorem fin_part {L e : ℕ} (hf : ∀ (q : X (FiniteAdeles₄ K) n), (∀ i, (L : FiniteAdeles₄ K) * q i ∈ IntegralFiniteAdeles₃ K) → ∀ i : ExpressionIndex n, (L : FiniteAdeles₄ K) ^ e * ExpressionFamily q i ∈ IntegralFiniteAdeles₃ K)
    (p : X K n) (hp : Reg p) (y : G K n) (hl : RankinSelbergTheory.Lev L (qy p hp y)) : (∀ i j, (L : FiniteAdeles₄ K) ^ e * y.2.val i j ∈ IntegralFiniteAdeles₃ K) ∧
    (∀ i j, (L : FiniteAdeles₄ K) ^ e * (algebraMap K (FiniteAdeles₄ K) (D1 p * D2 p) * (y.2⁻¹).val i j) ∈ IntegralFiniteAdeles₃ K) ∧
    ((L : FiniteAdeles₄ K) ^ e * algebraMap K (FiniteAdeles₄ K) (D1 p * D2 p) ∈ IntegralFiniteAdeles₃ K) ∧ ∀ i : Fin (2 * n), (L : FiniteAdeles₄ K) ^ e * algebraMap K (FiniteAdeles₄ K) (mm p i.val) ∈ IntegralFiniteAdeles₃ K := by
  set q := qy p hp y
  set qF := pm (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) q with hqF
  have B := hf qF fun i => hl i
  have R : CyclicRowMatrix₂ qF = y.2.val := by
    rw [hqF, Rm_pm_eq_mapMatrix, Rm_qy_eq_jG]; rfl
  have D : D1 qF * D2 qF = algebraMap K (FiniteAdeles₄ K) (D1 p * D2 p) := by
    rw [hqF, D1_ringHomMap, D2_ringHomMap, ← map_mul, determinantInvariants_mul_eq_algebraMap]; rfl
  have W : CyclicAdjugateMatrix qF = algebraMap K (FiniteAdeles₄ K) (D1 p * D2 p) • (y.2⁻¹).val := by
    have := Rm_mul_Wm_eq_smul_one qF
    rw [D, R] at this
    calc CyclicAdjugateMatrix qF = (y.2⁻¹).val * (y.2.val * CyclicAdjugateMatrix qF) := by rw [← Matrix.mul_assoc, inv_val, Matrix.one_mul]
      _ = _ := by rw [this, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨fun i j => ?_, fun i j => ?_, ?_, fun i => ?_⟩
  · have := B (Sum.inl (i, j))
    rwa [show ExpressionFamily qF (Sum.inl (i, j)) = CyclicRowMatrix₂ qF i j from rfl, R] at this
  · have := B (Sum.inr (Sum.inl (i, j)))
    rwa [show ExpressionFamily qF (Sum.inr (Sum.inl (i, j))) = CyclicAdjugateMatrix qF i j from rfl, W] at this
  · have := B (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    rwa [show ExpressionFamily qF (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) = D1 qF * D2 qF from rfl, D] at this
  · have := B (Sum.inr (Sum.inr (Sum.inl i)))
    rwa [show ExpressionFamily qF (Sum.inr (Sum.inr (Sum.inl i))) = mm qF i.val from rfl, hqF, mm_pm_eq_map, mm_qy_eq_map] at this
theorem le_re (x : ArchimedeanCompletionProduct K) (w) : ‖x.1 w‖ ≤ ‖x‖ := (norm_le_pi_norm x.1 w).trans (norm_fst_le x)
theorem le_co (x : ArchimedeanCompletionProduct K) (w) : ‖x.2 w‖ ≤ ‖x‖ := (norm_le_pi_norm x.2 w).trans (norm_snd_le x)
theorem inf_part (p : X K n) (hp : Reg p) (y : G K n) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ i : ExpressionIndex n, ‖ExpressionFamily (RankinSelbergTheory.inf (qy p hp y)) i‖ ≤ b) :
    (∀ w i j, ‖(y.1.1 w).val i j‖ ≤ b) ∧ (∀ w i j, ‖(y.1.2 w).val i j‖ ≤ b) ∧
    (∀ w, ‖reE w (D1 p * D2 p)‖ ≤ ‖(y.1.1 w).val.det‖ * b) ∧ (∀ w, ‖coE w (D1 p * D2 p)‖ ≤ ‖(y.1.2 w).val.det‖ * b) ∧
    (∀ w, ‖reE w (D1 p * D2 p)‖ ≤ b) ∧ (∀ w, ‖coE w (D1 p * D2 p)‖ ≤ b) ∧
    ‖RankinSelbergTheory.inf (RankinSelbergTheory.rv fun i : Fin (2 * n) => mm p i.val)‖ ≤ b := by
  set q := qy p hp y
  have hI : RankinSelbergTheory.inf q = pm (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) q := rfl
  set qI := RankinSelbergTheory.inf q
  have R : ∀ i j, CyclicRowMatrix₂ qI i j = (adelicMatrixHom₂ y i j).1 := fun i j => by
    rw [hI, Rm_pm_eq_mapMatrix, Rm_qy_eq_jG]; rfl
  have D : D1 qI * D2 qI = (φK K (D1 p * D2 p)).1 := by
    rw [hI, D1_ringHomMap, D2_ringHomMap, ← map_mul, determinantInvariants_mul_eq_algebraMap]; rfl
  have b1 : ∀ i j, ‖(adelicMatrixHom₂ y i j).1‖ ≤ b := fun i j => by
    have := hb (Sum.inl (i, j))
    rwa [show ExpressionFamily qI (Sum.inl (i, j)) = CyclicRowMatrix₂ qI i j from rfl, R] at this
  have b2 : ‖(φK K (D1 p * D2 p)).1‖ ≤ b := by
    have := hb (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    rwa [show ExpressionFamily qI (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) = D1 qI * D2 qI from rfl, D] at this
  have b3 : ‖D2 qI‖ ≤ b := hb (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  have dR : ∀ w, reE w (D1 p * D2 p) = (y.1.1 w).val.det * eR w (D2 q) := fun w => by
    have := congrArg (eR w) (determinantInvariants_mul_eq_algebraMap p hp y)
    rw [map_mul] at this
    rw [show (y.1.1 w).val.det = eR w (D1 q) from ?_, ← map_mul]
    · exact this.symm
    · have : D1 (pm (eR w) q) = eR w (D1 q) := D1_ringHomMap _ _
      rw [← this, D1_eq, Rm_pm_eq_mapMatrix, Rm_qy_eq_jG]; rfl
  have dC : ∀ w, coE w (D1 p * D2 p) = (y.1.2 w).val.det * eC w (D2 q) := fun w => by
    have := congrArg (eC w) (determinantInvariants_mul_eq_algebraMap p hp y)
    rw [map_mul] at this
    rw [show (y.1.2 w).val.det = eC w (D1 q) from ?_, ← map_mul]
    · exact this.symm
    · have : D1 (pm (eC w) q) = eC w (D1 q) := D1_ringHomMap _ _
      rw [← this, D1_eq, Rm_pm_eq_mapMatrix, Rm_qy_eq_jG]; rfl
  have hD : D2 qI = (D2 q).1 := by rw [hI, D2_ringHomMap]; rfl
  rw [hD] at b3
  refine ⟨fun w i j => (le_re (adelicMatrixHom₂ y i j).1 w).trans (b1 i j), fun w i j => (le_co (adelicMatrixHom₂ y i j).1 w).trans (b1 i j), fun w => ?_, fun w => ?_,
    fun w => (le_re (φK K (D1 p * D2 p)).1 w).trans b2, fun w => (le_co (φK K (D1 p * D2 p)).1 w).trans b2, ?_⟩
  · rw [dR, norm_mul]; exact mul_le_mul_of_nonneg_left ((le_re (D2 q).1 w).trans b3) (norm_nonneg _)
  · rw [dC, norm_mul]; exact mul_le_mul_of_nonneg_left ((le_co (D2 q).1 w).trans b3) (norm_nonneg _)
  · refine (pi_norm_le_iff_of_nonneg hb0).2 fun i => ?_
    have := hb (Sum.inr (Sum.inr (Sum.inl i)))
    rwa [show ExpressionFamily qI (Sum.inr (Sum.inr (Sum.inl i))) = mm qI i.val from rfl, hI, mm_pm_eq_map, mm_qy_eq_map] at this
end RowColumnOrbits
end CyclicBaseChange.E
end
end
section
open Matrix MeasureTheory NumberField
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G)
open scoped ENNReal ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E
namespace RowColumnOrbits
variable {K : Type} [Field K] [NumberField K]
instance ss0 {R : Type} [CommRing R] : Subsingleton (GL (Fin 0) R) := ⟨fun a b => Units.ext (Matrix.ext fun i => i.elim0)⟩
instance ssG : Subsingleton (G K 0) := inferInstanceAs (Subsingleton (((AutomorphicRepresentationsGL.RP K → GL (Fin 0) ℝ) × (AutomorphicRepresentationsGL.CP K → GL (Fin 0) ℂ)) × GL (Fin 0) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)))
instance ssX {A : Type} : Subsingleton (X A 0) := ⟨fun a b => funext fun i => by
  rcases i with ⟨a, -⟩ | a | a <;> exact a.elim0⟩
theorem det_fin_zero_eq_one {R : Type} [CommRing R] (M : Matrix (Fin 0) (Fin 0) R) : M.det = 1 := Matrix.det_isEmpty
theorem rationalCharValue_one (χ : AutomorphicRepresentationsGL.IdeleGroup₃ K →* ℂˣ) : rv1 χ (1 : K) = 1 := by
  rw [rv1, dif_neg one_ne_zero]
  have : Units.mk0 (1 : K) one_ne_zero = 1 := Units.ext rfl
  rw [this, map_one, map_one, Units.val_one]
theorem mu0 (C : UnitaryIdeleCharacterPair K) (x : G K 0) : C.mu x = 1 := by
  rw [Subsingleton.elim x 1, UnitaryIdeleCharacterPair.mu, AutomorphicRepresentationsGL.adelicDet_one, map_one, map_one]; simp
theorem regular_of_rank_zero (p : X K 0) : Reg p := ⟨by rw [D1, det_fin_zero_eq_one]; exact isUnit_one, by rw [D2, det_fin_zero_eq_one]; exact isUnit_one⟩
instance ssO : Subsingleton (Orb K 0) := ⟨fun a b => by
  rw [← Quotient.out_eq a, ← Quotient.out_eq b]
  congr 1
  exact Subtype.ext (Subsingleton.elim _ _)⟩
instance ssQ : Subsingleton (AuxiliarySpace₂ K 0) := ⟨fun a b => by
  rw [← Quotient.out_eq a, ← Quotient.out_eq b]
  congr 1
  exact Subsingleton.elim _ _⟩
theorem ts {α : Type} [Subsingleton α] (o : α) (f : α → ℂ) : ∑' x, f x = f o :=
  tsum_eq_single o fun b hb => (hb (Subsingleton.elim _ _)).elim
theorem sA0 (u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K 0) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u = 0 := by simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA, SymplecticTransfer.supA]
theorem orbitSide_rank_zero (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K 0)) θ (Φ : X (AdeleRingProduct K) 0 → ℂ) (pt : X (AdeleRingProduct K) 0) :
    OrbitDeterminantSum C μ θ Φ = θ 1 * (μ.real Set.univ • Φ pt) := by
  let o : Orb K 0 := Quotient.mk _ ⟨fun _ => 0, regular_of_rank_zero _⟩
  rw [OrbitDeterminantSum, ts o, det_fin_zero_eq_one, Psi, D1, D2, det_fin_zero_eq_one, det_fin_zero_eq_one, rationalCharValue_one, rationalCharValue_one, one_mul, one_mul]
  congr 1
  have : ∀ x : G K 0, Φ (act (jG x) (toA o.out.1)) * C.mu x = Φ pt := fun x => by
    rw [mu0, mul_one, Subsingleton.elim (act (jG x) (toA o.out.1)) pt]
  simp only [this, integral_const]
theorem unipotentPeriod_rank_zero (φ : GL (Fin 0) K → GL (Fin 0) (AdeleRingProduct K) → ℂ) (c₀ : ℂ) (h : ∀ a g, φ a g = c₀) : NN φ = c₀ := by
  have q := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := 0) 1).2.2.1
  have q' : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV 0 K 1).real (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain 0 K 1) = 1 := by rw [Measure.real, q]; rfl
  have t : ∑' a : GL (Fin 0) K, c₀ = c₀ := ts 1 _
  rw [NN]
  simp only [h, sA0, AddChar.map_zero_eq_one, map_one, mul_one, t, setIntegral_const, q', one_smul]
theorem traceIntegrand_rank_zero (C : UnitaryIdeleCharacterPair K) θ (Φ : X (AdeleRingProduct K) 0 → ℂ) (pt : X (AdeleRingProduct K) 0) (z : G K 0) (c : GL (Fin 0) K) : SumTIntegrand C θ Φ z c = θ 1 * Φ pt := by
  rw [SumTIntegrand, mu0, det_fin_zero_eq_one, rationalCharValue_one, one_mul, one_mul]
  refine unipotentPeriod_rank_zero _ _ fun a g => ?_
  simp only [det_fin_zero_eq_one, div_one]
  exact congrArg (fun x => θ 1 * Φ x) (Subsingleton.elim _ _)
theorem traceIntegral_rank_zero (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K 0)) D θ (Φ : X (AdeleRingProduct K) 0 → ℂ) (pt : X (AdeleRingProduct K) 0) (hD : RankinSelbergTheory.IsRationalFundamentalDomain 0 μ D) :
    TT C μ D θ Φ = μ.real Set.univ • (θ 1 * Φ pt) := by
  have e : ∀ z : G K 0, ∑' q : AuxiliarySpace₂ K 0, SumTIntegrand C θ Φ z q.out = θ 1 * Φ pt := fun z => by
    rw [ts (Quotient.mk _ 1), traceIntegrand_rank_zero C θ Φ pt]
  have hm : μ.real D = μ.real Set.univ := by
    have : ∀ᵐ x ∂μ, x ∈ D := hD.ae_covers.mono fun x ⟨g, hg⟩ => by rwa [Subsingleton.elim (g • x) x] at hg
    have h0 : D =ᵐ[μ] Set.univ := by
      rw [ae_eq_univ]; exact ae_iff.1 this
    rw [Measure.real, Measure.real, measure_congr h0]
  rw [TT]
  simp only [e, setIntegral_const, hm]
end RowColumnOrbits
open RowColumnOrbits in
theorem rankZero_baseCase : RankZeroBaseCase := ⟨fun K _ _ C μ D θ Φ hμ hD => by
  rw [orbitSide_rank_zero C μ θ Φ (fun _ => 0), traceIntegral_rank_zero C μ D θ Φ (fun _ => 0) hD]
  simp only [Complex.real_smul]; ring, fun K _ _ j => by
  haveI : SimpleTraceFormula.LG (G K j) := (SimpleTraceFormula.soft K j).lgA
  obtain ⟨D, hD⟩ := RankinSelbergTheory.L2.exists_FD 0 (Measure.haar : Measure (G K j))
  exact ⟨_, D, inferInstance, hD⟩⟩
end CyclicBaseChange.E
end
end
section
open Matrix MeasureTheory NumberField
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ GA reE coE IntegralFiniteAdeles₃ rationalToAdelicGL₄)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG eR eC)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E
namespace RowColumnOrbits
theorem continuous_aL_weight (𝕜 : Type) [RCLike 𝕜] (n M : ℕ) : Continuous (aL 𝕜 n M) := by
  have c1 : Continuous fun g : GL (Fin n) 𝕜 => g.val := Units.continuous_val
  have c2 : Continuous fun g : GL (Fin n) 𝕜 => (fun a b => g.val a b : Fin n → Fin n → 𝕜) :=
    continuous_pi fun a => continuous_pi fun b => (continuous_apply_apply a b).comp c1
  have cf : Continuous fun x : Fin n → Fin n → 𝕜 => ((1 + ‖x‖) ^ M)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => by have := norm_nonneg x; positivity
  exact (cf.comp c2).mul ((c1.matrix_det.norm).pow _)
theorem continuous_Aw (K : Type) [Field K] [NumberField K] (n M : ℕ) : Continuous (ArchimedeanWeight K n M) :=
  (continuous_finset_prod _ fun w _ => (continuous_aL_weight ℝ n M).comp ((continuous_apply w).comp continuous_fst)).mul
    (continuous_finset_prod _ fun w _ => (continuous_aL_weight ℂ n M).comp ((continuous_apply w).comp continuous_snd))
theorem J_meas (K : Type) [Field K] [NumberField K] (n M : ℕ) : Measurable fun y : G K n => ENNReal.ofReal (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n y.2) := by
  have sf := SimpleTraceFormula.soft K n
  letI : MeasurableSpace (GF K n) := borel _
  haveI : SimpleTraceFormula.LG (G K n) := sf.lgA
  haveI : SimpleTraceFormula.LG (GF K n) := sf.lgF
  have cK : IsCompact (AutomorphicRepresentationsGL.Loc.Kf K (Fin n) : Set (GF K n)) := AutomorphicRepresentationsGL.Loc.Kf_compact
  have hs : MeasurableSet {y : G K n | y.2 ∈ (AutomorphicRepresentationsGL.Loc.Kf K (Fin n) : Set (GF K n))} := (cK.isClosed.preimage continuous_snd).measurableSet
  have e : (fun y : G K n => IntegralGLIndicator K n y.2) = Set.indicator {y : G K n | y.2 ∈ (AutomorphicRepresentationsGL.Loc.Kf K (Fin n) : Set (GF K n))} 1 := by
    funext y; rfl
  have m1 : Measurable fun y : G K n => IntegralGLIndicator K n y.2 := by rw [e]; exact measurable_const.indicator hs
  have m2 : Measurable fun y : G K n => ArchimedeanWeight K n M y.1 := ((continuous_Aw K n M).comp continuous_fst).measurable
  exact ENNReal.measurable_ofReal.comp (m2.mul m1)
theorem orb_bd (K : Type) [Field K] [NumberField K] (n L : ℕ) (hL : 0 < L) (μ : Measure (G K n)) (hμ : μ.IsHaarMeasure) (k : ℕ) :
    ∃ (N a : ℕ) (B : ℝ), 0 < a ∧ 0 ≤ B ∧ ∀ (p : X K n) (hp : Reg p),
      ∫⁻ x, ENNReal.ofReal (RankinSelbergTheory.wt L N (act (jG x) (toA p))) ∂μ ≤
        ENNReal.ofReal (B * RankinSelbergTheory.wt a k (RankinSelbergTheory.rv fun i : Fin (2 * n) => mm p i.val)) := by
  have sf := SimpleTraceFormula.soft K n
  haveI : SimpleTraceFormula.LG (G K n) := sf.lgA
  haveI : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := sf.uhA μ hμ
  obtain ⟨e₁, hf⟩ := fin_bd K n L
  obtain ⟨e₂, hi⟩ := inf_bd n (ArchimedeanCompletionProduct K)
  set M := 2 * (n * n) + 1 with hM
  have hR : Module.finrank ℝ (Fin n → Fin n → ℝ) < M := by
    have f1 : Module.finrank ℝ (Fin n → Fin n → ℝ) = n * n := by simp [Module.finrank_pi_fintype]
    rw [f1, hM]; omega
  have hC : Module.finrank ℝ (Fin n → Fin n → ℂ) < M := by
    have f2 : Module.finrank ℝ (Fin n → Fin n → ℂ) = 2 * (n * n) := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring
    rw [f2, hM]; omega
  obtain ⟨W, hW⟩ := le_Aw_of_entry_bound K n M
  set r := Module.finrank ℚ K with hr
  set ρ := r * (n * n) with hρ
  set a := L ^ e₁ with ha
  have a0 : 0 < a := pow_pos hL _
  have aF : (a : FiniteAdeles₄ K) = (L : FiniteAdeles₄ K) ^ e₁ := by rw [ha, Nat.cast_pow]
  set c : ℝ := e₂ + 1 with hc
  have c1 : 1 ≤ c := by rw [hc]; linarith [Nat.cast_nonneg (α := ℝ) e₂]
  set J := ∫⁻ y, ENNReal.ofReal (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n y.2) ∂μ with hJ
  have J1 : J < ⊤ := I0 K n M hR hC μ hμ
  refine ⟨e₂ * (W + (k + r * ρ)), a, (2 * c) ^ (W + (k + r * ρ)) * ((a : ℝ) ^ r) ^ n * ((a : ℝ) ^ r) ^ ρ * (a : ℝ) ^ ρ * J.toReal, a0, by positivity, fun p hp => ?_⟩
  set δ := D1 p * D2 p with hδ
  have δ0 : δ ≠ 0 := mul_ne_zero hp.1.ne_zero hp.2.ne_zero
  set m : Fin (2 * n) → K := fun i => mm p i.val with hm
  set S0 : ℝ := 1 + ‖RankinSelbergTheory.inf (RankinSelbergTheory.rv m)‖ with hS0
  have S1 : 1 ≤ S0 := by rw [hS0]; linarith [norm_nonneg (RankinSelbergTheory.inf (RankinSelbergTheory.rv m))]
  have e0 : ∫⁻ x, ENNReal.ofReal (RankinSelbergTheory.wt L (e₂ * (W + (k + r * ρ)) : ℕ) (act (jG x) (toA p))) ∂μ =
      ∫⁻ y, ENNReal.ofReal (RankinSelbergTheory.wt L (e₂ * (W + (k + r * ρ)) : ℕ) (qy p hp y)) ∂μ :=
    (lintegral_mul_left_eq_self (fun x => ENNReal.ofReal (RankinSelbergTheory.wt L (e₂ * (W + (k + r * ρ)) : ℕ) (act (jG x) (toA p)))) (rationalToAdelicGL₄ K _ (RowMatrixUnit p hp.1))⁻¹).symm
  rw [e0]
  by_cases hs : ∃ y, RankinSelbergTheory.Lev L (qy p hp y)
  swap
  · have : ∀ y, ENNReal.ofReal (RankinSelbergTheory.wt L (e₂ * (W + (k + r * ρ)) : ℕ) (qy p hp y)) = 0 := fun y => by
      rw [RankinSelbergTheory.wt, if_neg fun h => hs ⟨y, h⟩, ENNReal.ofReal_zero]
    simp only [this, lintegral_zero, zero_le]
  obtain ⟨y₀, hy₀⟩ := hs
  obtain ⟨-, -, f3, f4⟩ := fin_part hf p hp y₀ hy₀
  have hK : (a : K) ≠ 0 := Nat.cast_ne_zero.2 a0.ne'
  have i1 : algebraMap K (FiniteAdeles₄ K) ((a : K) * δ) ∈ IntegralFiniteAdeles₃ K := by
    rw [map_mul, map_natCast, aF]; exact f3
  obtain ⟨o, ho⟩ := TwistedTraceFormula.C.ExponentialLevelBound.int_of_O i1
  have o0 : o ≠ 0 := fun h => mul_ne_zero hK δ0 (by rw [← ho, h]; simp)
  obtain ⟨d, t, d0, dt, dN⟩ := ex_d o o0
  rw [ho, absFieldNorm_natCast_mul] at dN
  obtain ⟨R, Rc, Rh⟩ := cover K n a d a0 d0
  have dtF : (d : FiniteAdeles₄ K) = algebraMap K (FiniteAdeles₄ K) (t : K) * ((a : FiniteAdeles₄ K) * algebraMap K (FiniteAdeles₄ K) δ) := by
    have := congrArg (fun w : 𝓞 K => algebraMap K (FiniteAdeles₄ K) (w : K)) dt
    simp only [map_mul, map_natCast, ho] at this
    rw [this]
  have dR1 : (1 : ℝ) ≤ d := by exact_mod_cast d0
  have aR1 : (1 : ℝ) ≤ a := by exact_mod_cast a0
  have ar1 : (1 : ℝ) ≤ (a : ℝ) ^ r := one_le_pow₀ aR1
  set C : ℝ := (2 * c) ^ (W + (k + r * ρ)) * ((a : ℝ) ^ r) ^ n * ((a : ℝ) ^ r) ^ ρ * (S0 ^ k)⁻¹ * ((d : ℝ) ^ ρ)⁻¹ with hC'
  have C0 : 0 ≤ C := by positivity
  have pt : ∀ y, ENNReal.ofReal (RankinSelbergTheory.wt L (e₂ * (W + (k + r * ρ)) : ℕ) (qy p hp y)) ≤
      ∑ t ∈ R, ENNReal.ofReal C * ENNReal.ofReal (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n (t⁻¹ * y.2)) := fun y => by
    by_cases hl : RankinSelbergTheory.Lev L (qy p hp y)
    swap
    · rw [RankinSelbergTheory.wt, if_neg hl, ENNReal.ofReal_zero]; exact zero_le
    obtain ⟨g1, g2, -, -⟩ := fin_part hf p hp y hl
    obtain ⟨t', ht', hk⟩ := Rh y.2 (fun i j => by rw [aF]; exact g1 i j) fun i j => by
      have := mul_mem (TwistedTraceFormula.C.ExponentialLevelBound.alg_O t) (g2 i j)
      rw [show (d : FiniteAdeles₄ K) * (y.2⁻¹).val i j = algebraMap K (FiniteAdeles₄ K) (t : K) * ((L : FiniteAdeles₄ K) ^ e₁ * (algebraMap K (FiniteAdeles₄ K) δ * (y.2⁻¹).val i j)) by
        rw [dtF, aF]; ring]
      exact this
    set s : ℝ := 1 + ‖RankinSelbergTheory.inf (qy p hp y)‖ with hs
    have s1 : 1 ≤ s := by rw [hs]; linarith [norm_nonneg (RankinSelbergTheory.inf (qy p hp y))]
    set b : ℝ := c * s ^ e₂ with hb
    have b1 : 1 ≤ b := one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ s1)
    have b0 : 0 ≤ b := by linarith
    have hbI : ∀ i : ExpressionIndex n, ‖ExpressionFamily (RankinSelbergTheory.inf (qy p hp y)) i‖ ≤ b := fun i => (hi _ i).trans (by
      rw [hb, hc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := inf_part p hp y b0 hbI
    have hA := hW y.1 b δ b1 h1 h2 h3 h4
    have hS : S0 ≤ 2 * b := by rw [hS0]; linarith
    have hNb := absFieldNorm_le_pow_finrank δ b0 h5 h6
    have hdb : (d : ℝ) ≤ (a : ℝ) ^ r * (2 * b) ^ r := by
      rw [dN]
      exact mul_le_mul_of_nonneg_left (hNb.trans (pow_le_pow_left₀ b0 (by linarith) _)) (by positivity)
    have key := arith (k := k) (ρ := ρ) s1 c1 hb hA S1 hS dR1 hdb dN ar1 (absFieldNorm_nonneg δ)
    have kK : IntegralGLIndicator K n (t'⁻¹ * y.2) = 1 := Set.indicator_of_mem hk _
    rw [RankinSelbergTheory.wt, if_pos hl, Real.rpow_neg (by linarith), Real.rpow_natCast]
    calc _ ≤ ENNReal.ofReal (C * (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n (t'⁻¹ * y.2))) := ENNReal.ofReal_le_ofReal (by
          rw [kK, mul_one, hC']; refine key.trans_eq ?_; ring)
      _ = ENNReal.ofReal C * ENNReal.ofReal (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n (t'⁻¹ * y.2)) := ENNReal.ofReal_mul C0
      _ ≤ _ := Finset.single_le_sum (f := fun t => ENNReal.ofReal C * ENNReal.ofReal (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n (t⁻¹ * y.2)))
          (fun _ _ => zero_le) ht'
  have tr : ∀ t : GF K n, (Measurable fun y : G K n => ENNReal.ofReal (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n (t⁻¹ * y.2))) ∧
      ∫⁻ y, ENNReal.ofReal (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n (t⁻¹ * y.2)) ∂μ = J := fun t => by
    let g : G K n := ((1 : ArchimedeanGL₃ K n), t⁻¹)
    have e' : (fun y : G K n => ENNReal.ofReal (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n (t⁻¹ * y.2))) =
        fun y => (fun y : G K n => ENNReal.ofReal (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n y.2)) (g * y) := by
      funext y
      show _ = ENNReal.ofReal (ArchimedeanWeight K n M (1 * y.1) * IntegralGLIndicator K n (t⁻¹ * y.2))
      rw [one_mul]
    rw [e']
    exact ⟨(J_meas K n M).comp (measurable_const_mul g),
      lintegral_mul_left_eq_self (fun y : G K n => ENNReal.ofReal (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n y.2)) g⟩
  have lev : RankinSelbergTheory.Lev a (RankinSelbergTheory.rv m) := fun i => by rw [aF]; exact f4 i
  have wtm : RankinSelbergTheory.wt a k (RankinSelbergTheory.rv m) = (S0 ^ k)⁻¹ := by
    rw [RankinSelbergTheory.wt, if_pos lev, Real.rpow_neg (by linarith), Real.rpow_natCast]
  have Rc' : (R.card : ℝ) ≤ ((a : ℝ) * d) ^ ρ := by
    have : R.card ≤ (a * d) ^ ρ := by rw [hρ, pow_mul]; exact Rc
    exact_mod_cast this
  have J0 := ENNReal.toReal_nonneg (a := J)
  calc _ ≤ ∫⁻ y, ∑ t ∈ R, ENNReal.ofReal C * ENNReal.ofReal (ArchimedeanWeight K n M y.1 * IntegralGLIndicator K n (t⁻¹ * y.2)) ∂μ := lintegral_mono pt
    _ = ∑ t ∈ R, ENNReal.ofReal C * J := by
      rw [lintegral_finsetSum _ fun t _ => (tr t).1.const_mul _]
      exact Finset.sum_congr rfl fun t _ => by rw [lintegral_const_mul _ (tr t).1, (tr t).2]
    _ = ENNReal.ofReal ((R.card : ℝ) * (C * J.toReal)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      conv_rhs => rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul C0, ENNReal.ofReal_toReal J1.ne, ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [wtm]
      calc _ ≤ ((a : ℝ) * d) ^ ρ * (C * J.toReal) := mul_le_mul_of_nonneg_right Rc' (by positivity)
        _ = _ := by rw [hC', mul_pow]; field_simp)
end RowColumnOrbits
end CyclicBaseChange.E
end
end
section
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open RowColumnOrbits
theorem orbitSum_absolutelyConvergent : OrbitSumAbsolutelyConvergent := fun K _ _ j μ L hμ hL => by
  obtain ⟨k, hk⟩ := exists_nat_gt (RankinSelbergTheory.nd K (Fin (2 * j)))
  obtain ⟨N, a, B, ha, hB, h⟩ := orb_bd K j L hL μ hμ k
  refine ⟨N, ?_⟩
  have hsum := RankinSelbergTheory.wt_sum (K := K) (ι := Fin (2 * j)) ha hk
  let m : Orb K j → Fin (2 * j) → K := fun o i => mm o.out.1 i.val
  have inj : Function.Injective m := fun o o' e => by
    obtain ⟨x, hx⟩ := exists_act_eq_of_moments_eq o.out.2 o'.out.2 fun i hi => congrFun e ⟨i, hi⟩
    rw [← Quotient.out_eq o, ← Quotient.out_eq o']
    exact Quotient.sound ⟨x, hx⟩
  calc _ ≤ ∑' o : Orb K j, ENNReal.ofReal (B * RankinSelbergTheory.wt a k (RankinSelbergTheory.rv (m o))) := ENNReal.tsum_le_tsum fun o => h o.out.1 o.out.2
    _ ≤ ∑' ξ : Fin (2 * j) → K, ENNReal.ofReal (B * RankinSelbergTheory.wt a k (RankinSelbergTheory.rv ξ)) :=
      ENNReal.tsum_comp_le_tsum_of_injective inj fun ξ => ENNReal.ofReal (B * RankinSelbergTheory.wt a k (RankinSelbergTheory.rv ξ))
    _ < ⊤ := (hsum.mul_left B).tsum_ofReal_lt_top
end CyclicBaseChange.E
end
end
