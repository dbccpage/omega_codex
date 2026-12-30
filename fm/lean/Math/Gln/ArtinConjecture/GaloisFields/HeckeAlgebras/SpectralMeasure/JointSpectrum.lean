import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.OperatorRelation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section notMemGaloisSubgroup
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type} [Countable ι]
  (T : ι → H →L[ℂ] H)

def SpecOut (Φ : ((ι → ℂ) → ℂ) → H →L[ℂ] H) (μ : H → Measure (ι → ℂ)) : Prop :=
  Φ 1 = 1 ∧ (∀ w, IsFiniteMeasure (μ w) ∧ ∀ᵐ x ∂μ w, ∀ i, ‖x i‖ ≤ ‖T i‖) ∧ ∀ m, IsBoundedMeasurable₃ m →
      (∀ w, ‖Φ m w‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ w) ∧ Φ (star m) = star (Φ m) ∧ (∀ c : ℂ, Φ (c • m) = c • Φ m) ∧
      (∀ m', IsBoundedMeasurable₃ m' → Φ (m * m') = Φ m * Φ m' ∧ Φ (m + m') = Φ m + Φ m') ∧
      (∀ i, IsBoundedMeasurable₃ (fun x => x i * m x) → Φ (fun x => x i * m x) = T i * Φ m) ∧
      ∀ A : H →L[ℂ] H, (∀ i, Commute A (T i) ∧ Commute A (star (T i))) → Commute A (Φ m)

variable {T} {Φ : ((ι → ℂ) → ℂ) → H →L[ℂ] H} {μ : H → Measure (ι → ℂ)}

def box (T : ι → H →L[ℂ] H) : Set (ι → ℂ) := {x | ∀ i, ‖x i‖ ≤ ‖T i‖}

theorem box_meas : MeasurableSet (box T) := by
  have : box T = ⋂ i, {x : ι → ℂ | ‖x i‖ ≤ ‖T i‖} := by ext x; simp [box]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_le ((measurable_pi_apply i).norm) measurable_const

theorem boundedMeasurable_one₂ : IsBoundedMeasurable₃ (1 : (ι → ℂ) → ℂ) := ⟨measurable_const, 1, fun _ => by simp⟩

theorem boundedMeasurable_mul₅ {m m' : (ι → ℂ) → ℂ} (h : IsBoundedMeasurable₃ m) (h' : IsBoundedMeasurable₃ m') : IsBoundedMeasurable₃ (m * m') := by
  obtain ⟨hm, B, hB⟩ := h; obtain ⟨hm', B', hB'⟩ := h'
  refine ⟨hm.mul hm', B * B', fun x => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hB x) (hB' x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))

theorem boundedMeasurable_add₂ {m m' : (ι → ℂ) → ℂ} (h : IsBoundedMeasurable₃ m) (h' : IsBoundedMeasurable₃ m') : IsBoundedMeasurable₃ (m + m') := by
  obtain ⟨hm, B, hB⟩ := h; obtain ⟨hm', B', hB'⟩ := h'
  exact ⟨hm.add hm', B + B', fun x => (norm_add_le _ _).trans (add_le_add (hB x) (hB' x))⟩

theorem boundedMeasurable_smul₂ (c : ℂ) {m : (ι → ℂ) → ℂ} (h : IsBoundedMeasurable₃ m) : IsBoundedMeasurable₃ (c • m) := by
  obtain ⟨hm, B, hB⟩ := h
  exact ⟨hm.const_smul c, ‖c‖ * B, fun x => by rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)⟩

def bI (T : ι → H →L[ℂ] H) : (ι → ℂ) → ℂ := (box T).indicator 1

theorem boundedMeasurable_boxIndicator : IsBoundedMeasurable₃ (bI T) := ⟨(measurable_const.indicator box_meas), 1, fun x => by
  unfold bI; by_cases h : x ∈ box T <;> simp [h]⟩

def boundedCoordinate (T : ι → H →L[ℂ] H) (i : ι) : (ι → ℂ) → ℂ := fun x => x i * bI T x

theorem BM_crd_apply (i : ι) : IsBoundedMeasurable₃ (boundedCoordinate T i) := by
  refine ⟨(measurable_pi_apply i).mul boundedMeasurable_boxIndicator.1, ‖T i‖, fun x => ?_⟩
  unfold boundedCoordinate bI
  by_cases h : x ∈ box T
  · simp [h, h i]
  · simp [h]

end notMemGaloisSubgroup

section phi
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type} [Countable ι]
  {T : ι → H →L[ℂ] H} {Φ : ((ι → ℂ) → ℂ) → H →L[ℂ] H} {μ : H → Measure (ι → ℂ)} (hS : SpecOut T Φ μ)
include hS

theorem Φ_add {a b : (ι → ℂ) → ℂ} (ha : IsBoundedMeasurable₃ a) (hb : IsBoundedMeasurable₃ b) : Φ (a + b) = Φ a + Φ b := ((hS.2.2 a ha).2.2.2.1 b hb).2
theorem Φ_smul {a : (ι → ℂ) → ℂ} (ha : IsBoundedMeasurable₃ a) (c : ℂ) : Φ (c • a) = c • Φ a := (hS.2.2 a ha).2.2.1 c
theorem Φ_mul {a b : (ι → ℂ) → ℂ} (ha : IsBoundedMeasurable₃ a) (hb : IsBoundedMeasurable₃ b) : Φ (a * b) = Φ a * Φ b := ((hS.2.2 a ha).2.2.2.1 b hb).1
theorem Φ_norm {a : (ι → ℂ) → ℂ} (ha : IsBoundedMeasurable₃ a) (w : H) : ‖Φ a w‖ ^ 2 = ∫ x, ‖a x‖ ^ 2 ∂μ w := (hS.2.2 a ha).1 w

theorem int_sq {a : (ι → ℂ) → ℂ} (ha : IsBoundedMeasurable₃ a) (w : H) : Integrable (fun x => ‖a x‖ ^ 2) (μ w) := by
  have := (hS.2.1 w).1
  obtain ⟨hm, B, hB⟩ := ha
  exact Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable (B ^ 2)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)

theorem Φ_norm_c {a : (ι → ℂ) → ℂ} (ha : IsBoundedMeasurable₃ a) (w : H) :
    ((‖Φ a w‖ : ℂ)) ^ 2 = ∫ x, ((‖a x‖ : ℂ)) ^ 2 ∂μ w := by
  have e : (fun x => ((‖a x‖ : ℂ)) ^ 2) = fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) := funext fun x => by push_cast; ring
  rw [e, integral_complex_ofReal, ← Φ_norm hS ha w]; push_cast; ring

theorem inner_Phi {a b : (ι → ℂ) → ℂ} (ha : IsBoundedMeasurable₃ a) (hb : IsBoundedMeasurable₃ b) (w : H) :
    ⟪Φ a w, Φ b w⟫_ℂ = ∫ x, star (a x) * b x ∂μ w := by
  have polarization_condition := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (Φ a w) (Φ b w)
  simp only [RCLike.I_to_complex] at polarization_condition
  have b1 := boundedMeasurable_add₂ ha hb
  have b2 := boundedMeasurable_add₂ ha (boundedMeasurable_smul₂ (-1) hb)
  have b3 := boundedMeasurable_add₂ ha (boundedMeasurable_smul₂ (-Complex.I) hb)
  have b4 := boundedMeasurable_add₂ ha (boundedMeasurable_smul₂ Complex.I hb)
  have e1 : Φ a w + Φ b w = Φ (a + b) w := by rw [Φ_add hS ha hb]; rfl
  have e2 : Φ a w - Φ b w = Φ (a + (-1 : ℂ) • b) w := by
    rw [Φ_add hS ha (boundedMeasurable_smul₂ (-1) hb), Φ_smul hS hb]; simp [sub_eq_add_neg]
  have e3 : Φ a w - Complex.I • Φ b w = Φ (a + (-Complex.I) • b) w := by
    rw [Φ_add hS ha (boundedMeasurable_smul₂ _ hb), Φ_smul hS hb]; simp [sub_eq_add_neg]
  have e4 : Φ a w + Complex.I • Φ b w = Φ (a + Complex.I • b) w := by
    rw [Φ_add hS ha (boundedMeasurable_smul₂ _ hb), Φ_smul hS hb]; rfl
  rw [polarization_condition, e1, e2, e3, e4]
  erw [Φ_norm_c hS b1, Φ_norm_c hS b2, Φ_norm_c hS b3, Φ_norm_c hS b4]
  have ic : ∀ {m : (ι → ℂ) → ℂ}, IsBoundedMeasurable₃ m → Integrable (fun x => ((‖m x‖ : ℂ)) ^ 2) (μ w) := fun {m} hm => by
    have := (int_sq hS hm w).ofReal (𝕜 := ℂ)
    refine this.congr (ae_of_all _ fun x => ?_); push_cast; rfl
  have i1 := ic b1
  have i2 := ic b2
  have i3 := ic b3
  have i4 := ic b4
  have hint : ∫ x, star (a x) * b x ∂μ w = ∫ x, ((((‖(a + b) x‖ : ℂ)) ^ 2 - ((‖(a + (-1 : ℂ) • b) x‖ : ℂ)) ^ 2) +
      (((‖(a + (-Complex.I) • b) x‖ : ℂ)) ^ 2 - ((‖(a + Complex.I • b) x‖ : ℂ)) ^ 2) * Complex.I) / 4 ∂μ w :=
    integral_congr_ae (ae_of_all _ fun x => by
      have := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (a x) (b x)
      simp only [RCLike.I_to_complex, RCLike.inner_apply] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [show star (a x) * b x = b x * (starRingEnd ℂ) (a x) by rw [mul_comm]; rfl, this]
      congr 2 <;> [skip; congr 1] <;> (try ring_nf) <;> rfl)
  rw [hint, integral_div, integral_add, integral_mul_const, integral_sub i1 i2, integral_sub i3 i4]
  · exact i1.sub i2
  · exact (i3.sub i4).mul_const _

end phi

section phi2
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type} [Countable ι]
  {T : ι → H →L[ℂ] H} {Φ : ((ι → ℂ) → ℂ) → H →L[ℂ] H} {μ : H → Measure (ι → ℂ)} (hS : SpecOut T Φ μ)
include hS

theorem box_ae (w : H) : ∀ᵐ x ∂μ w, x ∈ box T := (hS.2.1 w).2

theorem ker_ae {m : (ι → ℂ) → ℂ} (hm : IsBoundedMeasurable₃ m) (h0 : Φ m = 0) (w : H) : ∀ᵐ x ∂μ w, m x = 0 := by
  have := (hS.2.1 w).1
  have e := Φ_norm hS hm w
  rw [h0, ContinuousLinearMap.zero_apply, norm_zero, zero_pow two_ne_zero] at e
  have := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) (int_sq hS hm w)).1 e.symm
  filter_upwards [this] with x hx
  simpa using hx

theorem Φ_bI : Φ (bI T) = 1 := by
  have hm : IsBoundedMeasurable₃ (bI T + (-1 : ℂ) • (1 : (ι → ℂ) → ℂ)) := boundedMeasurable_add₂ boundedMeasurable_boxIndicator (boundedMeasurable_smul₂ _ boundedMeasurable_one₂)
  have e : Φ (bI T + (-1 : ℂ) • (1 : (ι → ℂ) → ℂ)) = Φ (bI T) - 1 := by
    rw [Φ_add hS boundedMeasurable_boxIndicator (boundedMeasurable_smul₂ _ boundedMeasurable_one₂), Φ_smul hS boundedMeasurable_one₂, hS.1]; simp [sub_eq_add_neg]
  have z : Φ (bI T + (-1 : ℂ) • (1 : (ι → ℂ) → ℂ)) = 0 := by
    ext w
    have := (hS.2.1 w).1
    have h2 := Φ_norm hS hm w
    have h3 : ∫ x, ‖(bI T + (-1 : ℂ) • (1 : (ι → ℂ) → ℂ)) x‖ ^ 2 ∂μ w = 0 := by
      rw [integral_eq_zero_of_ae]
      filter_upwards [box_ae hS w] with x hx
      simp [bI, hx]
    rw [h3] at h2
    simpa using h2
  rw [e] at z
  exact sub_eq_zero.1 z

theorem apply_crd_eq_operator (i : ι) : Φ (boundedCoordinate T i) = T i := by
  have := (hS.2.2 (bI T) boundedMeasurable_boxIndicator).2.2.2.2.1 i (BM_crd_apply i)
  rw [Φ_bI hS, mul_one] at this
  exact this

theorem ae_crd_eq_apply (w : H) : ∀ᵐ x ∂μ w, ∀ i, boundedCoordinate T i x = x i := by
  filter_upwards [box_ae hS w] with x hx i
  simp [boundedCoordinate, bI, hx]

end phi2
end ArtinGaloisProofs.HeckeSpectralMeasurePair
