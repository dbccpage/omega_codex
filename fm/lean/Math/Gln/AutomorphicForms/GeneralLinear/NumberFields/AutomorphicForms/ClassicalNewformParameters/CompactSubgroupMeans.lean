import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.ParameterSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.SwanIntegrand

open NumberField MeasureTheory Set IsDedekindDomain
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Weil.Numbers
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Lower

section
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E] [NumberField E] (τ : E →ₐ[ℚ] PadicAlgCl p)

def pl : HeightOneSpectrum (𝓞 E) := ⟨place τ, inferInstance, place_ne_bot τ⟩

theorem norm_eq {x y : 𝓞 E} (y0 : y ≠ 0) (h : (pl τ).intValuation x = (pl τ).intValuation y) : ‖τ x‖ = ‖τ y‖ := by
  have y1 : (y : E) ≠ 0 := by simpa using y0
  have v0 := (pl τ).intValuation_ne_zero y y0
  have key : ∀ a b : 𝓞 E, (x : E) / y * a = b → (a ∉ place τ ↔ b ∉ place τ) ∧ ‖τ x‖ * ‖τ a‖ = ‖τ y‖ * ‖τ b‖ := fun a b e => by
    have e' : x * a = y * b := RingOfIntegers.ext (by change (x : E) * a = y * b; rw [← e]; field_simp)
    have := congrArg (pl τ).intValuation e'
    rw [map_mul, map_mul, h, mul_right_inj' v0] at this
    refine ⟨(HeightOneSpectrum.intValuation_eq_one_iff (v := pl τ)).symm.trans (this ▸ HeightOneSpectrum.intValuation_eq_one_iff (v := pl τ)), ?_⟩
    simpa using congr(‖τ ($e' : 𝓞 E)‖)
  obtain ⟨a, b, e | e⟩ := (pl τ).exists_primeCompl_mul_eq_or_mul_eq ((x : E) / y)
  · have := key b a e
    simpa [norm_eq_one (τ := τ) b.2, norm_eq_one (this.1.1 b.2)] using this.2
  · have := key a b e
    simpa [norm_eq_one (τ := τ) b.2, norm_eq_one (this.1.2 b.2)] using this.2

theorem exists_order [IsGalois ℚ E] {x : 𝓞 E} (x0 : x ≠ 0) : ∃ m : ℕ, (∀ n, x ∈ place τ ^ n ↔ n ≤ m) ∧
    ‖τ x‖ = (p : ℝ) ^ (-(m : ℝ) / Nat.card (lower (place τ) 0)) := by
  have := GaussianFoundations.Motives.Arithmetic.liesOver hp.out (prime_mem τ)
  have p0 : (p : 𝓞 E) ≠ 0 := by simp [hp.out.ne_zero]
  have vp : (pl τ).intValuation p = WithZero.exp (-(Nat.card (lower (place τ) 0) : ℕ) : ℤ) := by
    rw [(pl τ).intValuation_eq_exp_neg_multiplicity p0, lower, zero_add, pow_one, Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)}),
      Ideal.ramificationIdxIn_eq_ramificationIdx _ (place τ) Gal(E/ℚ), Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)}) _ (by simpa [Ideal.map_span] using hp.out.ne_zero)]
    simp [Ideal.map_span, pl]
  have g0 : 0 < Nat.card (lower (place τ) 0) := Nat.card_pos
  generalize Nat.card (lower (place τ) 0) = g at vp g0
  have vx := (pl τ).intValuation_eq_exp_neg_multiplicity x0
  generalize multiplicity (pl τ).asIdeal _ = m at vx
  refine ⟨m, fun n => ((pl τ).intValuation_le_pow_iff_mem x n).symm.trans (by simp [vx]), ?_⟩
  have := norm_eq τ (x := x ^ g) (pow_ne_zero m p0) (by simp [vx, vp, ← WithZero.exp_nsmul, mul_comm])
  have np : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
  simp only [map_pow, norm_pow, map_natCast, np] at this
  rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) g0.ne', ← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← inv_pow, ← this]

theorem mem_iff [IsGalois ℚ E] (x : 𝓞 E) (n : ℕ) : x ∈ place τ ^ n ↔ ‖τ x‖ ≤ (p : ℝ) ^ (-(n : ℝ) / Nat.card (lower (place τ) 0)) := by
  obtain rfl | x0 := eq_or_ne x 0
  · simp; positivity
  obtain ⟨m, h, e⟩ := exists_order τ x0
  have g0 : (0 : ℝ) < Nat.card (lower (place τ) 0) := by exact_mod_cast Nat.card_pos
  rw [h, e, Real.rpow_le_rpow_left_iff (by exact_mod_cast hp.out.one_lt), div_le_div_iff_of_pos_right g0]
  simp
end

theorem mean {D G V : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [MeasurableSpace D] [BorelSpace D] [T2Space D] [SecondCountableTopology D]
    [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (w : D →* G) (c : Continuous w) {J : Subgroup D} (k : IsCompact (J : Set D)) (h : G → V) :
    ∫ τ, h (w τ) ∂prob J = ∑ σ, if σ ∈ J.map w then (Nat.card (J.map w) : ℝ)⁻¹ • h σ else 0 := by
  borelize G
  rw [← integral_map c.aemeasurable (Continuous.aestronglyMeasurable continuous_of_discreteTopology), map_prob k w c, integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Measure.real, prob_singleton (toFinite _)]
  split_ifs <;> simp

theorem slope {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {R : ℝ → Subgroup D} {J : Subgroup D} (h : IsFiltration R) (o : IsOpen (J : Set D)) (m : ℕ) :
    IntegrableOn (fun s => if psi R J s ≤ m then ((R s ⊔ J).relIndex (R 0) : ℝ) else 0) (Ioi 1) ∧
      ∫ s in Ioi 1, (if psi R J s ≤ m then ((R s ⊔ J).relIndex (R 0) : ℝ) else 0) = (m - 1 : ℕ) := by
  obtain ⟨b, e⟩ := h.psi_surjective o m
  have : (fun s => if psi R J s ≤ m then ((R s ⊔ J).relIndex (R 0) : ℝ) else 0) = (Iic b).indicator fun s => ((R s ⊔ J).relIndex (R 0) : ℝ) := by
    ext s; simp [← e, (h.psi_strictMono o).le_iff_le, indicator]
  rw [this, IntegrableOn, integrable_indicator_iff measurableSet_Iic, setIntegral_indicator measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, Ioi_inter_Iic]
  refine ⟨((h.slope_mono o).intervalIntegrable (a := 1) (b := b)).1, ?_⟩
  have one := h.psi_start (J := J) le_rfl
  obtain l | l := le_total 1 b
  · have := (h.psi_strictMono o).monotone l
    rw [one, e] at this
    rw [← intervalIntegral.integral_of_le l, ← h.psi_sub o, e, one, Nat.cast_sub (by exact_mod_cast this), Nat.cast_one]
  · have := (h.psi_strictMono o).monotone l
    rw [one, e] at this
    rw [Ioc_eq_empty_of_le l, Nat.sub_eq_zero_of_le (by exact_mod_cast this)]
    simp

end GeneralLinearForms.ClassicalNewforms.Lower
