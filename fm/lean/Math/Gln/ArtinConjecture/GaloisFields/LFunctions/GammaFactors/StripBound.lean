import Gln.ArtinConjecture.GaloisFields.LFunctions.GammaFactors.UnitTwistProducts
set_option autoImplicit false
open Complex MeasureTheory

namespace ArtinGaloisProofs.GammaFactorHolomorphy₂

def strip (K θ : ℝ) : Set ℂ := {s | -K < s.re ∧ s.re < θ / 8}

theorem isOpen_strip (K θ : ℝ) : IsOpen (strip K θ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

theorem diffOn_half {F : ℂ → ℂ} {θ : ℝ} (h : ∀ K, 0 ≤ K → DifferentiableOn ℂ F (strip K θ)) :
    DifferentiableOn ℂ F {s | s.re < θ / 8} := by
  intro s hs
  have hK : s ∈ strip (|s.re| + 1) θ := ⟨by linarith [neg_abs_le s.re], hs⟩
  exact ((h _ (by positivity) s hK).differentiableAt ((isOpen_strip _ _).mem_nhds hK)).differentiableWithinAt

theorem integral_strip {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℂ)
    (hf : AEStronglyMeasurable f μ) (Cf : ℝ) (hfb : ∀ o, ‖f o‖ ≤ Cf) (H : ℂ → Ω → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hm : ∀ s ∈ U, AEStronglyMeasurable (H s) μ) (C : ℝ) (hb : ∀ s ∈ U, ∀ o, ‖H s o‖ ≤ C)
    (hd : ∀ o, DifferentiableOn ℂ (fun s => H s o) U) :
    DifferentiableOn ℂ (fun s => ∫ o, f o * H s o ∂μ) U :=
  ArtinGaloisProofs.A6High.diffOn_integral hU (bound := fun _ => Cf * C) (integrable_const _) (fun s hs => hf.mul (hm s hs))
    (fun s hs o => by
      rw [norm_mul]
      exact mul_le_mul (hfb o) (hb s hs o) (norm_nonneg _) ((norm_nonneg _).trans (hfb o)))
    (fun o => (hd o).const_mul (f o))

theorem norm_natCast_cpow_of_two_le {qn : ℕ} (hq : 2 ≤ qn) (z : ℂ) : ‖(qn : ℂ) ^ z‖ = (qn : ℝ) ^ z.re :=
  Complex.norm_natCast_cpow_of_pos (by omega) z

theorem gam_strip {qn : ℕ} (hq : 2 ≤ qn) {θ K : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (c₀ u : ℂ) (N : ℕ) (mz : ℤ)
    (hu : ‖u‖ = 1) {A₁ A₂ : ℝ} {d₁ d₂ : ℕ} {Num Den : ℂ → ℂ} (hN : Good A₁ d₁ Num) (hD : Good A₂ d₂ Den)
    (hA₁ : 0 ≤ A₁) (hA₂ : A₂ ≤ (qn : ℝ) ^ ((1 : ℝ) / 2 - θ)) :
    DifferentiableOn ℂ (fun s : ℂ => c₀ ^ N * u * (qn : ℂ) ^ ((mz : ℂ) * (1 / 2 + s)) *
        Num ((qn : ℂ) ^ (-(1 / 2 + s))) / Den ((qn : ℂ) ^ (-(1 - (1 / 2 + s))))) (strip K θ) ∧
    ∀ s ∈ strip K θ, ‖c₀ ^ N * u * (qn : ℂ) ^ ((mz : ℂ) * (1 / 2 + s)) *
        Num ((qn : ℂ) ^ (-(1 / 2 + s))) / Den ((qn : ℂ) ^ (-(1 - (1 / 2 + s))))‖ ≤
      ‖c₀‖ ^ N * (qn : ℝ) ^ (|(mz : ℝ)| * (K + θ + 1)) * (1 + A₁ * (qn : ℝ) ^ K) ^ d₁ /
        (1 - (qn : ℝ) ^ (-(7 / 8 * θ))) ^ d₂ := by
  have hq1 : (1 : ℝ) < qn := by exact_mod_cast (show 1 < qn by omega)
  have hq0 : (0 : ℝ) < qn := by linarith
  set ρ := (qn : ℝ) ^ (-(7 / 8 * θ)) with hρ
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  have hρ0 : 0 ≤ ρ := (Real.rpow_pos_of_pos hq0 _).le
  have hY : ∀ s ∈ strip K θ, A₂ * ‖(qn : ℂ) ^ (-(1 - (1 / 2 + s)))‖ ≤ ρ := by
    intro s hs
    rw [norm_natCast_cpow_of_two_le hq]
    have hre : (-(1 - (1 / 2 + s))).re = s.re - 1 / 2 := by simp; ring
    rw [hre]
    calc A₂ * (qn : ℝ) ^ (s.re - 1 / 2) ≤ (qn : ℝ) ^ ((1 : ℝ) / 2 - θ) * (qn : ℝ) ^ (s.re - 1 / 2) :=
          mul_le_mul_of_nonneg_right hA₂ (Real.rpow_nonneg hq0.le _)
      _ = (qn : ℝ) ^ (s.re - θ) := by rw [← Real.rpow_add hq0]; ring_nf
      _ ≤ ρ := Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith [hs.2])
  have hDen : ∀ s ∈ strip K θ, (1 - ρ) ^ d₂ ≤ ‖Den ((qn : ℂ) ^ (-(1 - (1 / 2 + s))))‖ := by
    intro s hs
    have h1 := hY s hs
    exact (pow_le_pow_left₀ (by linarith) (by linarith) d₂).trans (hD.2.2 _ (by linarith))
  have hDpos : 0 < (1 - ρ) ^ d₂ := pow_pos (by linarith) _
  have hDne : ∀ s ∈ strip K θ, Den ((qn : ℂ) ^ (-(1 - (1 / 2 + s)))) ≠ 0 := fun s hs h => by
    have := hDen s hs
    rw [h, norm_zero] at this
    linarith
  have hqne : (qn : ℂ) ≠ 0 := by exact_mod_cast (show qn ≠ 0 by omega)
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · apply DifferentiableAt.differentiableWithinAt
    refine DifferentiableAt.div ?_ ?_ (hDne s hs)
    · refine DifferentiableAt.mul ?_ ?_
      · refine DifferentiableAt.mul (differentiableAt_const _) ?_
        exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hqne)
      · exact (hN.1 _).comp s (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hqne))
    · exact (hD.1 _).comp s (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hqne))
  · have hX : ‖(qn : ℂ) ^ (-(1 / 2 + s))‖ ≤ (qn : ℝ) ^ K := by
      rw [norm_natCast_cpow_of_two_le hq]
      exact Real.rpow_le_rpow_of_exponent_le hq1.le (by simp; linarith [hs.1])
    have hNum : ‖Num ((qn : ℂ) ^ (-(1 / 2 + s)))‖ ≤ (1 + A₁ * (qn : ℝ) ^ K) ^ d₁ :=
      (hN.2.1 _).trans (pow_le_pow_left₀ (by positivity) (by gcongr) d₁)
    have hE : ‖(qn : ℂ) ^ ((mz : ℂ) * (1 / 2 + s))‖ ≤ (qn : ℝ) ^ (|(mz : ℝ)| * (K + θ + 1)) := by
      rw [norm_natCast_cpow_of_two_le hq]
      apply Real.rpow_le_rpow_of_exponent_le hq1.le
      have hre : ((mz : ℂ) * (1 / 2 + s)).re = (mz : ℝ) * (1 / 2 + s.re) := by simp
      rw [hre]
      have hab : |1 / 2 + s.re| ≤ K + θ + 1 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      calc (mz : ℝ) * (1 / 2 + s.re) ≤ |(mz : ℝ) * (1 / 2 + s.re)| := le_abs_self _
        _ = |(mz : ℝ)| * |1 / 2 + s.re| := abs_mul _ _
        _ ≤ |(mz : ℝ)| * (K + θ + 1) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, hu, mul_one]
    refine div_le_div₀ (by positivity) ?_ hDpos (hDen s hs)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) hNum (norm_nonneg _) (by positivity)

end ArtinGaloisProofs.GammaFactorHolomorphy₂
