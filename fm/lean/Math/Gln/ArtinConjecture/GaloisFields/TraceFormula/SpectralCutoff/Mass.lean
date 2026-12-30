import Gln.ArtinConjecture.GaloisFields.Parts.Part07
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.Main
import Gln.ArtinConjecture.GaloisFields.Parts.Part09
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.Fz

theorem T_cases {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) : Tw.T e = 0 ∨ 1 ≤ Tw.T e := by
  have h : Tw.T e = ((∏ w ∈ Tw.Sd, Ideal.absNorm w.asIdeal ^ e : ℕ) : ℝ) := by
    push_cast; rfl
  rw [h]
  rcases Nat.eq_zero_or_pos (∏ w ∈ Tw.Sd, Ideal.absNorm w.asIdeal ^ e) with h0 | h0
  · left; rw [h0]; simp
  · right; exact_mod_cast h0

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem one_mem (i : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).Fam) :
    (fun _ => (1 : ℂ)) ∈ (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).LenK i 1 := by
  apply Submodule.subset_span
  refine ⟨0, by simp, by simp [len], ?_⟩
  funext g; simp [mono]

theorem int_one : ∫ _ : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).K, (1 : ℂ) ∂(ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).μK = 1 := by
  haveI : ∀ v, IsProbabilityMeasure ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).hμ v) := fun v =>
    ArtinGaloisProofs.CompactGroupHaarGrading.worldOfWeightMass_haar_isProbabilityMeasure T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ v
  haveI : IsProbabilityMeasure (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).μK := by
    unfold TowerWithFamilies.μK; infer_instance
  simp
end

theorem rpow_mul_rpow_le_rpow_neg_one (t : ℝ) (ht : 1 ≤ t) (N r : ℕ) (O M : ℝ) (hN3 : 3 ≤ N) (hr1 : 1 ≤ r) (hrN : r + 1 ≤ N)
    (hM : 3 * |O| + 3 ≤ M) :
    (t ^ N * 1) ^ O * (1 * t ^ (-(r * (N - r) : ℝ))) ^ M ≤ t ^ (-1 : ℝ) := by
  have t0 : 0 < t := by linarith
  rw [mul_one, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul t0.le, ← Real.rpow_mul t0.le, ← Real.rpow_add t0]
  apply Real.rpow_le_rpow_of_exponent_le ht
  have hN : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrN' : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
  have hg : (N : ℝ) - 1 ≤ r * (N - r) := by nlinarith
  have hO := abs_nonneg O
  have hM0 : 0 ≤ M := by linarith
  have h1 : (N : ℝ) * O ≤ N * |O| := mul_le_mul_of_nonneg_left (le_abs_self O) (by linarith)
  have h2 : ((N : ℝ) - 1) * M ≤ r * (N - r) * M := mul_le_mul_of_nonneg_right hg hM0
  nlinarith

theorem c_real (c : ℂ) (h : ∀ η > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ‖c * ρ - 1‖ ≤ η) : c.im = 0 ∧ 0 < c.re := by
  have key : ∀ η > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ |c.re * ρ - 1| ≤ η ∧ |c.im * ρ| ≤ η := by
    intro η hη
    obtain ⟨ρ, h0, h1⟩ := h η hη
    refine ⟨ρ, h0, ?_, ?_⟩
    · have := Complex.abs_re_le_norm (c * ρ - 1)
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
        mul_zero, sub_zero] at this; linarith
    · have := Complex.abs_im_le_norm (c * ρ - 1)
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_im,
        mul_zero, zero_add, sub_zero] at this; linarith
  obtain ⟨ρ, h0, h1, -⟩ := key (1 / 2) (by norm_num)
  have hre : 0 < c.re := by
    by_contra hc; push Not at hc
    have : c.re * ρ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc h0
    have := (abs_le.1 h1).1; linarith
  refine ⟨?_, hre⟩
  by_contra hne
  have hpos : 0 < |c.im| := abs_pos.2 hne
  obtain ⟨ρ, h0, h1, h2⟩ := key (min (1 / 2) (|c.im| / (4 * c.re))) (by positivity)
  have hm1 := min_le_left (1 / 2 : ℝ) (|c.im| / (4 * c.re))
  have hm2 := min_le_right (1 / 2 : ℝ) (|c.im| / (4 * c.re))
  have hlo : 1 / 2 ≤ c.re * ρ := by have := (abs_le.1 h1).1; linarith
  rw [abs_mul, abs_of_nonneg h0] at h2
  have h3 : |c.im| * ρ ≤ |c.im| / (4 * c.re) := le_trans h2 hm2
  rw [le_div_iff₀ (by positivity)] at h3
  nlinarith

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem e1_small (O M₀ : ℝ) (hn : 1 ≤ n) (hM : 2 * |O| + 2 ≤ M₀) (hN : Tw.N = 2 * n + 1) (hTU : PartsDef37 Tw)
    (G : ArtinGalois.AsaiFamilyMasses.GeometricSideData Tw n) (hsp : ArtinGalois.AsaiFamilyMasses.Split T gc G O M₀) : ∀ η > (0 : ℝ), ∃ i : (ArtinGalois.PW.worldOfWeightMass T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩).Fam,
      1 ≤ Tw.T i.1 ∧ ‖∑ τ : (ArtinGalois.PW.worldOfWeightMass T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩).Mem i, G.m i τ - 1‖ ≤ η := by
  intro η hη
  have hO := abs_nonneg O
  obtain ⟨Cs, hCs⟩ := hsp.2 (3 * M₀ / 2) (by linarith) (by linarith)
  have hν : 0 ≤ (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).integralLpNorm 2 (fun _ => 1) := by
    unfold TowerWithFamilies.integralLpNorm
    exact Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  obtain ⟨i, hi⟩ : ∃ i : (ArtinGalois.PW.worldOfWeightMass T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩).Fam,
      max 1 (n * |Cs| * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).integralLpNorm 2 (fun _ => 1) / η + 1) ≤ Tw.T i.1 := hTU _
  have ht1 : 1 ≤ Tw.T i.1 := le_trans (le_max_left _ _) hi
  have ht2 : n * |Cs| * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).integralLpNorm 2 (fun _ => 1) / η ≤ Tw.T i.1 := by
    have := le_trans (le_max_right _ _) hi; linarith
  refine ⟨i, ht1, ?_⟩
  have hsum : ∑ τ : (ArtinGalois.PW.worldOfWeightMass T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩).Mem i, G.m i τ * (fun _ => (1 : ℂ)) ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).ev i τ).2 =
      (∫ g, (fun _ => (1 : ℂ)) g ∂(ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).μK) +
        ∑ r ∈ Finset.Icc 1 n, G.E i r (fun _ => 1) := hsp.1 i 1 _ (one_mem T Tw n gc i)
  simp only [mul_one] at hsum
  rw [hsum, int_one, add_sub_cancel_left]
  have hb : ∀ r ∈ Finset.Icc 1 n, ‖G.E i r (fun _ => 1)‖ ≤
      |Cs| * Tw.T i.1 ^ (-1 : ℝ) * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).integralLpNorm 2 (fun _ => 1) := by
    intro r hr
    have h := hCs i 1 le_rfl (fun _ => 1) (one_mem T Tw n gc i) r hr
    rw [Finset.mem_Icc] at hr
    have he : ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).X i * 1) ^ O * (1 * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).T i ^ (-(r * ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).N - r) : ℝ))) ^ (3 * M₀ / 2) ≤
        (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).T i ^ (-1 : ℝ) :=
      rpow_mul_rpow_le_rpow_neg_one (Tw.T i.1) ht1 (2 * n + 1) r O (3 * M₀ / 2) (by omega) hr.1 (by omega) (by linarith)
    have hT0 : 0 ≤ (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).T i := by show 0 ≤ Tw.T i.1; linarith
    have hP : 0 ≤ ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).X i * 1) ^ O * (1 * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).T i ^ (-(r * ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).N - r) : ℝ))) ^ (3 * M₀ / 2) :=
      mul_nonneg (Real.rpow_nonneg (mul_nonneg (pow_nonneg hT0 _) zero_le_one) _)
        (Real.rpow_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg hT0 _)) _)
    calc ‖G.E i r (fun _ => 1)‖ ≤ Cs * (((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).X i * 1) ^ O *
          (1 * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).T i ^ (-(r * ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).N - r) : ℝ))) ^ (3 * M₀ / 2)) * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).integralLpNorm 2 (fun _ => 1) := by
          exact le_of_le_of_eq h (by ring)
      _ ≤ |Cs| * (((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).X i * 1) ^ O *
          (1 * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).T i ^ (-(r * ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).N - r) : ℝ))) ^ (3 * M₀ / 2)) * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).integralLpNorm 2 (fun _ => 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cs) hP) hν
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (abs_nonneg _)) hν
  calc _ ≤ ∑ r ∈ Finset.Icc 1 n, ‖G.E i r (fun _ => 1)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 n, |Cs| * Tw.T i.1 ^ (-1 : ℝ) * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).integralLpNorm 2 (fun _ => 1) :=
        Finset.sum_le_sum hb
    _ = n * (|Cs| * Tw.T i.1 ^ (-1 : ℝ) * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).integralLpNorm 2 (fun _ => 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
    _ ≤ η := by
        have t0 : 0 < Tw.T i.1 := by linarith
        rw [Real.rpow_neg_one]
        rw [div_le_iff₀ hη] at ht2
        have : n * (|Cs| * (Tw.T i.1)⁻¹ * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).integralLpNorm 2 (fun _ => 1)) =
            (n * |Cs| * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).integralLpNorm 2 (fun _ => 1)) / Tw.T i.1 := by field_simp
        rw [this, div_le_iff₀ t0]; linarith
end

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem x_cauchy (CM : ℝ) (N : ℕ) (hN1 : 1 ≤ N) (CA : ℝ) (hA42 : ArtinGalois.AsaiFamilyMasses.AsaiGrowthBound (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) N CA)
    (hcd : ∀ π, 1 ≤ (ArtinGalois.PW.base T).cond π) : ∀ ε > (0 : ℝ), ∃ K₂ > (0 : ℝ), ∀ t : ℝ, 1 ≤ t →
      ∀ π : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank π = N → (∃ g, ArtinGalois.AsaiFamilyMasses.IsAs (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) (-1) π g) →
      (ArtinGalois.PW.base T).cond π ≤ CM * t ^ N → ‖deriv (ArtinGalois.AsaiFamilyMasses.AsC (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) (-1) π) 0‖ ≤ K₂ * t ^ ε := by
  intro ε hε
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  have he : 0 < ε / (2 * N) := by positivity
  obtain ⟨Ka, hKa⟩ := hA42 (ε / (2 * N)) he
  have hρ0 : 0 < min (1 / (4 * ((N : ℝ) ^ 2 + 1))) (ε / (4 * N * (|CA| + 1))) := by positivity
  have hρ1 := min_le_left (1 / (4 * ((N : ℝ) ^ 2 + 1))) (ε / (4 * N * (|CA| + 1)))
  have hρ2 := min_le_right (1 / (4 * ((N : ℝ) ^ 2 + 1))) (ε / (4 * N * (|CA| + 1)))
  generalize min (1 / (4 * ((N : ℝ) ^ 2 + 1))) (ε / (4 * N * (|CA| + 1))) = ρ at hρ0 hρ1 hρ2
  have hM1 := le_max_left (1 : ℝ) (2 * CM)
  refine ⟨max 1 (2 * CM) ^ (ε / N) * |Ka| * 2 / ρ + 1, by positivity, fun t ht π hr hAs hc => ?_⟩
  have ha := analyticOnNhd_asai_continuation T Tw n gc (-1) π hAs
  rw [hr] at ha
  have hN2 : (0 : ℝ) < 1 / ((N : ℝ) ^ 2 + 1) := by positivity
  have hρq : ρ ≤ 1 / 4 := le_trans hρ1 (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hρN : ρ < 1 / ((N : ℝ) ^ 2 + 1) := by
    have : 1 / (4 * ((N : ℝ) ^ 2 + 1)) < 1 / ((N : ℝ) ^ 2 + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have h2ρ : 2 * ρ ≤ 1 / ((N : ℝ) ^ 2 + 1) := by
    have : 1 / (4 * ((N : ℝ) ^ 2 + 1)) = (1 / ((N : ℝ) ^ 2 + 1)) / 4 := by field_simp
    linarith
  have hd : DiffContOnCl ℂ (ArtinGalois.AsaiFamilyMasses.AsC (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) (-1) π) (Metric.ball 0 ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hρ0.ne']
    intro u hu
    have hu' : ‖u‖ ≤ ρ := by simpa using hu
    have := Complex.abs_re_le_norm u
    refine (ha u ?_).differentiableAt.differentiableWithinAt
    show -1 / ((N : ℝ) ^ 2 + 1) < u.re
    rw [neg_div]; have := (abs_le.1 (le_trans this hu')).1; linarith
  have ht0 : 0 < t := by linarith
  have hb : ∀ u ∈ Metric.sphere (0 : ℂ) ρ, ‖ArtinGalois.AsaiFamilyMasses.AsC (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc) (-1) π u‖ ≤
      max 1 (2 * CM) ^ (ε / N) * |Ka| * 2 * t ^ ε := by
    intro u hu
    have hu' : ‖u‖ = ρ := by simpa using hu
    have hre := Complex.abs_re_le_norm u
    have h2re : ((2 : ℂ) * u).re = 2 * u.re := by simp
    have h2n : ‖(2 : ℂ) * u‖ = 2 * ‖u‖ := by rw [norm_mul]; simp
    have h := hKa (-1) π (le_of_eq hr) ((2 : ℂ) * u)
      (by rw [h2re, neg_div]; have := (abs_le.1 (le_trans hre (le_of_eq hu'))).1; linarith)
      (by rw [h2re]; have := (abs_le.1 (le_trans hre (le_of_eq hu'))).2; linarith)
    have e2 : (2 : ℂ) * u / 2 = u := by ring
    rw [e2] at h
    have hz : ‖(2 : ℂ) * u + 1‖ ≤ 2 := by
      calc _ ≤ ‖(2 : ℂ) * u‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 := by rw [h2n]; simp; linarith
    have hB1 : 1 ≤ (ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * u‖) := by
      have := hcd π; have := norm_nonneg ((2 : ℂ) * u); nlinarith
    have hBU : (ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * u‖) ≤ max 1 (2 * CM) * t ^ N := by
      have h1 : 1 + ‖(2 : ℂ) * u‖ ≤ 2 := by rw [h2n]; linarith
      have := hcd π
      have h3 : 2 * CM * t ^ N ≤ max 1 (2 * CM) * t ^ N :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      nlinarith
    have hmx : max (-((2 : ℂ) * u).re) 0 ≤ 2 * ρ := by
      rw [h2re]; apply max_le _ (by linarith)
      have := (abs_le.1 (le_trans hre (le_of_eq hu'))).1; linarith
    have hca := abs_nonneg CA
    have hp : CA * max (-((2 : ℂ) * u).re) 0 + ε / (2 * N) ≤ ε / N := by
      have h0m : 0 ≤ max (-((2 : ℂ) * u).re) 0 := le_max_right _ _
      have h1 : CA * max (-((2 : ℂ) * u).re) 0 ≤ |CA| * (2 * ρ) :=
        le_trans (mul_le_mul_of_nonneg_right (le_abs_self CA) h0m) (mul_le_mul_of_nonneg_left hmx hca)
      have h2 : |CA| * (2 * ρ) ≤ ε / (2 * N) := by
        have : ρ * (4 * N * (|CA| + 1)) ≤ ε := by rw [le_div_iff₀ (by positivity)] at hρ2; exact hρ2
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have : ε / (2 * N) + ε / (2 * N) = ε / N := by field_simp; ring
      linarith
    have hq := q_bd _ _ _ _ hB1 hBU hp (by positivity)
    have hsplit : (max 1 (2 * CM) * t ^ N) ^ (ε / N) = max 1 (2 * CM) ^ (ε / N) * t ^ ε := by
      rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 2; field_simp
    rw [hsplit] at hq
    have hQ0 : 0 ≤ ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * u‖)) ^
        (CA * max (-((2 : ℂ) * u).re) 0 + ε / (2 * N)) := Real.rpow_nonneg (by linarith) _
    calc _ ≤ Ka * ‖(2 : ℂ) * u + 1‖ * ((ArtinGalois.PW.base T).cond π * (1 + ‖(2 : ℂ) * u‖)) ^
          (CA * max (-((2 : ℂ) * u).re) 0 + ε / (2 * N)) := h
      _ ≤ |Ka| * 2 * (max 1 (2 * CM) ^ (ε / N) * t ^ ε) :=
          mul_le_mul (mul_le_mul (le_abs_self Ka) hz (norm_nonneg _) (abs_nonneg _)) hq hQ0 (by positivity)
      _ = _ := by ring
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hd hb
  calc _ ≤ max 1 (2 * CM) ^ (ε / N) * |Ka| * 2 * t ^ ε / ρ := hc
    _ ≤ _ := by
      rw [div_le_iff₀ hρ0]
      have : 0 ≤ t ^ ε := by positivity
      have : 0 ≤ max 1 (2 * CM) ^ (ε / N) * |Ka| * 2 * t ^ ε := by positivity
      field_simp
      nlinarith
end

theorem pMass : PMass := by
  intro hH k k' L K _ _ _ _ hS T hb gc₀ n O M₀ hn hM Tw hN G hsp hms
  obtain ⟨hA, hP⟩ := hH
  obtain ⟨c, CM, hCM, hM'⟩ := hms
  choose π b x hπn hcond hdat hb1 hb2 hx0 hAs0 hder hmc using hM'
  have hT0 : ∀ i : ArtinGalois.PW.Fam Tw, 0 ≤ Tw.T i.1 := fun i => by
    rcases T_cases Tw i.1 with h | h <;> linarith
  have hbnn : ∀ i τ, 0 ≤ b i τ := fun i τ =>
    le_trans (mul_nonneg (inv_nonneg.2 hCM.le) (Real.rpow_nonneg (hT0 i) _)) (hb1 i τ)
  have hreal : PartsDef37 Tw → c.im = 0 ∧ 0 < c.re := fun hTU => c_real c (fun η hη => by
    obtain ⟨i, -, hi⟩ := e1_small T Tw n gc₀ O M₀ hn hM hN hTU G hsp η hη
    refine ⟨∑ τ : (ArtinGalois.PW.worldOfWeightMass T Tw n gc₀ ⟨fun _ _ _ => 0, fun _ _ => 0⟩).Mem i, b i τ / x i τ,
      Finset.sum_nonneg (fun τ _ => div_nonneg (hbnn i τ) (hx0 i τ).le), ?_⟩
    have hs : ∑ τ : (ArtinGalois.PW.worldOfWeightMass T Tw n gc₀ ⟨fun _ _ _ => 0, fun _ _ => 0⟩).Mem i, G.m i τ =
        c * ((∑ τ : (ArtinGalois.PW.worldOfWeightMass T Tw n gc₀ ⟨fun _ _ _ => 0, fun _ _ => 0⟩).Mem i, b i τ / x i τ : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      have hx : (x i τ : ℂ) ≠ 0 := by exact_mod_cast (hx0 i τ).ne'
      field_simp
      linear_combination hmc i τ
    rw [← hs]; exact hi)
  obtain ⟨c', hc'def⟩ : ∃ c' : ℝ, c' = if PartsDef37 Tw then c.re else 1 := ⟨_, rfl⟩
  have hc' : 0 < c' := by
    rw [hc'def]; split_ifs with h
    · exact (hreal h).2
    · norm_num
  have hpos : ∀ i τ, 0 ≤ c' * b i τ / x i τ := fun i τ =>
    div_nonneg (mul_nonneg hc'.le (hbnn i τ)) (hx0 i τ).le
  refine ⟨fun i τ => c' * b i τ / x i τ, hpos, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨⟨CA, hCA⟩, -⟩ := hP (2 * n + 1) (2 * n + 1) le_rfl k k' L K hS T gc₀ hb
    obtain ⟨A₀, hA4⟩ := hA.a4 k k' L K hS T hb
    obtain ⟨C4, -, h4⟩ := hA4 A₀ le_rfl
    have hcd : ∀ π, 1 ≤ (ArtinGalois.PW.base T).cond π := fun π =>
      ((h4 1 Tw n gc₀ ⟨fun _ _ _ => 0, fun _ _ => 0⟩).rank π).2
    obtain ⟨K₂, hK₂, hxb⟩ := x_cauchy T Tw n gc₀ CM (2 * n + 1) (by omega) CA (hCA Tw n) hcd ε hε
    refine ⟨c' / (CM * K₂), by positivity, fun i τ => ?_⟩
    have hNN : (((Tw.N * (Tw.N - 1) : ℕ)) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) - 1) := by
      rw [hN, Nat.cast_mul, Nat.cast_sub (by omega)]; simp
    have hA0 : (0 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) - 1) / 4 := by
      have : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
      positivity
    rw [hNN]
    rcases T_cases Tw i.1 with h0 | h1
    · rw [h0, Real.zero_rpow (by linarith), mul_zero]; exact hpos i τ
    · have ht0 : 0 < Tw.T i.1 := by linarith
      have hxle : x i τ ≤ K₂ * Tw.T i.1 ^ ε := by
        have h := hxb (Tw.T i.1) h1 (π i τ) (hπn i τ)
          (hA.as k k' L K hS T gc₀ hb Tw n (-1) (π i τ)).1 (hcond i τ)
        rw [hder i τ] at h
        simpa [abs_of_pos (hx0 i τ)] using h
      have hb' : CM⁻¹ * Tw.T i.1 ^ (-(((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) - 1) / 4)) ≤ b i τ := hb1 i τ
      have hP0 : 0 ≤ CM⁻¹ * Tw.T i.1 ^ (-(((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) - 1) / 4)) := by
        positivity
      have htε : 0 < Tw.T i.1 ^ ε := by positivity
      rw [Real.rpow_sub ht0]
      show c' / (CM * K₂) * (Tw.T i.1 ^ (-(((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) - 1) / 4)) / Tw.T i.1 ^ ε) ≤
        c' * b i τ / x i τ
      have hK0 : 0 < K₂ * Tw.T i.1 ^ ε := mul_pos hK₂ htε
      have e : c' / (CM * K₂) * (Tw.T i.1 ^ (-(((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) - 1) / 4)) /
          Tw.T i.1 ^ ε) = c' * (CM⁻¹ * Tw.T i.1 ^ (-(((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) - 1) / 4))) /
          (K₂ * Tw.T i.1 ^ ε) := by
        field_simp
      rw [e, div_le_div_iff₀ hK0 (hx0 i τ)]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hc'.le) (hx0 i τ).le
      have h2 := mul_le_mul_of_nonneg_left hxle (mul_nonneg hc'.le (hbnn i τ))
      linarith
  · intro hU gc
    refine ⟨(c' : ℂ), CM, hCM, fun i τ => ⟨π i τ, b i τ, x i τ, hπn i τ, hcond i τ, hdat i τ, hb1 i τ, hb2 i τ,
      hx0 i τ, hAs0 i τ, hder i τ, ?_⟩⟩
    show ((c' * b i τ / x i τ : ℝ) : ℂ) * x i τ = c' * b i τ
    have hx : (x i τ : ℂ) ≠ 0 := by exact_mod_cast (hx0 i τ).ne'
    push_cast
    field_simp
  · intro hTU i τ
    obtain ⟨him, hre⟩ := hreal hTU
    have hcc : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hc'v : c' = c.re := by rw [hc'def, if_pos hTU]
    have hx : (x i τ : ℂ) ≠ 0 := by exact_mod_cast (hx0 i τ).ne'
    show G.m i τ = ((c' * b i τ / x i τ : ℝ) : ℂ)
    rw [hc'v]
    push_cast
    rw [← hcc]
    field_simp
    linear_combination hmc i τ
end ArtinGaloisProofs.a12_fin5z
