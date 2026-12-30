import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.RankinSelbergBound
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology NumberField
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses

theorem conjugate_eq_self_of_not_split {B : Base} (p : B.P) (h : ¬ B.split (pl p)) : bar p = p := by
  obtain ⟨⟨v, b, m⟩, hp⟩ := p
  have h' : ¬ B.split v := h
  simp [bar, h'] <;> rfl

section one
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
  (hax : (base T).toPlaces.HasBoundedNormMultiplicity) (i : ArtinGalois.PW.Fam Tw) (τ : ArtinGalois.PW.Mem Tw i) (π : (base T).Form)
  (hm : Match T gc Tw n i τ π) (v : (base T).V) (hv : v ∉ (W0 T Tw n gc).S)
include hax hm hv

theorem mu_conj (p : (base T).P) : conj (mu p) = mu p := by
  unfold mu; split_ifs <;> simp

theorem localAsai_eq_exp_bounded : ∃ x : ℝ, |x| ≤ RankinSelbergUnramifiedBound n ∧ ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.lAs (base T) v π = ((Real.exp x : ℝ) : ℂ) := by
  have hq : 2 ≤ (base T).q v := hax.1 v
  have e1 : ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.lAs (base T) v π = exp (evA 1 ((base T).dat π) v 0) := by
    have := asaiProduct_fibre_eq_exp 1 ((base T).dat π) v 0
    rw [sh_zero] at this
    unfold ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.lAs; exact this
  obtain ⟨x1, hx1, hx1b⟩ := real_tsum
    (fun p => if pl p = v then mu p * (base T).dat π p / (Real.sqrt (deg p) : ℂ) else 0)
    (fun p => by
      by_cases hp : pl p = v
      · rw [if_pos hp]
        by_cases hs : (base T).split v
        · have : mu p = 0 := by
            unfold mu; rw [if_neg]; rintro ⟨h1, _⟩; exact h1 (by rw [hp]; exact hs)
          rw [this]; simp
        · rw [map_div₀, map_mul, dat_real T Tw n gc hax i τ π hm v hv p hp hs, Complex.conj_ofReal, mu_conj T Tw n gc hax i τ π hm v hv]
      · rw [if_neg hp, map_zero])
    (fun p => if pl p = v then (2 * n + 1 : ℝ) * (nm p : ℝ) ^ (-(1 / 2 : ℝ)) else 0)
    (summable_fibre_mul_nm_rpow_neg v hq _ _ (by norm_num))
    (fun p => by
      by_cases hp : pl p = v
      · rw [if_pos hp, if_pos hp, norm_div, norm_mul]
        calc ‖mu p‖ * ‖(base T).dat π p‖ / ‖(Real.sqrt (deg p) : ℂ)‖ ≤ ‖mu p‖ * ‖(base T).dat π p‖ :=
              div_le_self (by positivity) (sqrt_deg_norm p)
          _ ≤ 1 * ‖(base T).dat π p‖ := mul_le_mul_of_nonneg_right (mu_norm p) (norm_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact dat_bd T Tw n gc hax i τ π hm v hv p hp
      · rw [if_neg hp, if_neg hp, norm_zero])
  obtain ⟨x2, hx2, hx2b⟩ := real_tsum
    (fun p => if pl p = v then (base T).dat π p * (base T).dat π (bar p) else 0)
    (fun p => by
      by_cases hp : pl p = v
      · rw [if_pos hp]
        by_cases hs : (base T).split v
        · rw [dat_bar T Tw n gc hax i τ π hm v hv p hp hs, map_mul, Complex.conj_conj, mul_comm]
        · have hb : bar p = p := conjugate_eq_self_of_not_split p (by rw [hp]; exact hs)
          rw [hb, map_mul, dat_real T Tw n gc hax i τ π hm v hv p hp hs]
      · rw [if_neg hp, map_zero])
    (fun p => if pl p = v then (2 * n + 1 : ℝ) ^ 2 * (nm p : ℝ) ^ (-(1 : ℝ)) else 0)
    (summable_fibre_mul_nm_rpow_neg v hq _ 1 one_pos)
    (fun p => by
      by_cases hp : pl p = v
      · rw [if_pos hp, if_pos hp, norm_mul]; exact sq_bd T Tw n gc hax i τ π hm v hv p hp
      · rw [if_neg hp, if_neg hp, norm_zero])
  refine ⟨x1 + x2 / 2, ?_, ?_⟩
  · have t1 := bd_fib_tsum v hq (2 * n + 1 : ℝ) (1 / 2) (by positivity) (by norm_num)
    have t2 := bd_fib_tsum v hq ((2 * n + 1 : ℝ) ^ 2) 1 (by positivity) one_pos
    have hb1 := dyadicGeometricBound_pos 1 one_pos
    have ha : |x1 + x2 / 2| ≤ |x1| + |x2| / 2 := by
      calc |x1 + x2 / 2| ≤ |x1| + |x2 / 2| := abs_add_le _ _
        _ = |x1| + |x2| / 2 := by rw [abs_div, abs_two]
    unfold RankinSelbergUnramifiedBound
    unfold dyadicGeometricBound at t1 t2 hb1
    unfold dyadicGeometricBound
    have : 0 ≤ (2 * n + 1 : ℝ) ^ 2 * (2 * (1 - (2 : ℝ) ^ (-(1 : ℝ)))⁻¹) := by positivity
    linarith
  · rw [e1]
    unfold evA ev1 ev2
    simp only [sh_zero]
    rw [hx1, hx2, Complex.ofReal_exp]
    congr 1
    push_cast
    ring

end one

theorem localFactor_bound : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights.LBd := by
  intro hPl
  unfold ForallTwistData
  intro k i1 i2 k' L K i3 i4 hS T gc hB n Tw hN
  refine ⟨Real.exp (RankinSelbergUnramifiedBound n), Real.exp_pos _, fun i τ π hm v hv => ?_⟩
  obtain ⟨x, hx, hxe⟩ := localAsai_eq_exp_bounded T Tw n gc (hPl k) i τ π hm v hv
  obtain ⟨y, hy, hye⟩ := norm_localRankinSelbergLAtOne_eq_exp T Tw n gc (hPl k) i τ π hm v hv
  have hx1 := neg_abs_le x
  have hx2 := le_abs_self x
  have hy1 := neg_abs_le y
  have hy2 := le_abs_self y
  rw [← Real.exp_neg]
  refine ⟨⟨Real.exp x, Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith), hxe⟩, ?_, ?_⟩
  · rw [hye]; exact Real.exp_le_exp.mpr (by linarith)
  · rw [hye]; exact Real.exp_le_exp.mpr (by linarith)

end ArtinGaloisProofs.MeanTestUnramified
