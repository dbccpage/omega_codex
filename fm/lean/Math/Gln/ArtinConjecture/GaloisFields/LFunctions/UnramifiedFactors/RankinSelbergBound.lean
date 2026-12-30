import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.ConjugateCoefficients
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology NumberField
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses

def RankinSelbergUnramifiedBound (n : ℕ) : ℝ := (2 * n + 1 : ℝ) * dyadicGeometricBound (1 / 2) + (2 * n + 1 : ℝ) ^ 2 * dyadicGeometricBound 1

section one
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
  (hax : (base T).toPlaces.HasBoundedNormMultiplicity) (i : ArtinGalois.PW.Fam Tw) (τ : ArtinGalois.PW.Mem Tw i) (π : (base T).Form)
  (hm : Match T gc Tw n i τ π) (v : (base T).V) (hv : v ∉ (W0 T Tw n gc).S)
include hax hm hv

theorem sq_bd (p : (base T).P) (hp : pl p = v) :
    ‖(base T).dat π p‖ * ‖(base T).dat π (bar p)‖ ≤ (2 * n + 1 : ℝ) ^ 2 * (nm p : ℝ) ^ (-(1 : ℝ)) := by
  have hp' : pl (bar p) = v := by rw [place_conjugate₂]; exact hp
  have h1 := dat_bd T Tw n gc hax i τ π hm v hv p hp
  have h2 := dat_bd T Tw n gc hax i τ π hm v hv (bar p) hp'
  rw [primeNorm_conjugate] at h2
  have hq : 1 < (base T).q (pl p) := by have := hax.1 (pl p); omega
  have hn := primeNorm_pos_of_one_lt_card p hq
  calc _ ≤ ((2 * n + 1 : ℝ) * (nm p : ℝ) ^ (-(1 / 2 : ℝ))) * ((2 * n + 1 : ℝ) * (nm p : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (2 * n + 1 : ℝ) ^ 2 * ((nm p : ℝ) ^ (-(1 / 2 : ℝ)) * (nm p : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hn]; norm_num

theorem sq_bd' (p : (base T).P) (hp : pl p = v) :
    ‖(base T).dat π p‖ * ‖(base T).dat π p‖ ≤ (2 * n + 1 : ℝ) ^ 2 * (nm p : ℝ) ^ (-(1 : ℝ)) := by
  have h1 := dat_bd T Tw n gc hax i τ π hm v hv p hp
  have hq : 1 < (base T).q (pl p) := by have := hax.1 (pl p); omega
  have hn := primeNorm_pos_of_one_lt_card p hq
  calc _ ≤ ((2 * n + 1 : ℝ) * (nm p : ℝ) ^ (-(1 / 2 : ℝ))) * ((2 * n + 1 : ℝ) * (nm p : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul h1 h1 (norm_nonneg _) (by positivity)
    _ = (2 * n + 1 : ℝ) ^ 2 * ((nm p : ℝ) ^ (-(1 / 2 : ℝ)) * (nm p : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hn]; norm_num

theorem norm_localRankinSelbergLAtOne_eq_exp : ∃ y : ℝ, |y| ≤ RankinSelbergUnramifiedBound n ∧ ‖ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.localRankinSelbergLAtOne (base T) v π‖ = Real.exp y := by
  have hq : 2 ≤ (base T).q v := hax.1 v
  have e1 : ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.localRankinSelbergLAtOne (base T) v π = exp (evD ((base T).dat π) v 0) := by
    have := D_fib ((base T).dat π) v 0
    rw [sh_zero] at this
    unfold ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.localRankinSelbergLAtOne; exact this
  have e2 : evD ((base T).dat π) v 0 =
      ∑' p, (if pl p = v then (base T).dat π p * conj ((base T).dat π p) else 0) := by
    unfold evD; rw [sh_zero]
  obtain ⟨y, hy, hyb⟩ := real_tsum (fun p => if pl p = v then (base T).dat π p * conj ((base T).dat π p) else 0)
    (fun p => by
      split_ifs
      · rw [map_mul, Complex.conj_conj, mul_comm]
      · simp)
    (fun p => if pl p = v then (2 * n + 1 : ℝ) ^ 2 * (nm p : ℝ) ^ (-(1 : ℝ)) else 0)
    (summable_fibre_mul_nm_rpow_neg v hq _ 1 one_pos)
    (fun p => by
      split_ifs with hp
      · rw [norm_mul, Complex.norm_conj]; exact sq_bd' T Tw n gc hax i τ π hm v hv p hp
      · simp)
  refine ⟨y, hyb.trans ((bd_fib_tsum v hq _ 1 (by positivity) one_pos).trans ?_), ?_⟩
  · have h1 := dyadicGeometricBound_pos (1 / 2) (by norm_num)
    unfold RankinSelbergUnramifiedBound dyadicGeometricBound at *
    nlinarith [h1]
  · rw [e1, e2, hy, Complex.norm_exp_ofReal]

end one

end ArtinGaloisProofs.MeanTestUnramified
