import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.FibreSumBound
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology NumberField
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses

def dyadicGeometricBound (ε : ℝ) : ℝ := 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹

theorem dyadicGeometricBound_pos (ε : ℝ) (hε : 0 < ε) : 0 < dyadicGeometricBound ε := by
  unfold dyadicGeometricBound
  have : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have : 0 < 1 - (2 : ℝ) ^ (-ε) := by linarith
  positivity

section one
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
  (hax : (base T).toPlaces.HasBoundedNormMultiplicity) (i : ArtinGalois.PW.Fam Tw) (τ : ArtinGalois.PW.Mem Tw i) (π : (base T).Form)
  (hm : Match T gc Tw n i τ π) (v : (base T).V) (hv : v ∉ (W0 T Tw n gc).S)
include hax hm hv

theorem dat_eq (p : (base T).P) (hp : pl p = v) :
    (base T).dat π p = (W0 T Tw n gc).tracePowerAtPrime i p ((W0 T Tw n gc).ev i τ).2 / (Real.sqrt (deg p * nm p) : ℂ) := by
  have hpS : pl p ∉ (W0 T Tw n gc).S := by rw [hp]; exact hv
  have h := hm.2 p hpS
  have e : (W0 T Tw n gc).dat π p = (base T).dat π p := by
    unfold TowerWithFamilies.dat off; exact if_neg hpS
  rw [e] at h; exact h

theorem dat_bd (p : (base T).P) (hp : pl p = v) :
    ‖(base T).dat π p‖ ≤ (2 * n + 1 : ℝ) * (nm p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [dat_eq T Tw n gc hax i τ π hm v hv p hp, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hq : 1 < (base T).q (pl p) := by have := hax.1 (pl p); omega
  have hn := primeNorm_pos_of_one_lt_card p hq
  have hd : (1 : ℝ) ≤ (deg p : ℝ) := by unfold deg; exact_mod_cast PNat.pos _
  have hs1 : Real.sqrt (nm p) ≤ Real.sqrt (deg p * nm p) := Real.sqrt_le_sqrt (by nlinarith)
  have hs0 : 0 < Real.sqrt (nm p) := Real.sqrt_pos.mpr hn
  have ht := norm_tracePower_le_rank (W0 T Tw n gc) i p ((W0 T Tw n gc).ev i τ).2
  have e : (nm p : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (nm p))⁻¹ := by
    rw [Real.rpow_neg hn.le, Real.sqrt_eq_rpow]
  rw [e, ← div_eq_mul_inv]
  have htn : ‖(W0 T Tw n gc).tracePowerAtPrime i p ((W0 T Tw n gc).ev i τ).2‖ ≤ (2 * n + 1 : ℝ) := by
    have : ((W0 T Tw n gc).n : ℝ) = n := rfl
    simpa [this] using ht
  calc _ ≤ (2 * n + 1 : ℝ) / Real.sqrt (deg p * nm p) := div_le_div_of_nonneg_right htn (Real.sqrt_nonneg _)
    _ ≤ (2 * n + 1 : ℝ) / Real.sqrt (nm p) := div_le_div_of_nonneg_left (by positivity) hs0 hs1

theorem dat_real (p : (base T).P) (hp : pl p = v) (hs : ¬ (base T).split v) :
    conj ((base T).dat π p) = (base T).dat π p := by
  rw [dat_eq T Tw n gc hax i τ π hm v hv p hp, map_div₀, Complex.conj_ofReal]
  rw [conj_trp_eq_self_of_inert T Tw n gc i τ p (by rw [hp]; exact hs)]

theorem dat_bar (p : (base T).P) (hp : pl p = v) (hs : (base T).split v) :
    (base T).dat π (bar p) = conj ((base T).dat π p) := by
  have hp' : pl (bar p) = v := by rw [place_conjugate₂]; exact hp
  rw [dat_eq T Tw n gc hax i τ π hm v hv (bar p) hp', dat_eq T Tw n gc hax i τ π hm v hv p hp, map_div₀,
    Complex.conj_ofReal, tracePower_conjugate_of_split (W0 T Tw n gc) (show (W0 T Tw n gc).Fam from i) p ((W0 T Tw n gc).ev i τ).2
      (by rw [hp]; exact hs), deg_bar, primeNorm_conjugate]

end one

end ArtinGaloisProofs.MeanTestUnramified
