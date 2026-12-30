import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.SeriesSplitting
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem cont_fac (U : Set ℂ) (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U) (Q : ℂ → Prop)
    (hV : IsOpen {u | Q u}) (z1 : ℂ) (hz1 : Q z1) (hz1U : z1 ∈ U) (fS fSg E : ℂ → ℂ) (hE : DifferentiableOn ℂ E U)
    (hEx : ∀ u, Q u → fS u = fSg u * exp (E u)) :
    (if h : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ ∀ u, Q u → G u = fS u then h.choose else 0) 0 =
      (if h : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ ∀ u, Q u → G u = fSg u then h.choose else 0) 0 * exp (E 0) := by
  have hEa : AnalyticOnNhd ℂ (fun u => exp (E u)) U := (hE.cexp).analyticOnNhd hUo
  have hEi : AnalyticOnNhd ℂ (fun u => exp (-E u)) U := (hE.neg.cexp).analyticOnNhd hUo
  by_cases hS : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ ∀ u, Q u → G u = fS u
  · have hSg : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ ∀ u, Q u → G u = fSg u := by
      refine ⟨fun u => hS.choose u * exp (-E u), hS.choose_spec.1.mul hEi, fun u hu => ?_⟩
      show hS.choose u * exp (-E u) = fSg u
      rw [hS.choose_spec.2 u hu, hEx u hu, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [dif_pos hS, dif_pos hSg]
    have heq : Set.EqOn hSg.choose (fun u => hS.choose u * exp (-E u)) U := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hSg.choose_spec.1 (hS.choose_spec.1.mul hEi) hUc hz1U ?_
      filter_upwards [hV.mem_nhds hz1] with u hu
      rw [hSg.choose_spec.2 u hu, hS.choose_spec.2 u hu, hEx u hu, mul_assoc, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, mul_one]
    rw [heq h0, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · have hSg : ¬ ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ ∀ u, Q u → G u = fSg u := by
      rintro ⟨G, hG1, hG2⟩
      exact hS ⟨fun u => G u * exp (E u), hG1.mul hEa, fun u hu => by
        show G u * exp (E u) = fS u
        rw [hG2 u hu, hEx u hu]⟩
    rw [dif_neg hS, dif_neg hSg]
    simp

variable {B : Base}

theorem primeNorm_pos_of_one_lt_card (p : B.P) (hq : 1 < B.q (pl p)) : (0 : ℝ) < (nm p : ℝ) := by
  have := one_le_primeNorm_of_one_lt_card p hq; linarith

theorem norm_sh (a : B.P → ℂ) (u : ℂ) (p : B.P) (hq : 1 < B.q (pl p)) :
    ‖sh a u p‖ = ‖a p‖ * (nm p : ℝ) ^ (-u.re) := by
  unfold sh
  have hn : 0 < nm p := by exact_mod_cast primeNorm_pos_of_one_lt_card p hq
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]

theorem sh_bd (a : B.P → ℂ) (K θ : ℝ) (hb : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-θ)) (u : ℂ) (p : B.P)
    (hq : 1 < B.q (pl p)) : ‖sh a u p‖ ≤ K * (nm p : ℝ) ^ (-θ - u.re) := by
  rw [norm_sh a u p hq]
  have hn := primeNorm_pos_of_one_lt_card p hq
  rw [sub_eq_add_neg, Real.rpow_add hn, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb p) (Real.rpow_nonneg hn.le _)

theorem sh_diff (a : B.P → ℂ) (p : B.P) (hq : 1 < B.q (pl p)) : Differentiable ℂ (fun u => sh a u p) := by
  unfold sh
  have hn : (nm p : ℂ) ≠ 0 := by exact_mod_cast (primeNorm_pos_of_one_lt_card p hq).ne'
  exact (differentiable_const _).mul (differentiable_neg.const_cpow (Or.inl hn))

end ArtinGaloisProofs.MeanTestUnramified

namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses
variable {B : Base}

def ev1 (a : B.P → ℂ) (v : B.V) (u : ℂ) : ℂ := ∑' p, (if pl p = v then mu p * sh a u p / (Real.sqrt (deg p) : ℂ) else 0)
def ev2 (a : B.P → ℂ) (v : B.V) (u : ℂ) : ℂ := ∑' p, (if pl p = v then sh a u p * sh a u (bar p) else 0)
def evA (c : ℤˣ) (a : B.P → ℂ) (v : B.V) (u : ℂ) : ℂ := ((c : ℤ) : ℂ) * ev1 a v u + ev2 a v u / 2
def evD (a : B.P → ℂ) (v : B.V) (z : ℂ) : ℂ := ∑' p, (if pl p = v then sh a z p * conj (a p) else 0)

theorem asaiProduct_fibre_eq_exp (c : ℤˣ) (a : B.P → ℂ) (v : B.V) (u : ℂ) :
    Apm c (sh (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a) u) = exp (evA c a v u) := by
  unfold Apm pr evA ev1 ev2; simp only [linearTerm_fibre_eq_ite, fib_term2]

theorem D_fib (a : B.P → ℂ) (v : B.V) (z : ℂ) :
    D (sh (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a) z) (st (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a)) = exp (evD a v z) := by
  unfold D pr evD; simp only [hermitianTerm_fibre_eq_ite]

theorem sh_zero (a : B.P → ℂ) : sh a 0 = a := by
  funext p; simp [sh]

theorem mu_norm (p : B.P) : ‖mu p‖ ≤ 1 := by
  unfold mu; split_ifs <;> simp

theorem sqrt_deg_norm (p : B.P) : 1 ≤ ‖(Real.sqrt (deg p) : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have : (1 : ℝ) ≤ (deg p : ℝ) := by
    unfold deg; exact_mod_cast (PNat.pos _)
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt this

section bounds
variable (a : B.P → ℂ) (K θ : ℝ) (hK : 0 ≤ K) (hb : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-θ)) (v : B.V) (hq : 1 < B.q v)
include hK hb hq

theorem bd1 (p : B.P) (u : ℂ) :
    ‖(if pl p = v then mu p * sh a u p / (Real.sqrt (deg p) : ℂ) else 0)‖ ≤
      if pl p = v then K * (nm p : ℝ) ^ (-(1 * (u.re - -θ))) else 0 := by
  by_cases hp : pl p = v
  · rw [if_pos hp, if_pos hp]
    have hq' : 1 < B.q (pl p) := hp ▸ hq
    rw [norm_div, norm_mul]
    have e : -(1 * (u.re - -θ)) = -θ - u.re := by ring
    rw [e]
    calc ‖mu p‖ * ‖sh a u p‖ / ‖(Real.sqrt (deg p) : ℂ)‖ ≤ ‖mu p‖ * ‖sh a u p‖ :=
          div_le_self (by positivity) (sqrt_deg_norm p)
      _ ≤ 1 * ‖sh a u p‖ := mul_le_mul_of_nonneg_right (mu_norm p) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact sh_bd a K θ hb u p hq'
  · rw [if_neg hp, if_neg hp, norm_zero]

theorem bd2 (p : B.P) (u : ℂ) :
    ‖(if pl p = v then sh a u p * sh a u (bar p) else 0)‖ ≤
      if pl p = v then (K * K) * (nm p : ℝ) ^ (-(2 * (u.re - -θ))) else 0 := by
  by_cases hp : pl p = v
  · rw [if_pos hp, if_pos hp]
    have hq' : 1 < B.q (pl p) := hp ▸ hq
    have hq'' : 1 < B.q (pl (bar p)) := by rw [place_conjugate₂]; exact hq'
    have hn := primeNorm_pos_of_one_lt_card p hq'
    have h1 := sh_bd a K θ hb u p hq'
    have h2 := sh_bd a K θ hb u (bar p) hq''
    rw [primeNorm_conjugate] at h2
    rw [norm_mul]
    calc ‖sh a u p‖ * ‖sh a u (bar p)‖ ≤ (K * (nm p : ℝ) ^ (-θ - u.re)) * (K * (nm p : ℝ) ^ (-θ - u.re)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hK (Real.rpow_nonneg hn.le _))
      _ = (K * K) * (nm p : ℝ) ^ ((-θ - u.re) + (-θ - u.re)) := by rw [Real.rpow_add hn]; ring
      _ = _ := by congr 2; ring
  · rw [if_neg hp, if_neg hp, norm_zero]

theorem bdD (p : B.P) (z : ℂ) :
    ‖(if pl p = v then sh a z p * conj (a p) else 0)‖ ≤
      if pl p = v then (K * K) * (nm p : ℝ) ^ (-(1 * (z.re - -(2 * θ)))) else 0 := by
  by_cases hp : pl p = v
  · rw [if_pos hp, if_pos hp]
    have hq' : 1 < B.q (pl p) := hp ▸ hq
    have hn := primeNorm_pos_of_one_lt_card p hq'
    have h1 := sh_bd a K θ hb z p hq'
    rw [norm_mul, Complex.norm_conj]
    calc ‖sh a z p‖ * ‖a p‖ ≤ (K * (nm p : ℝ) ^ (-θ - z.re)) * (K * (nm p : ℝ) ^ (-θ)) :=
          mul_le_mul h1 (hb p) (norm_nonneg _) (mul_nonneg hK (Real.rpow_nonneg hn.le _))
      _ = (K * K) * (nm p : ℝ) ^ ((-θ - z.re) + (-θ)) := by rw [Real.rpow_add hn]; ring
      _ = _ := by congr 2; ring
  · rw [if_neg hp, if_neg hp, norm_zero]

theorem differentiable_fibre_linearTerm (p : B.P) : Differentiable ℂ (fun u => if pl p = v then mu p * sh a u p / (Real.sqrt (deg p) : ℂ) else 0) := by
  by_cases hp : pl p = v
  · simp only [if_pos hp]
    exact ((differentiable_const _).mul (sh_diff a p (hp ▸ hq))).div_const _
  · simp only [if_neg hp]; exact differentiable_const _

theorem differentiable_fibre_quadraticTerm (p : B.P) : Differentiable ℂ (fun u => if pl p = v then sh a u p * sh a u (bar p) else 0) := by
  by_cases hp : pl p = v
  · simp only [if_pos hp]
    have hq' : 1 < B.q (pl p) := hp ▸ hq
    exact (sh_diff a p hq').mul (sh_diff a (bar p) (by rw [place_conjugate₂]; exact hq'))
  · simp only [if_neg hp]; exact differentiable_const _

theorem differentiable_fibre_hermitianTerm (p : B.P) : Differentiable ℂ (fun z => if pl p = v then sh a z p * conj (a p) else 0) := by
  by_cases hp : pl p = v
  · simp only [if_pos hp]
    exact (sh_diff a p (hp ▸ hq)).mul (differentiable_const _)
  · simp only [if_neg hp]; exact differentiable_const _

theorem differentiableOn_localAsaiExponent (c : ℤˣ) : DifferentiableOn ℂ (evA c a v) {u | -θ < u.re} := by
  have d1 := diff_F v hq (-θ) K 1 hK one_pos _ (differentiable_fibre_linearTerm a K θ hK hb v hq) (fun p u _ => bd1 a K θ hK hb v hq p u)
  have d2 := diff_F v hq (-θ) (K * K) 2 (mul_nonneg hK hK) two_pos _ (differentiable_fibre_quadraticTerm a K θ hK hb v hq)
    (fun p u _ => bd2 a K θ hK hb v hq p u)
  exact (d1.const_mul _).add (d2.div_const 2)

theorem differentiableOn_localRankinSelbergExponent : DifferentiableOn ℂ (evD a v) {z | -(2 * θ) < z.re} :=
  diff_F v hq (-(2 * θ)) (K * K) 1 (mul_nonneg hK hK) one_pos _ (differentiable_fibre_hermitianTerm a K θ hK hb v hq)
    (fun p u _ => bdD a K θ hK hb v hq p u)

theorem summable_fibre_linearTerm (u : ℂ) (hu : -θ < u.re) :
    Summable (fun p => if pl p = v then mu p * sh a u p / (Real.sqrt (deg p) : ℂ) else 0) :=
  summable_fibre_series_of_bound v hq (-θ) K 1 one_pos _ (fun p u _ => bd1 a K θ hK hb v hq p u) u hu

theorem summable_fibre_quadraticTerm (u : ℂ) (hu : -θ < u.re) :
    Summable (fun p => if pl p = v then sh a u p * sh a u (bar p) else 0) :=
  summable_fibre_series_of_bound v hq (-θ) (K * K) 2 two_pos _ (fun p u _ => bd2 a K θ hK hb v hq p u) u hu

theorem summable_fibre_hermitianTerm (z : ℂ) (hz : -(2 * θ) < z.re) :
    Summable (fun p => if pl p = v then sh a z p * conj (a p) else 0) :=
  summable_fibre_series_of_bound v hq (-(2 * θ)) (K * K) 1 one_pos _ (fun p u _ => bdD a K θ hK hb v hq p u) z hz
end bounds

end ArtinGaloisProofs.MeanTestUnramified
