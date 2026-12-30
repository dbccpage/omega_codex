import Gln.ArtinConjecture.GaloisFields.LFunctions.LaplaceContinuation.AsaiBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.LaplaceContinuation.IntegrableDecay
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.a12_s3
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.PW

theorem rpow_three_halves_le_sq_div_eight_add {t : ℝ} (ht : 0 ≤ t) : t ^ (3 / 2 : ℝ) ≤ t ^ 2 / 8 + 54 := by
  set s := Real.sqrt t
  have hs : 0 ≤ s := Real.sqrt_nonneg t
  have ht' : t = s ^ 2 := (Real.sq_sqrt ht).symm
  have e : t ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [show s = t ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow t, ← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
  rw [e, ht']
  have : 0 ≤ (s - 6) ^ 2 * (s ^ 2 + 4 * s + 12) := by positivity
  nlinarith [this]

theorem growth_aux (a : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 2 →
    (1 + ‖u‖) ^ a * Real.exp (‖u‖ ^ (3 / 2 : ℝ)) ≤ C * Real.exp (u.im ^ 2 / 2) := by
  obtain ⟨Cp, hCp0, hCp⟩ := poly_exp |a|
  refine ⟨3 ^ |a| * Cp * Real.exp (56), by positivity, fun u hu => ?_⟩
  set t := ‖u‖
  have ht : 0 ≤ t := norm_nonneg u
  have ht2 : t ^ 2 ≤ 4 + u.im ^ 2 := by
    have h := Complex.sq_norm u
    rw [Complex.normSq_apply] at h
    have : u.re * u.re ≤ 4 := by nlinarith [abs_nonneg u.re, sq_abs u.re]
    nlinarith
  set v := t / 3
  have hv : 0 ≤ v := by positivity
  have h1 : (1 + t) ^ a ≤ (1 + t) ^ |a| := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self a)
  have h2 : (1 + t) ^ |a| ≤ 3 ^ |a| * (1 + |v|) ^ |a| := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (abs_nonneg _)
    rw [abs_of_nonneg hv]; simp only [v]; linarith
  have h3 : (1 + |v|) ^ |a| ≤ Cp * Real.exp (v ^ 2) := by
    have := hCp v
    have hle : Cp * (1 + v ^ 2)⁻¹ ≤ Cp := by
      apply mul_le_of_le_one_right hCp0.le; apply inv_le_one_of_one_le₀; nlinarith [sq_nonneg v]
    have hx := (this.trans hle)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hx
    exact hx
  have h4 := rpow_three_halves_le_sq_div_eight_add ht
  have hv2 : v ^ 2 ≤ t ^ 2 / 8 := by simp only [v]; nlinarith [sq_nonneg t]
  calc (1 + t) ^ a * Real.exp (t ^ (3 / 2 : ℝ)) ≤ (3 ^ |a| * (Cp * Real.exp (v ^ 2))) * Real.exp (t ^ 2 / 8 + 54) := by
        gcongr
        exact h1.trans (h2.trans (by gcongr))
    _ ≤ (3 ^ |a| * (Cp * Real.exp (t ^ 2 / 8))) * Real.exp (t ^ 2 / 8 + 54) := by gcongr
    _ = 3 ^ |a| * Cp * Real.exp (t ^ 2 / 4 + 54) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 3 ^ |a| * Cp * Real.exp (56 + u.im ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg u.im])) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

theorem asaiContinuationGrowth_holds : ArtinGalois.AutomorphicHeckeAnalysis.AsaiContinuationGrowth := by
  intro hAp hA R k _ _ k' L K _ _ hS T gc hb Tw n hRN
  obtain ⟨Ag, Kg, J, hG⟩ := (hA.epsG k k' L K hS T gc hb R Tw hRN 2).2
  obtain ⟨Kap, hKap⟩ := hAp hA k k' L K hS T gc hb R 1 Tw n le_rfl
  have hplacePrimeCompat := (hA.b41 k k' L K hS T gc hb).2
  obtain ⟨Cg, hCg0, hCg⟩ := growth_aux |Ag|
  refine ⟨|Ag| + 1, |Kg| * |Kap| * (5 / 2) ^ |Ag| * (3 / 2), fun π hπ => ?_⟩
  obtain ⟨hgd, hgb, -⟩ := hG π hπ
  have hr' : (base T).rank (conjugateDualForm π) ≤ R := by rw [(hplacePrimeCompat π).2.1]; exact hπ
  have hrr : (base T).rank (conjugateDualForm π) = (base T).rank π := (hplacePrimeCompat π).2.1
  obtain ⟨hex, Cas, hCas⟩ := hA.as k k' L K hS T gc hb Tw n 1 (conjugateDualForm π)
  set F := AsC (W0 T Tw n gc) 1 (conjugateDualForm π)
  have hF : IsAs (W0 T Tw n gc) 1 (conjugateDualForm π) F := by
    simp only [F, AsC]; rw [dif_pos hex]; exact hex.choose_spec
  obtain ⟨hFa, hFe⟩ := hF
  have hc1 : 1 ≤ (base T).cond π := condGe_holds k k' L K hS T π
  have hth : th R ≤ 1 / (((base T).rank (conjugateDualForm π) : ℝ) ^ 2 + 1) := by
    unfold th
    apply one_div_le_one_div_of_le (by positivity)
    have : ((base T).rank (conjugateDualForm π) : ℝ) ≤ R := by exact_mod_cast hr'
    have h0 : (0 : ℝ) ≤ (base T).rank (conjugateDualForm π) := by positivity
    nlinarith
  have hth0 : 0 < th R := by unfold th; positivity
  have hth1 : th R ≤ 1 := by
    unfold th; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (R : ℝ)]
  have heq : ∀ u : ℂ, u.re < -1 / 2 → -(gam Tw π u) * F (-u) =
      u * (gam Tw π u * Apm 1 (sh ((W0 T Tw n gc).dat (conjugateDualForm π)) (-u))) := by
    intro u hu
    rw [hFe (-u) (by simp; linarith)]; ring
  refine ⟨fun u => -(gam Tw π u) * F (-u), ?_, heq, ?_, ?_⟩
  · intro u (hu : u.re < th R)
    have hmem : -1 / (((base T).rank (conjugateDualForm π) : ℝ) ^ 2 + 1) < (-u).re := by
      simp only [Complex.neg_re]
      have : -1 / (((base T).rank (conjugateDualForm π) : ℝ) ^ 2 + 1) = -(1 / (((base T).rank (conjugateDualForm π) : ℝ) ^ 2 + 1)) := by ring
      rw [this]; linarith
    have hFd : DifferentiableAt ℂ (fun u => F (-u)) u :=
      ((hFa (-u) hmem).differentiableAt).comp u differentiableAt_id.neg
    exact ((hgd u hu).neg).mul hFd.differentiableWithinAt
  · refine ⟨|Kg| * (base T).cond π ^ |Ag| * |Cas| * Cg, fun u h1 h2 => ?_⟩
    have hre : |u.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have hb1 := hgb u (by linarith) h2
    have hmemAs : -th ((conjugateDualForm π).out.1.n) / 2 ≤ (-u).re := by
      have e : ((conjugateDualForm π).out.1.n : ℕ) = (base T).rank (conjugateDualForm π) := rfl
      rw [e]
      simp only [Complex.neg_re]
      have : th R ≤ th ((base T).rank (conjugateDualForm π)) := by unfold th; exact hth
      linarith
    have hb2 := hCas (-u) hmemAs
    rw [norm_neg] at hb2
    have hx1 : 1 ≤ (base T).cond π * (1 + ‖u‖) := by nlinarith [norm_nonneg u]
    have hp : ((base T).cond π * (1 + ‖u‖)) ^ Ag ≤ (base T).cond π ^ |Ag| * (1 + ‖u‖) ^ |Ag| := by
      rw [← Real.mul_rpow (by linarith) (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self _)
    rw [norm_mul, norm_neg]
    calc ‖gam Tw π u‖ * ‖F (-u)‖ ≤ (|Kg| * ((base T).cond π ^ |Ag| * (1 + ‖u‖) ^ |Ag|)) * (|Cas| * Real.exp (‖u‖ ^ (3 / 2 : ℝ))) := by
          gcongr
          · exact hb1.trans (by gcongr; exact le_abs_self _)
          · exact hb2.trans (by gcongr; exact le_abs_self _)
      _ = |Kg| * (base T).cond π ^ |Ag| * |Cas| * ((1 + ‖u‖) ^ |Ag| * Real.exp (‖u‖ ^ (3 / 2 : ℝ))) := by ring
      _ ≤ |Kg| * (base T).cond π ^ |Ag| * |Cas| * (Cg * Real.exp (u.im ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (hCg u hre) (by positivity)
      _ = _ := by ring
  · intro t
    set u : ℂ := -3 / 2 + t * I
    have hure : u.re = -3 / 2 := by simp [u]
    have hun : ‖u‖ ≤ 3 / 2 * (1 + |t|) := by
      calc ‖u‖ ≤ ‖(-3 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = 3 / 2 + |t| := by simp
        _ ≤ _ := by nlinarith [abs_nonneg t]
    have hun2 : 1 + ‖u‖ ≤ 5 / 2 * (1 + |t|) := by nlinarith [abs_nonneg t]
    show ‖-(gam Tw π u) * F (-u)‖ ≤ _
    rw [heq u (by rw [hure]; norm_num), norm_mul, norm_mul]
    have hb1 := hgb u (by rw [hure]; norm_num) (by rw [hure]; linarith)
    have hb3 := ((hKap 1 (conjugateDualForm π) hr').2 (-u) (by simp [hure]; norm_num)).1
    have hx1 : 1 ≤ (base T).cond π * (1 + ‖u‖) := by nlinarith [norm_nonneg u]
    have hp : ((base T).cond π * (1 + ‖u‖)) ^ Ag ≤ (base T).cond π ^ |Ag| * ((5 / 2) ^ |Ag| * (1 + |t|) ^ |Ag|) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity), ← Real.mul_rpow (by linarith) (by positivity)]
      refine (Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self _)).trans ?_
      apply Real.rpow_le_rpow (by positivity) _ (abs_nonneg _)
      gcongr
    have hc2 : (base T).cond π ^ |Ag| ≤ (base T).cond π ^ (|Ag| + 1) :=
      Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
    have ht1 : (1 + |t|) ^ |Ag| * (1 + |t|) = (1 + |t|) ^ (|Ag| + 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    calc ‖u‖ * (‖gam Tw π u‖ * ‖Apm 1 (sh ((W0 T Tw n gc).dat (conjugateDualForm π)) (-u))‖)
        ≤ (3 / 2 * (1 + |t|)) * ((|Kg| * ((base T).cond π ^ |Ag| * ((5 / 2) ^ |Ag| * (1 + |t|) ^ |Ag|))) * |Kap|) := by
          gcongr
          · exact hb1.trans (by gcongr; exact le_abs_self _)
          · exact hb3.trans (le_abs_self _)
      _ = |Kg| * |Kap| * (5 / 2) ^ |Ag| * (3 / 2) * (base T).cond π ^ |Ag| * ((1 + |t|) ^ |Ag| * (1 + |t|)) := by ring
      _ ≤ |Kg| * |Kap| * (5 / 2) ^ |Ag| * (3 / 2) * (base T).cond π ^ (|Ag| + 1) * ((1 + |t|) ^ |Ag| * (1 + |t|)) := by
          gcongr
      _ = _ := by rw [ht1]

end ArtinGaloisProofs.a12_s3
