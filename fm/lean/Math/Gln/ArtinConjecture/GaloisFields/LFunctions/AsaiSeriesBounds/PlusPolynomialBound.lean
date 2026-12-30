import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiSeriesBounds.ChangeOfEulerFactors
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiSeriesBounds.RadiusChoice
set_option autoImplicit false
open NumberField Complex Filter Topology Metric Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s3a
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW.Places

set_option maxHeartbeats 800000 in
theorem plus_poly (ha : Ana) (r : ℕ) {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K]
    [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hb : BaseField k)
    (Tw : Tower2 k) (n : ℕ) (A A' : ℝ) (hgood : ArtinGaloisProofs.a12_s3a.Good T gc Tw n r A A') :
    ∃ B B' : ℝ, 0 ≤ B' ∧ ∀ π' : Form k, (base T).rank π' = r + 1 → ∀ w : ℂ, -(th (r + 1) / 2) ≤ w.re →
      w.re ≤ 1 - th (r + 1) / 2 → ‖AsC (W0 T Tw n gc) 1 π' w‖ ≤ B * ((base T).cond π' * (1 + ‖w‖)) ^ B' := by
  obtain ⟨hN, hG⟩ := hgood
  set θ := th (r + 1) with hθdef
  have hθ : 0 < θ := by rw [hθdef, th]; positivity
  have hθ2 : θ ≤ 1 / 2 := by
    rw [hθdef, th]; apply one_div_le_one_div_of_le (by norm_num); push_cast; nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  obtain ⟨-, A₁, K₁, J, hE⟩ := ha.epsG k k' L K hS T gc hb (r + 1) Tw hN 1
  set E : ℝ := max A' 0 + max A₁ 0 with hEdef
  have hE0 : 0 ≤ E := add_nonneg (le_max_right _ _) (le_max_right _ _)
  set s : ℝ := θ / (16 * (J + 1)) with hsdef
  have hs : 0 < s := by positivity
  set δ : ℝ := s / 3 with hδdef
  have hδ : 0 < δ := by positivity
  have hJ1 : (1 : ℝ) ≤ J + 1 := by linarith [(Nat.cast_nonneg J : (0:ℝ) ≤ J)]
  have hδθ : δ ≤ θ / 4 := by
    rw [hδdef, hsdef, div_div]
    exact div_le_div_of_nonneg_left hθ.le (by norm_num) (by nlinarith)
  set Bc : ℝ := max A 0 * max K₁ 0 * δ ^ (-(J : ℝ)) with hBc
  have hBc0 : 0 ≤ Bc := by
    have := Real.rpow_nonneg hδ.le (-(J : ℝ))
    have := le_max_right A 0; have := le_max_right K₁ 0
    positivity
  refine ⟨Bc * 2 ^ E, E, hE0, fun π' hπ' w hw1 hw2 => ?_⟩
  have hb41 := (ha.b41 k k' L K hS T gc hb).2 π'
  set π := conjugateDualForm π' with hπdef
  have hrk : (base T).rank π = r + 1 := by rw [hπdef, hb41.2.1, hπ']
  have hcond : (base T).cond π = (base T).cond π' := hb41.2.2.1
  have hss : conjugateDualForm π = π' := hb41.1
  obtain ⟨g, ⟨hgd, hgeq⟩, hgb⟩ := hG π hrk
  obtain ⟨hgamd, -, Z, hZc, hZre, hZinv⟩ := hE π (le_of_eq hrk)
  obtain ⟨hA, hA2⟩ := asc_eq (ha.as k k' L K hS T gc hb Tw n 1 π').1
  have hAθ : -1 / (((base T).rank π' : ℝ) ^ 2 + 1) = -θ := by rw [hπ', hθdef, th, neg_div]
  set V : Set ℂ := {u : ℂ | -2 < u.re} ∩ {u : ℂ | u.re < θ} with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hVc : IsPreconnected V := ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hg1 : AnalyticOnNhd ℂ g V := by
    apply DifferentiableOn.analyticOnNhd _ hVo
    exact hgd.mono (fun u hu => ⟨hu.1, by have : u.re < θ := hu.2; show u.re < 1; linarith⟩)
  have hg2 : AnalyticOnNhd ℂ (fun u => -(gam Tw π u) * AsC (W0 T Tw n gc) 1 π' (-u)) V := by
    apply DifferentiableOn.analyticOnNhd _ hVo
    apply DifferentiableOn.mul
    · exact (hgamd.mono (fun u hu => hu.2)).neg
    · apply hA.differentiableOn.comp differentiable_neg.differentiableOn
      intro u hu
      show _ < (-u).re
      rw [hAθ, neg_re]; have : u.re < θ := hu.2; linarith
  have hev : g =ᶠ[𝓝 (-1 : ℂ)] (fun u => -(gam Tw π u) * AsC (W0 T Tw n gc) 1 π' (-u)) := by
    have hmem : {u : ℂ | -2 < u.re} ∩ {u : ℂ | u.re < -1 / 2} ∈ 𝓝 (-1 : ℂ) :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        ⟨by norm_num, by norm_num⟩
    apply Filter.eventually_of_mem hmem
    intro u hu
    have h1 : -2 < u.re := hu.1
    have h2 : u.re < -1 / 2 := hu.2
    show g u = -(gam Tw π u) * AsC (W0 T Tw n gc) 1 π' (-u)
    rw [hgeq u h1 h2, hss, hA2 (-u) (by rw [neg_re]; linarith)]
    ring
  have hm1 : (-1 : ℂ) ∈ V := ⟨by norm_num, by show (-1 : ℂ).re < θ; norm_num; linarith⟩
  have hid : ∀ u ∈ V, g u = -(gam Tw π u) * AsC (W0 T Tw n gc) 1 π' (-u) :=
    fun u hu => hg1.eqOn_of_preconnected_of_eventuallyEq hg2 hVc hm1 hev hu
  have hc1 : 1 ≤ (base T).cond π' := ArtinGaloisProofs.a12_s3a.condGe k k' L K hS T π'
  have hdir : ∀ u : ℂ, -1 ≤ u.re → u.re ≤ θ / 2 → ∀ ρ : ℝ, δ ≤ ρ → ρ ≤ 1 → (∀ z ∈ Z, ρ ≤ ‖u - z‖) →
      ‖AsC (W0 T Tw n gc) 1 π' (-u)‖ ≤ Bc * ((base T).cond π' * (1 + ‖u‖)) ^ E := by
    intro u hu1 hu2 ρ hρ1 hρ2 hρZ
    obtain ⟨hne, hinv⟩ := hZinv u ρ (by linarith) hu2 (by linarith) hρ2 hρZ
    have huV : u ∈ V := ⟨show -2 < u.re by linarith, show u.re < θ by linarith⟩
    have e1 : AsC (W0 T Tw n gc) 1 π' (-u) = -(g u * (gam Tw π u)⁻¹) := by
      rw [hid u huV, neg_mul, neg_mul, neg_neg, mul_comm (gam Tw π u), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [e1, norm_neg, norm_mul]
    set X := (base T).cond π' * (1 + ‖u‖) with hX
    have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hc1 (by linarith [norm_nonneg u])
    have hgu : ‖g u‖ ≤ max A 0 * X ^ (max A' 0) := by
      have := hgb u hu1 (by linarith)
      rw [hcond] at this
      calc ‖g u‖ ≤ A * X ^ A' := this
        _ ≤ max A 0 * X ^ A' := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
        _ ≤ max A 0 * X ^ (max A' 0) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)) (le_max_right _ _)
    have hgi : ‖(gam Tw π u)⁻¹‖ ≤ max K₁ 0 * δ ^ (-(J : ℝ)) * X ^ (max A₁ 0) := by
      rw [hcond] at hinv
      have hdp : 0 ≤ δ ^ (-(J : ℝ)) := Real.rpow_nonneg hδ.le _
      calc ‖(gam Tw π u)⁻¹‖ ≤ K₁ * ρ ^ (-(J : ℝ)) * X ^ A₁ := hinv
        _ ≤ max K₁ 0 * δ ^ (-(J : ℝ)) * X ^ (max A₁ 0) := by
          apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)) (Real.rpow_nonneg (by linarith) _)
            (mul_nonneg (le_max_right _ _) hdp)
          exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos hδ hρ1 (by simp))
            (Real.rpow_nonneg (by linarith) _) (le_max_right _ _)
    have hXa : 0 ≤ X ^ (max A' 0) := Real.rpow_nonneg (by linarith) _
    have hXb : 0 ≤ X ^ (max A₁ 0) := Real.rpow_nonneg (by linarith) _
    have hdp : 0 ≤ δ ^ (-(J : ℝ)) := Real.rpow_nonneg hδ.le _
    calc ‖g u‖ * ‖(gam Tw π u)⁻¹‖ ≤ (max A 0 * X ^ (max A' 0)) * (max K₁ 0 * δ ^ (-(J : ℝ)) * X ^ (max A₁ 0)) :=
          mul_le_mul hgu hgi (norm_nonneg _) (mul_nonneg (le_max_right _ _) hXa)
      _ = Bc * (X ^ (max A' 0) * X ^ (max A₁ 0)) := by rw [hBc]; ring
      _ = Bc * X ^ E := by rw [hEdef, Real.rpow_add (by linarith)]
  set u₀ := -w with hu₀
  have hw : w = -u₀ := by rw [hu₀, neg_neg]
  have hu₀n : ‖u₀‖ = ‖w‖ := by rw [hu₀, norm_neg]
  have hu₀1 : -1 + θ / 2 ≤ u₀.re := by rw [hu₀, neg_re]; linarith
  have hu₀2 : u₀.re ≤ θ / 2 := by rw [hu₀, neg_re]; linarith
  set X₀ := (base T).cond π' * (1 + ‖w‖) with hX₀
  have hX₀1 : 1 ≤ X₀ := one_le_mul_of_one_le_of_one_le hc1 (by linarith [norm_nonneg w])
  have h2E : 1 ≤ (2 : ℝ) ^ E := Real.one_le_rpow (by norm_num) hE0
  have hX₀E : 0 ≤ X₀ ^ E := Real.rpow_nonneg (by linarith) _
  rw [hw]
  by_cases hfar : ∀ z ∈ Z, θ / 4 ≤ ‖u₀ - z‖
  · have := hdir u₀ (by linarith) hu₀2 (θ / 4) hδθ (by linarith) hfar
    rw [hu₀n] at this
    calc _ ≤ Bc * X₀ ^ E := this
      _ ≤ Bc * 2 ^ E * X₀ ^ E := by
          have h0 : 0 ≤ Bc * X₀ ^ E := mul_nonneg hBc0 hX₀E
          nlinarith
  · simp only [not_forall, not_le] at hfar
    obtain ⟨z₀, hz₀, hz₀n⟩ := hfar
    have hre0 : u₀.re < -(3 * θ / 4) := by
      have h1 : z₀.re ≤ -θ := hZre z₀ hz₀
      have h2 : |(u₀ - z₀).re| ≤ ‖u₀ - z₀‖ := abs_re_le_norm _
      rw [sub_re] at h2
      have := (abs_le.mp h2).2
      linarith
    obtain ⟨i, hiJ, hi⟩ := radius_choice J Z hZc u₀ (θ / 16) s hs
    set ρ₀ : ℝ := θ / 16 + i * s with hρ₀
    have hρ₀1 : θ / 16 ≤ ρ₀ := by
      have : 0 ≤ (i : ℝ) * s := by positivity
      linarith
    have hρ₀2 : ρ₀ ≤ θ / 8 := by
      have h1 : (i : ℝ) * s ≤ J * s := mul_le_mul_of_nonneg_right (by exact_mod_cast hiJ) hs.le
      have h2 : (J : ℝ) * s ≤ θ / 16 := by
        rw [hsdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hθ]
      linarith
    have hρ₀0 : 0 < ρ₀ := by linarith
    have hmax := norm_le_of_forall_mem_sphere (f := fun u => AsC (W0 T Tw n gc) 1 π' (-u)) hρ₀0 (C := Bc * 2 ^ E * X₀ ^ E) (by
        intro u hu
        have hd : ‖u - u₀‖ ≤ ρ₀ := by rw [← dist_eq_norm]; exact hu
        have h3 : |(u - u₀).re| ≤ ‖u - u₀‖ := abs_re_le_norm _
        rw [sub_re] at h3
        have hure : u.re < θ := by linarith [(abs_le.mp h3).2]
        have hmem : -u ∈ {u : ℂ | -1 / (((base T).rank π' : ℝ) ^ 2 + 1) < u.re} := by
          show _ < (-u).re; rw [hAθ, neg_re]; linarith
        exact (hA (-u) hmem).differentiableAt.comp u differentiable_neg.differentiableAt) (by
        intro u hu
        have hd : ‖u - u₀‖ = ρ₀ := by rw [← dist_eq_norm]; exact hu
        have hre := abs_re_le_norm (u - u₀)
        rw [sub_re, hd] at hre
        have hsep : ∀ z ∈ Z, δ ≤ ‖u - z‖ := by
          intro z hz
          have h1 := hi z hz
          have h2 := abs_norm_sub_norm_le (z - u₀) (u - u₀)
          rw [hd] at h2
          have e : z - u₀ - (u - u₀) = -(u - z) := by ring
          rw [e, norm_neg] at h2
          rw [hδdef]; linarith
        have hb := hdir u (by linarith [(abs_le.mp hre).1]) (by linarith [(abs_le.mp hre).2]) δ le_rfl
          (by linarith) hsep
        have hun : ‖u‖ ≤ ‖w‖ + 1 := by
          have := norm_le_insert' u u₀
          rw [hd, hu₀n] at this; linarith
        have hXu : (base T).cond π' * (1 + ‖u‖) ≤ 2 * X₀ := by
          have := mul_le_mul_of_nonneg_left (show 1 + ‖u‖ ≤ 2 * (1 + ‖w‖) by linarith [norm_nonneg w])
            (show (0 : ℝ) ≤ (base T).cond π' by linarith)
          rw [hX₀]; linarith
        have hXu1 : 1 ≤ (base T).cond π' * (1 + ‖u‖) := one_le_mul_of_one_le_of_one_le hc1 (by linarith [norm_nonneg u])
        calc ‖AsC (W0 T Tw n gc) 1 π' (-u)‖ ≤ Bc * ((base T).cond π' * (1 + ‖u‖)) ^ E := hb
          _ ≤ Bc * (2 * X₀) ^ E := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hXu hE0) hBc0
          _ = Bc * 2 ^ E * X₀ ^ E := by rw [Real.mul_rpow (by norm_num) (by linarith)]; ring)
    exact hmax

end ArtinGaloisProofs.a12_s3a
