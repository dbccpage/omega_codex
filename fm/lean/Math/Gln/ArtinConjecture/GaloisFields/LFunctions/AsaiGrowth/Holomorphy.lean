import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.SignTwist
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as
open ArtinGalois.AW ArtinGalois.AW.Places

theorem sh_diff {B : Places} (h : B.HasBoundedNormMultiplicity) (a : B.P → ℂ) (p : B.P) : Differentiable ℂ (fun w : ℂ => sh a w p) := by
  have hn : ((nm p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (placeNorm_pos₃ h p).ne'
  unfold sh
  exact (differentiable_neg.const_cpow (Or.inl hn)).const_mul _

theorem differentiableOn_asai_shift {B : Base} (hax : B.toPlaces.HasBoundedNormMultiplicity)
    (hIn : ∀ s : ℝ, 1 / 2 < s → Summable fun p : B.P => ‖(mu p : ℂ)‖ * ((nm p : ℕ) : ℝ) ^ (-s))
    (a : B.P → ℂ) (K θ : ℝ) (hθ : 0 < θ) (ha : ∀ p, ‖a p‖ ≤ K * ((nm p : ℕ) : ℝ) ^ (-θ)) (c : ℤˣ) :
    DifferentiableOn ℂ (fun u => ArtinGalois.AsaiFamilyMasses.Apm c (sh a u)) {u | 1 / 2 < u.re} := by
  intro u hu
  have hu' : 1 / 2 < u.re := hu
  set ε := (u.re - 1 / 2) / 2 with hεd
  have hε : 0 < ε := by rw [hεd]; linarith
  set U : Set ℂ := {z | 1 / 2 + ε < z.re} with hUd
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have huU : u ∈ U := by rw [hUd]; show 1 / 2 + ε < u.re; rw [hεd]; linarith
  have hIs := hIn (θ + (1 / 2 + ε)) (by linarith)
  have hS2 := summable_norm_rpow_neg hax (σ := 2 * (θ + (1 / 2 + ε))) (by linarith)
  have d1 : DifferentiableOn ℂ (fun w => ∑' p, mu p * sh a w p / (Real.sqrt (deg p) : ℂ)) U := by
    refine differentiableOn_tsum_of_summable_norm (hIs.mul_left (max K 0)) (fun p => ?_) hUo (fun p w hw => ?_)
    · exact (((sh_diff hax a p).const_mul _).div_const _).differentiableOn
    · have hb := norm_sh_le' hax a K θ ha w (1 / 2 + ε) (le_of_lt hw) p
      calc ‖mu p * sh a w p / (Real.sqrt (deg p) : ℂ)‖ ≤ ‖(mu p : ℂ)‖ * ‖sh a w p‖ := by
            rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact div_le_self (by positivity) (by rw [Real.one_le_sqrt]; exact_mod_cast p.1.2.2.pos)
        _ ≤ ‖(mu p : ℂ)‖ * (max K 0 * ((nm p : ℕ) : ℝ) ^ (-(θ + (1 / 2 + ε)))) :=
            mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ = max K 0 * (‖(mu p : ℂ)‖ * ((nm p : ℕ) : ℝ) ^ (-(θ + (1 / 2 + ε)))) := by ring
  have d2 : DifferentiableOn ℂ (fun w => ∑' p, sh a w p * sh a w (bar p)) U := by
    refine differentiableOn_tsum_of_summable_norm (hS2.mul_left (max K 0 ^ 2)) (fun p => ?_) hUo (fun p w hw => ?_)
    · exact ((sh_diff hax a p).mul (sh_diff hax a (bar p))).differentiableOn
    · have hb := norm_sh_le' hax a K θ ha w (1 / 2 + ε) (le_of_lt hw)
      have hbb := hb (bar p)
      rw [placeNorm_bar₂] at hbb
      rw [norm_mul]
      calc ‖sh a w p‖ * ‖sh a w (bar p)‖ ≤ (max K 0 * ((nm p : ℕ) : ℝ) ^ (-(θ + (1 / 2 + ε)))) *
            (max K 0 * ((nm p : ℕ) : ℝ) ^ (-(θ + (1 / 2 + ε)))) := mul_le_mul (hb p) hbb (norm_nonneg _) (by positivity)
        _ = max K 0 ^ 2 * ((nm p : ℕ) : ℝ) ^ (-(2 * (θ + (1 / 2 + ε)))) := by
            have hn : (0 : ℝ) < (nm p : ℝ) := by exact_mod_cast placeNorm_pos₃ hax p
            rw [show -(2 * (θ + (1 / 2 + ε))) = -(θ + (1 / 2 + ε)) + -(θ + (1 / 2 + ε)) by ring, Real.rpow_add hn]; ring
  have dU : DifferentiableOn ℂ (fun u => ArtinGalois.AsaiFamilyMasses.Apm c (sh a u)) U := by
    unfold ArtinGalois.AsaiFamilyMasses.Apm
    exact Complex.differentiable_exp.comp_differentiableOn ((d1.const_mul _).add (d2.div_const _))
  exact (dU.differentiableAt (hUo.mem_nhds huU)).differentiableWithinAt

end ArtinGaloisProofs.a12_as
