import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
import Gln.ArtinConjecture.GaloisFields.PadicGroups.TestFunctionsDeep.WhittakerSmooth
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeepLocalTestFunctions
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx

theorem deepTestFunction_of_uniformSize : ArtinGalois.EllipticWhittakerLocal.DeepTestFunctionUniformSize → DeepS4 := by
  intro h m hodd
  obtain ⟨O, -, hO⟩ := h m
  refine ⟨⌈O⌉₊, ?_⟩
  intro F k _ _ _ _ _ G Q h1 h2
  obtain ⟨c, C, -, hC, hm⟩ := hO F k G Q hodd h1 h2
  refine ⟨C, hC, fun e σ₁ σ₂ ω hE g1 g2 hcc hd => ?_⟩
  obtain ⟨W₁, hW₁, W₂, hW₂, a1, a2, hT, hWP, -, hmin, hsupp, hinv, hwin⟩ := hm e σ₁ σ₂ ω hE g1 g2 hcc hd
  refine ⟨W₁, hW₁, W₂, hW₂, a1, a2, hT, hWP, hmin, hsupp, hinv, fun s s1 s2 => (hwin s s1 s2).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hq := two_le_q Q.x
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil O) (Nat.cast_nonneg e)

theorem loc2 : LocTestSdP2 := by
  intro _ _ hD m hodd
  obtain ⟨O, hO⟩ := hD m hodd
  refine ⟨O + m + 1, ?_⟩
  intro F k _ _ _ _ _ G Q hN1 hN2
  obtain ⟨C, hC, hmain⟩ := hO F k G Q hN1 hN2
  refine ⟨C + (⌈C⌉₊ : ℕ), ?_⟩
  intro e σ₁ σ₂ ω hE hg1 hg2 hcc hω hdist
  obtain ⟨W₁, hW₁, W₂, hW₂, h11, h21, hT, hWP, hmin, hsupp, hinv, hwin⟩ := hmain e σ₁ σ₂ ω hE hg1 hg2 hcc hdist
  refine ⟨W₁, hW₁, W₂, hW₂, h11, h21, hT, hWP, smooth_of_mem_whittakerModel σ₁ _ hW₁, smooth_of_mem_whittakerModel σ₂ _ hW₂, ?_⟩
  obtain ⟨-, ⟨Cc, -, -, hCc⟩, hTz⟩ := hT
  have hq := two_le_q Q.x
  have q0 : (0 : ℝ) < Q.x.q := by linarith
  have hK : C ≤ (Q.x.q : ℝ) ^ (⌈C⌉₊ : ℕ) := le_pow_ceil hq C
  have hK0 : (0 : ℝ) ≤ (⌈C⌉₊ : ℕ) := Nat.cast_nonneg _
  have hqe : Q.y.q = Q.x.q := ArtinGaloisProofs.a5_l5s.q_eq Q.e Q.deg1
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hsup2 : ∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ z : Q.x.Kˣ, ∀ a b : Fin (m + 1),
      ‖((z : Q.x.K) • s) a b‖ ≤ (Q.x.q : ℝ) ^ (((⌈C⌉₊ : ℕ) : ℝ) + (e : ℝ) * ((b.val : ℝ) - a.val)) ∧
      ‖((z : Q.x.K)⁻¹ • s⁻¹) a b‖ ≤ (Q.x.q : ℝ) ^ (((⌈C⌉₊ : ℕ) : ℝ) + (e : ℝ) * ((b.val : ℝ) - a.val)) := by
    intro s hs
    obtain ⟨z, hz, hb⟩ := hsupp s hs
    refine ⟨Units.mk0 z hz, fun a b => ?_⟩
    rw [Real.rpow_add q0, Real.rpow_natCast]
    simp only [Units.val_mk0, Matrix.smul_apply, smul_eq_mul]
    exact ⟨(hb a b).1.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg q0.le _)),
      (hb a b).2.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg q0.le _))⟩
  refine ⟨C * (Q.x.q : ℝ) ^ (O * e), (m + 1) * e + ⌈C⌉₊,
    fun r => C * (Q.x.q : ℝ) ^ (-(2 * e * r * (m + 1 - r) : ℝ)), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact sup_bound (Nat.succ_pos m) Q.D.ϖ (ArtinGaloisProofs.l4.norm_unif _ Q.D.unif) _ ω hω hTz
      (fun s hs => (hCc s hs).1) hwin (by positivity)
  · intro s g₁ g₂ h1 h2
    exact inv_two _ _ hinv g₁ g₂ s (cong_small hC hK h1) (cong_small hC hK h2) (det_unit_of_cong h1)
  · intro s hs
    refine ⟨(hCc s hs).1, ?_⟩
    obtain ⟨z, hz⟩ := hsup2 s hs
    have key : ∀ a b : Fin (m + 1), (Q.x.q : ℝ) ^ (((⌈C⌉₊ : ℕ) : ℝ) + (e : ℝ) * ((b.val : ℝ) - a.val)) ≤
        (Q.x.q : ℝ) ^ ((m + 1) * e + ⌈C⌉₊) := by
      intro a b
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have hb : (b.val : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp b.isLt
      have ha : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
      push_cast
      nlinarith [mul_nonneg he (sub_nonneg.2 hb), mul_nonneg he ha]
    exact ⟨z, fun i j => (hz i j).1.trans (key i j), fun i j => (hz i j).2.trans (key i j)⟩
  · intro s hs r hr h1 h2
    have := hmin s hs r hr h1 h2
    rwa [hqe] at this
  · have hOe : O * e ≤ (O + m + 1) * e := Nat.mul_le_mul_right e (by omega)
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ (by linarith) hOe) (by positivity) (by linarith)
  · push_cast
    nlinarith
  · intro r
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg q0.le _)
  · intro r hr s u₁ u₂ hu1 hu2
    have hK' : C ≤ (Q.x.q : ℝ) ^ (⌈C + ((⌈C⌉₊ : ℕ) : ℝ)⌉₊ : ℕ) := le_trans (by linarith) (le_pow_ceil hq _)
    have hrn : r ≤ m + 1 := by omega
    have hunit : IsUnit (upperLeftBlockEmbed (m + 1) u₁).det := by
      have hu : IsUnit u₁.det := det_unit_of_cong hu1
      have : upperLeftBlockEmbed (m + 1) u₁ * upperLeftBlockEmbed (m + 1) u₁⁻¹ = 1 := by
        rw [ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_mul₂ hrn, Matrix.mul_nonsing_inv _ hu, ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_one₂]
      exact Matrix.isUnit_det_of_right_inverse this
    exact inv_two _ _ hinv _ _ s (corner_small hC hK' hu1) (corner_small hC hK' hu2) hunit
  · intro s hs
    obtain ⟨z, hz⟩ := hsup2 s hs
    have key : ∀ a b : Fin (m + 1), (Q.x.q : ℝ) ^ (((⌈C⌉₊ : ℕ) : ℝ) + (e : ℝ) * ((b.val : ℝ) - a.val)) ≤
        (Q.x.q : ℝ) ^ (C + ((⌈C⌉₊ : ℕ) : ℝ) + (e : ℝ) * ((b.val : ℝ) - a.val)) := fun a b =>
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact ⟨z, fun i j => ⟨(hz i j).1.trans (key i j), (hz i j).2.trans (key i j)⟩⟩

end ArtinGaloisProofs.DeepLocalTestFunctions
