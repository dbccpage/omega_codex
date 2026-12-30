import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.ExplicitFamilyBound
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

theorem high_main (hInteractionAbsolutelyConvergent : ArtinGalois.FactorConvergenceClaims.InteractionAbsolutelyConvergent) (hLegSizeBounds : ArtinGalois.FactorConvergenceClaims.LegSizeBounds) : MeanValueTheory.High := by
  intro hyp309 hJetProductMassStatement hMove c e₁ e₂ he₁ he₂
  obtain ⟨C', hC'⟩ := hJetProductMassStatement c
  have hy := ArtinGaloisProofs.IdlePieceBound.y_pos (c := c)
  have hcut := hyp309.2.2.1
  set q := max C' 0 + 3 * e₂ * c.y with hq
  have hq0 : 0 ≤ q := by positivity
  set E1 := 2 + q * (2 * c.A + 1) with hE1
  set E2 := 2 + q * (2 * c.A + 2) with hE2
  have hAy : 0 < ((c.A : ℝ) + 3) * c.y := by positivity
  refine ⟨⌈E1⌉₊ + ⌈E2 / (((c.A : ℝ) + 3) * c.y)⌉₊ + ⌈e₁⌉₊ + 1, fun B W hN hAx nB => ?_⟩
  have hNr : ((⌈E1⌉₊ + ⌈E2 / (((c.A : ℝ) + 3) * c.y)⌉₊ + ⌈e₁⌉₊ + 1 : ℕ) : ℝ) ≤ W.N := by exact_mod_cast hN
  push_cast at hNr
  have c1 := Nat.le_ceil E1
  have c2 := Nat.le_ceil (E2 / (((c.A : ℝ) + 3) * c.y))
  have c3 := Nat.le_ceil e₁
  have z1 : (0 : ℝ) ≤ ⌈E1⌉₊ := Nat.cast_nonneg _
  have z2 : (0 : ℝ) ≤ ⌈E2 / (((c.A : ℝ) + 3) * c.y)⌉₊ := Nat.cast_nonneg _
  have z3 : (0 : ℝ) ≤ ⌈e₁⌉₊ := Nat.cast_nonneg _
  have hN1 : 2 + q * (2 * c.A + 1) ≤ W.N := by linarith
  have hN2 : 2 + q * (2 * c.A + 2) ≤ W.N * ((c.A + 3) * c.y) := by
    have : E2 / (((c.A : ℝ) + 3) * c.y) ≤ W.N := by linarith
    rw [div_le_iff₀ hAy] at this; linarith
  have hNe : e₁ ≤ W.N := by linarith
  set P₀ := (2 * c.A + 1) * c.R with hP₀
  set n := P₀ ^ 2 + P₀ + 2 * c.A + (nB + 2 * c.A) with hn
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hεd
  have hε : 0 < ε := by positivity
  have hεn : ε * (n : ℝ) ≤ 1 := by
    rw [hεd, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have hFA := hInteractionAbsolutelyConvergent hyp309 B c W hAx
  obtain ⟨KA, TA, -, hA⟩ := hFA.2 ε hε
  obtain ⟨KL, TL, -, hLg⟩ := (hLegSizeBounds hyp309 B c W hAx nB).1 ε hε
  obtain ⟨KM0, TM, hKM0, hM⟩ := hC' B W hAx
  obtain ⟨KV, TV, hKV, hV⟩ := hMove B c W hAx c.A
  obtain ⟨K₀, hK₀⟩ := (hyp309.2.2.2.2.2.1 B c W hAx nB).1
  obtain ⟨K₄', hK₄', -⟩ := hAx.a4.b41
  set K₄ := max K₄' 0 with hK₄d
  obtain ⟨Km, hKm⟩ := hAx.a3.l32 (max K₀ 0 + 2 * K₄ * P₀)
  obtain ⟨hkkd, Kk, hKk0, hkk⟩ := differentiableOn_kk_and_norm_le hcut
  obtain ⟨Tenv, hEnv⟩ := ArtinGaloisProofs.IdlePieceBound.exists_env_of_large_T hAx
  refine ⟨|Kf W.N c.A c.R n P₀ Kk c.y KM0 KV Km (max 1 (max KA KL))| + 1, max (max (max TA TL) (max TM TV)) Tenv,
    by positivity, fun i hT a₀ med r lg hLegs g hg hgb => ?_⟩
  · simp only [max_le_iff] at hT
    have hT1 : 1 ≤ W.T i := by linarith [hAx.T1 i]
    have he₁X : W.T i ^ e₁ ≤ W.X i ^ c.A := by
      have hA1 : (1 : ℝ) ≤ c.A := by exact_mod_cast hAx.A1.1
      calc W.T i ^ e₁ ≤ W.T i ^ (((W.N * c.A : ℕ) : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le hT1
            push_cast; nlinarith
        _ = W.X i ^ c.A := by rw [Real.rpow_natCast, TowerWithFamilies.X, ← pow_mul]
    have hεn' : ε * (((2 * c.A + 1) * c.R) ^ 2 + (2 * c.A + 1) * c.R + 2 * c.A + (nB + 2 * c.A) : ℕ) ≤ 1 := hεn
    refine (fam_final hAx hyp309 nB he₂ (hFA.1 i) hε hεn' (hA i hT.1.1.1)
      (fun a ha hs α ξ x hin hx => (hLg i hT.1.1.2 a ha hs α ξ x hin).1 hx)
      (le_max_right _ _) (hK₀ i) (fun π hπ p => (hK₄' π hπ p).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      (fun a ha => (hKm i).1 a ha) hKM0.le (hM i hT.1.2.1) hKV.le (hV i hT.1.2.2) hKk0 hkk hkkd (hEnv i hT.2) he₁X
      hN1 hN2 hLegs hg hgb).trans ?_
    have := le_abs_self (Kf W.N c.A c.R n P₀ Kk c.y KM0 KV Km (max 1 (max KA KL)))
    linarith

end ArtinGaloisProofs.A6High
