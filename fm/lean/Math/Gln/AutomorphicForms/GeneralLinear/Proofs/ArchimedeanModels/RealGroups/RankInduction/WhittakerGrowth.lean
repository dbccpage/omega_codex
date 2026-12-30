import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ModerateGrowth

open Complex Filter Topology RamanujanSelberg Matrix

namespace GeneralLinearForms.Proofs₂.RankInductionWhittakerGrowth
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem norm_mul_apply_le_card_mul (P Q : Matrix (Fin n) (Fin n) 𝕜) (c d : ℝ) (hc : 0 ≤ c) (hP : ∀ a b, ‖P a b‖ ≤ c) (hQ : ∀ a b, ‖Q a b‖ ≤ d) (a b : Fin n) :
    ‖(P * Q) a b‖ ≤ n * (c * d) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖P a i * Q i b‖ ≤ ∑ _i : Fin n, c * d := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul (hP a i) (hQ i b) (norm_nonneg _) hc
    _ = n * (c * d) := by simp

theorem main : FunctionalCoefficientsSmooth → CoefficientsModerateGrowth := by
  intro rp2 𝕜 _ n X _ _ R 𝒱 𝔑 ℓ z hR hct v hv
  obtain ⟨h1, r, N, A, h2⟩ := rp2 𝕜 n X R 𝒱 𝔑 ℓ z hR hct
  obtain ⟨B, hB⟩ := hR.nb v hv N
  refine ⟨r, fun g => ⟨?_, ?_⟩⟩
  · obtain ⟨Φ, hΦ, he⟩ := (h1 v hv).1 g
    have e : (fun x : GL (Fin n) 𝕜 => TwistedWhittakerCoefficient R ℓ z v (g * MonoidHom.id _ x)) = fun x => Φ x.val := funext he
    rw [e]
    have hval : Continuous (fun x : GL (Fin n) 𝕜 => (x.val : Fin n → Fin n → 𝕜)) :=
      (Units.continuous_val : Continuous (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜))
    refine hΦ.continuousOn.comp_continuous hval fun x => ?_
    exact ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero
  · set Cg : ℝ := 1 + ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) with hCg
    have hs : ∀ a b, ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by
      intro a b
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ a))
      exact Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun j _ => by positivity) (Finset.mem_univ b)
    have hC1 : 1 ≤ Cg := by
      rw [hCg]
      have : 0 ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
      linarith
    have hgv : ∀ a b, ‖g.val a b‖ ≤ Cg := fun a b => by
      have := hs a b; have h0 := norm_nonneg (g.inv a b); rw [hCg]; linarith
    have hgi : ∀ a b, ‖g.inv a b‖ ≤ Cg := fun a b => by
      have := hs a b; have h0 := norm_nonneg (g.val a b); rw [hCg]; linarith
    refine ⟨A * B * (((n : ℝ) + 1) * Cg) ^ r, fun x C hC hx => ?_⟩
    have hbn : HasEntriesBoundedBy (((n : ℝ) + 1) * Cg * C) (g * x) := by
      intro a b
      have hpos : 0 ≤ Cg * C := by positivity
      constructor
      · have := norm_mul_apply_le_card_mul g.val x.val Cg C (by linarith) hgv (fun a b => (hx a b).1) a b
        show ‖(g.val * x.val) a b‖ ≤ _
        nlinarith
      · have := norm_mul_apply_le_card_mul x.inv g.inv C Cg (by linarith) (fun a b => (hx a b).2) hgi a b
        show ‖(x.inv * g.inv) a b‖ ≤ _
        nlinarith
    have h3 := h2 v hv B hB (g * x) (((n : ℝ) + 1) * Cg * C) (by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ ((n : ℝ) + 1) * Cg * C := by gcongr) hbn
    rw [mul_pow] at h3
    show ‖TwistedWhittakerCoefficient R ℓ z v (g * x)‖ ≤ _
    calc ‖TwistedWhittakerCoefficient R ℓ z v (g * x)‖ ≤ A * B * ((((n : ℝ) + 1) * Cg) ^ r * C ^ r) := h3
      _ = A * B * (((n : ℝ) + 1) * Cg) ^ r * C ^ r := by ring

end GeneralLinearForms.Proofs₂.RankInductionWhittakerGrowth
