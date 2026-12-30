import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.ElementaryInequalities

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDeterminantBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

theorem main : IwasawaDecompositionExists → IwasawaHeightBound → IwasawaExtremeEntriesComparable → St_d0 := by
  intro hiw hiwb hiw1 𝕜 _ m c W hW N
  obtain ⟨-, -, r, B, M, hG⟩ := hW
  obtain ⟨K, hK⟩ := hiwb 𝕜 (m + 1)
  set F : ℝ := ((m + 1).factorial : ℝ) with hF
  have hF1 : (1 : ℝ) ≤ F := by rw [hF]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  set s : ℕ := (m + 2) * K with hs
  set K₂ : ℝ := K * (F * 2 ^ (m + 2)) ^ K with hK₂
  set c₁ : ℝ := 2 * ((m : ℝ) + 1) ^ m with hc₁
  set N' : ℕ := m * m * (N + s * r) with hN'
  refine ⟨M N' + s * r + (m + 1) * (N + s * r), |B N'| * K₂ ^ r * c₁ ^ (N + s * r), fun g x R hR hg => ?_⟩
  obtain ⟨y, t, o, hy, ho, hx⟩ := hiw 𝕜 (m + 1) x
  obtain ⟨i1, -, -, i4⟩ := hiw1 𝕜 m x y o t hy ho hx
  set L := ‖x.val (Fin.last m)‖ with hL
  set P := ‖fun i : Fin m => x.val i.castSucc‖ with hP
  set Q := ‖fun a => x⁻¹.val a 0‖ with hQ
  set D := ‖(dt x).val‖ with hD
  have hD0 : 0 < D := norm_pos_iff.mpr (dt x).ne_zero
  have hmd : md (dt x).val = D ^ dd 𝕜 := rfl
  obtain ⟨d1, d2⟩ := dl D hD0 (dd 𝕜) DeterminantAdjugateBound.realDegree_pos₆
  rw [← hmd] at d1 d2
  set δ := md (dt x).val + (md (dt x).val)⁻¹ with hδ
  have hm0 : 0 < md (dt x).val := by rw [hmd]; exact pow_pos hD0 _
  have hL0 : 0 ≤ L := norm_nonneg _
  have hP0 : 0 ≤ P := norm_nonneg _
  have hQ0 : 0 ≤ Q := norm_nonneg _
  obtain ⟨f1, f2, f3, f4, f5⟩ := four R (1 + P) δ (1 + Q) hR (by linarith) d1 (by linarith)
  set T := R * (1 + P) * δ * (1 + Q) with hT
  have hG1 := Pi_one t
  have T0 : 0 ≤ T := by linarith
  have hh0 : 0 ≤ hgt t := Finset.prod_nonneg fun j _ => le_max_of_le_left (norm_nonneg _)
  refine arith ‖W (x * g)‖ (1 + L) T (Pi' t) (hgt t) (B N') K₂ c₁ N s r (M N') (m * m) (m + 1) (norm_nonneg _) (by linarith) f5 hG1
    (by positivity) hh0 ?_ ?_ ?_
  · have := hG g R hR hg N' y t o hy ho
    rw [Pi_pow, ← hx] at this
    refine this.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hh0 _)
    calc B N' * R ^ M N' ≤ |B N'| * R ^ M N' := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) f1 _) (abs_nonneg _)
  · set Nx := ‖(fun a b => x.val a b : Mx (m + 1) 𝕜)‖ with hNx
    have hNx0 : 0 ≤ Nx := norm_nonneg _
    have e1 : Nx ≤ P + L := by
      refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun a => ?_
      induction a using Fin.lastCases with
      | last => show L ≤ _; linarith
      | cast i =>
        have : ‖x.val i.castSucc‖ ≤ P := norm_le_pi_norm (fun i : Fin m => x.val i.castSucc) i
        show ‖x.val i.castSucc‖ ≤ _; linarith
    have e2 : 1 + (md (dt x).val)⁻¹ ≤ 2 * δ := by
      have : (md (dt x).val)⁻¹ ≤ δ := by rw [hδ]; linarith
      linarith
    have e0 : 0 ≤ (md (dt x).val)⁻¹ := (inv_pos.mpr hm0).le
    have e3 : (1 + Nx) * (1 + (md (dt x).val)⁻¹) ≤ 2 * (T * (1 + L)) := by
      calc (1 + Nx) * (1 + (md (dt x).val)⁻¹) ≤ ((1 + P) * (1 + L)) * (2 * δ) :=
            mul_le_mul (by nlinarith) e2 (by linarith) (by positivity)
        _ = 2 * (((1 + P) * δ) * (1 + L)) := by ring
        _ ≤ _ := by gcongr
    have e4 : 1 ≤ (1 + Nx) * (1 + (md (dt x).val)⁻¹) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have := hK x y o t _ (one_le_mul_of_one_le_of_one_le hF1 (one_le_pow₀ e4)) hy ho hx (DeterminantAdjugateBound.bn x)
    refine this.trans ?_
    rw [hK₂, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
    rw [hs, pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ K
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e3 _) (by positivity)
  · have l1 := last_le t
    rw [← det_x x y o t hy ho hx] at l1
    have l2 : (‖(t 0).val‖⁻¹) ^ m ≤ (((m : ℝ) + 1) * (1 + Q)) ^ m := by
      refine pow_le_pow_left₀ (by positivity) (i4.trans ?_) m
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hGp : 1 ≤ Pi' t ^ (m * m) := one_le_pow₀ hG1
    have hmp : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ m := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hTp : δ * (1 + Q) ^ m ≤ T ^ (m + 1) := by
      rw [pow_succ']
      exact mul_le_mul f3 (pow_le_pow_left₀ (by linarith) f4 m) (by positivity) T0
    have hTp1 : 1 ≤ T ^ (m + 1) := one_le_pow₀ f5
    have l3 : L ≤ ((m : ℝ) + 1) ^ m * Pi' t ^ (m * m) * T ^ (m + 1) := by
      calc L ≤ D * Pi' t ^ (m * m) * (‖(t 0).val‖⁻¹) ^ m := i1.trans l1
        _ ≤ δ * Pi' t ^ (m * m) * (((m : ℝ) + 1) * (1 + Q)) ^ m :=
            mul_le_mul (mul_le_mul_of_nonneg_right d2 (by positivity)) l2 (by positivity) (by positivity)
        _ = ((m : ℝ) + 1) ^ m * Pi' t ^ (m * m) * (δ * (1 + Q) ^ m) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hTp (by positivity)
    have l4 : 1 ≤ ((m : ℝ) + 1) ^ m * Pi' t ^ (m * m) * T ^ (m + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hmp hGp) hTp1
    rw [hc₁]
    linarith

end GeneralLinearForms.Proofs₂.IwasawaDeterminantBound
