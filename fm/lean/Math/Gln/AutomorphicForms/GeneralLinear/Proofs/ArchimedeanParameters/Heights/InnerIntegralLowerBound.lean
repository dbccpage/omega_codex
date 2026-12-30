import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Heights.LastRowBound

open Filter Matrix MeasureTheory Set RamanujanSelberg
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightLowerBound
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.CharacterPolarCoordinates

variable {𝕜 : Type} [RCLike 𝕜]

theorem low (m : ℕ) (W : GL (Fin (m + 1)) 𝕜 → ℂ) (U : Set (GL (Fin (m + 1)) 𝕜)) (hU : U ∈ 𝓝 1) (C r0 e ε : ℝ) (A : ℕ)
    (hC : 0 < C) (hr : 0 < r0)
    (hW : ∀ (t : 𝕜ˣ), ∀ η ∈ U, md t.val < r0 → C * md t.val ^ e ≤ ‖W (blockScalarDiagonal 1 t * η)‖) :
    ∃ V ∈ 𝓝 (1 : GL (Fin (m + 1)) 𝕜), ∃ B ∈ 𝓝 (1 : 𝕜), ∃ c : ℝ, 0 < c ∧ ∀ o ∈ V, ∀ t : Fin (m + 1) → 𝕜,
      (∀ i : Fin m, t i.succ ∈ B) → t 0 ≠ 0 → md (t 0) < r0 →
      c * md (t 0) ^ (e + e + (1 - ε) + (-((m + 1 : ℕ) : ℝ))) ≤
        ‖inI (fun x => ((‖W x‖ ^ 2 / (1 + ‖lastRow₃ x‖) ^ A : ℝ) : ℂ) * mp x.val.det (1 - ε)) o t‖ := by
  obtain ⟨V, hV, B, hB, hVB⟩ := nb (inter_mem hU (good (𝕜 := 𝕜) (n := m + 1) (1 - ε)))
  set M : ℝ := (m + 1 : ℕ) * ((1 + r0) * 2) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨V, hV, B ∩ ({t : 𝕜 | ∀ i : Fin (m + 1), 1 / 2 < md t ^ (2 * (i.val : ℝ) - (m + 1 : ℕ))} ∩ {t : 𝕜 | t ≠ 0}),
    inter_mem hB (inter_mem (half_lt_modulus_rpow_mem_nhds_one (m + 1)) (isOpen_ne.mem_nhds one_ne_zero)),
    C * C / (1 + M) ^ A * (1 / 2) * (1 / 2) ^ m, by positivity, fun o ho t ht h0 hlt => ?_⟩
  have hne : ∀ i, t i ≠ 0 := fun i => Fin.cases h0 (fun j => (ht j).2.2) i
  set T : Fin (m + 1) → 𝕜ˣ := fun i => Units.mk0 (t i) (hne i) with hT
  set η : GL (Fin (m + 1)) 𝕜 := dg (Function.update T 0 1) * o with hη
  have hηU : η ∈ U ∩ {η : GL (Fin (m + 1)) 𝕜 | (∀ a b, ‖η.val a b‖ < 2) ∧ 1 / 2 < md η.val.det ^ (1 - ε)} := by
    refine hVB o ho _ fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using mem_of_mem_nhds hB
    · rw [Function.update_of_ne (Fin.succ_ne_zero j)]; exact (ht j).1
  have hx : dg T * o = blockScalarDiagonal 1 (T 0) * η := by rw [hη, ← mul_assoc, ← fac]
  have hq : 0 < md (t 0) := md_pos h0
  have hT0 : (T 0).val = t 0 := rfl
  have hdη : 0 < md η.val.det := md_pos (by
    have := η.isUnit.map (Matrix.detMonoidHom); exact (Matrix.isUnit_iff_isUnit_det _).1 η.isUnit |>.ne_zero)
  unfold inI
  rw [dif_pos hne]
  change _ ≤ ‖(((‖W (dg T * o)‖ ^ 2 / (1 + ‖lastRow₃ (dg T * o)‖) ^ A : ℝ) : ℂ) * mp (dg T * o).val.det (1 - ε)) * _‖
  rw [hx, norm_mul, norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (by positivity), det_dia_one_mul, hT0,
    mp_norm _ (by rw [modulus_mul₆]; positivity)]
  have a1 : (C * md (t 0) ^ e) ^ 2 ≤ ‖W (blockScalarDiagonal 1 (T 0) * η)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hW (T 0) η hηU.1 hlt) 2
  have a2 : (1 + ‖lastRow₃ (blockScalarDiagonal 1 (T 0) * η)‖) ^ A ≤ (1 + M) ^ A :=
    pow_le_pow_left₀ (by positivity) (by have := norm_last_row_dia_one_mul_le (T 0) η r0 hlt hηU.2.1; linarith) A
  have a3 : md (t 0) ^ (1 - ε) * (1 / 2) ≤ md (t 0 * η.val.det) ^ ((1 : ℂ) - ε).re := by
    have : ((1 : ℂ) - ε).re = 1 - ε := by simp
    rw [this, modulus_mul₆, Real.mul_rpow hq.le hdη.le]
    exact mul_le_mul_of_nonneg_left hηU.2.2.le (by positivity)
  have a4 : md (t 0) ^ (-((m + 1 : ℕ) : ℝ)) * (1 / 2) ^ m ≤ ∏ i : Fin (m + 1), ‖mp (t i) (2 * (i.val : ℂ) - (m + 1 : ℕ))‖ := by
    have e1 : ∀ i : Fin (m + 1), ‖mp (t i) (2 * (i.val : ℂ) - (m + 1 : ℕ))‖ = md (t i) ^ (2 * (i.val : ℝ) - (m + 1 : ℕ)) := by
      intro i; rw [mp_norm _ (md_pos (hne i))]; congr 1; simp
    simp_rw [e1]
    rw [Fin.prod_univ_succ]
    refine mul_le_mul (le_of_eq (by congr 1; simp)) ?_ (by positivity) (by positivity)
    calc (1 / 2 : ℝ) ^ m = ∏ _i : Fin m, (1 / 2 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => ((ht j).2.1 j.succ).le
  have e0 : C * C / (1 + M) ^ A * (1 / 2) * (1 / 2) ^ m * md (t 0) ^ (e + e + (1 - ε) + (-((m + 1 : ℕ) : ℝ)))
      = (C * md (t 0) ^ e) ^ 2 / (1 + M) ^ A * (md (t 0) ^ (1 - ε) * (1 / 2)) * (md (t 0) ^ (-((m + 1 : ℕ) : ℝ)) * (1 / 2) ^ m) := by
    rw [Real.rpow_add hq, Real.rpow_add hq, Real.rpow_add hq]; ring
  rw [e0]
  refine mul_le_mul (mul_le_mul ?_ a3 (by positivity) (by positivity)) a4 (by positivity)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (modulus_nonneg₄ _) _))
  exact div_le_div₀ (by positivity) a1 (by positivity) a2

end GeneralLinearForms.Proofs₂.HeightLowerBound
