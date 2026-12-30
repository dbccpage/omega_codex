import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.PowerBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

theorem c_ent (a b : Fin (m + 1)) : Continuous fun x : GL (Fin (m + 1)) 𝕜 => x.val a b := Units.continuous_val.matrix_elem a b
theorem c_inv (a b : Fin (m + 1)) : Continuous fun x : GL (Fin (m + 1)) 𝕜 => x⁻¹.val a b := (Units.continuous_val.comp continuous_inv).matrix_elem a b

theorem nrm (x : Mx (m + 1) 𝕜) : 1 + ‖x‖ ≤ (1 + ‖x (Fin.last m)‖) * (1 + ‖fun i : Fin m => x i.castSucc‖) := by
  have h : ‖x‖ ≤ ‖x (Fin.last m)‖ + ‖fun i : Fin m => x i.castSucc‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    refine Fin.lastCases ?_ (fun i => ?_) a
    · linarith [norm_nonneg (fun i : Fin m => x i.castSucc)]
    · have := norm_le_pi_norm (fun i : Fin m => x i.castSucc) i
      linarith [norm_nonneg (x (Fin.last m))]
  nlinarith [norm_nonneg (x (Fin.last m)), norm_nonneg (fun i : Fin m => x i.castSucc)]

theorem bn1 : HasEntriesBoundedBy (1 : ℝ) (1 : GL (Fin (m + 1)) 𝕜) := by
  intro a b
  constructor
  · show ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) a b‖ ≤ 1
    rw [Matrix.one_apply]; split_ifs <;> simp
  · show ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) a b‖ ≤ 1
    rw [Matrix.one_apply]; split_ifs <;> simp

theorem main : ModulusCharacterKernelRules → ArchimedeanRankinSelberg.St_lin → PartialFourierRapidDecay₂ → St_d0 → St_i2 := by
  intro _ hlin hpd hd0 𝕜 _ _ _ μ hSD m c W k ρ Ψ hW hk
  have hμ := hSD.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨cP, bP⟩ := hpd 𝕜 μ hSD (Fin (m + 1)) (Fr 𝕜 m) (RowSplitSchwartzMap Ψ)
  set P : RowVectorSpace 𝕜 m × Fr 𝕜 m → ℂ := fun p => ∫ z, RowSplitSchwartzMap Ψ (z, p.2) * ek (∑ i, z i * p.1 i) ∂Measure.pi fun _ => μ with hP
  set N : ℕ := Module.finrank ℝ (Mx (m + 1) 𝕜) + 1 with hN
  obtain ⟨M, C0, h0⟩ := hd0 𝕜 m c W hW N
  obtain ⟨C1, h1⟩ := bP (2 * M + N)
  set e : ℝ := ρ - 1 - ((m + 1 : ℕ) : ℝ) with he
  obtain ⟨Ca, ha⟩ := hk.2 (-e - M)
  obtain ⟨Cb, hb⟩ := hk.2 (-e + M)
  set vv : GL (Fin (m + 1)) 𝕜 → RowVectorSpace 𝕜 m := fun x i => x⁻¹.val i 0 with hvv
  set xx : GL (Fin (m + 1)) 𝕜 → Fr 𝕜 m := fun x i => x.val i.castSucc with hxx
  have f2e : ∀ x, f2 μ Ψ x = (((md (dt x).val)⁻¹ : ℝ) : ℂ) * P (vv x, xx x) := fun x => f2_eq hlin μ hμ Ψ x
  have cvx : Continuous fun x : GL (Fin (m + 1)) 𝕜 => P (vv x, xx x) :=
    cP.comp ((continuous_pi fun i => c_inv i 0).prodMk (continuous_pi fun i => continuous_pi fun b => c_ent i.castSucc b))
  set F : GL (Fin (m + 1)) 𝕜 → ℂ := fun x => W x * k (dt x) * (md (dt x).val ^ ρ : ℝ) * f2 μ Ψ x with hF
  have cF : Continuous F := by
    have : F = fun x => W x * k (dt x) * (md (dt x).val ^ ρ : ℝ) * ((((md (dt x).val)⁻¹ : ℝ) : ℂ) * P (vv x, xx x)) := by
      funext x; simp only [hF, f2e]
    rw [this]
    refine ((hW.1.mul (hk.1.comp GeneralLinearForms.Proofs₂.HaarGroupIntegrability.continuous_detUnit₄)).mul (GeneralLinearForms.Proofs₂.HaarGroupIntegrability.cmr ρ)).mul ((continuous_ofReal.comp ?_).mul cvx)
    exact GeneralLinearForms.Proofs₂.HaarGroupIntegrability.cm.inv₀ fun x => (GeneralLinearForms.Proofs₂.HaarGroupIntegrability.m_pos x).ne'
  set K : ℝ := C0 * C1 * (2 ^ M * (Ca + Cb)) with hK
  have bd : ∀ x : GL (Fin (m + 1)) 𝕜, ‖F x‖ / md (dt x).val ^ (m + 1) * (1 + ‖(fun a b => x.val a b : Mx (m + 1) 𝕜)‖) ^ N ≤ K := by
    intro x
    set d := md (dt x).val with hd
    have pd : 0 < d := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.m_pos x
    have g0 := h0 1 x 1 le_rfl bn1
    rw [mul_one, one_mul] at g0
    have g1 := h1 (vv x) (xx x)
    have g1' : ‖P (vv x, xx x)‖ * ((1 + ‖vv x‖) ^ M * (1 + ‖xx x‖) ^ (M + N)) ≤ C1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) g1
      calc (1 + ‖vv x‖) ^ M * (1 + ‖xx x‖) ^ (M + N) ≤ (1 + ‖vv x‖ + ‖xx x‖) ^ M * (1 + ‖vv x‖ + ‖xx x‖) ^ (M + N) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg (xx x)]) _)
              (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg (vv x)]) _) (by positivity) (by positivity)
        _ = (1 + ‖vv x‖ + ‖xx x‖) ^ (2 * M + N) := by rw [← pow_add]; congr 1; ring
    have g2 := kb (κ := ‖k (dt x)‖) (e := e) (M := M) (norm_nonneg _) pd (ha (dt x)) (hb (dt x))
    have g3 := alg (w := ‖W x‖) (p := ‖P (vv x, xx x)‖) (T := ‖k (dt x)‖ * d ^ e) (L := 1 + ‖x.val (Fin.last m)‖) (A := 1 + ‖xx x‖) (B := 1 + ‖vv x‖)
      (S := d + d⁻¹) (N := N) (M := M) (norm_nonneg _) (norm_nonneg _) (by positivity) (by linarith [norm_nonneg (x.val (Fin.last m))])
      (by linarith [norm_nonneg (xx x)]) (by linarith [norm_nonneg (vv x)]) (by positivity) g0 g1' g2
    have ee : d ^ e = d ^ ρ * d⁻¹ / d ^ (m + 1) := by
      rw [he, Real.rpow_sub pd, Real.rpow_sub pd, Real.rpow_one, Real.rpow_natCast]; rfl
    have nF : ‖F x‖ / d ^ (m + 1) = ‖W x‖ * (‖k (dt x)‖ * d ^ e) * ‖P (vv x, xx x)‖ := by
      simp only [hF, f2e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (Real.rpow_pos_of_pos pd ρ), abs_of_pos (inv_pos.2 pd), ee]; ring
    rw [nF]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) g3
    exact pow_le_pow_left₀ (by positivity) (nrm _) N
  have K0 : 0 ≤ K := le_trans (mul_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg (GeneralLinearForms.Proofs₂.HaarGroupIntegrability.m_pos 1).le _)) (by positivity)) (bd 1)
  have hh : (muM μ (m + 1) (m + 1)).IsAddHaarMeasure := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar μ
  have ig : Integrable (fun x : Mx (m + 1) 𝕜 => K * (1 + ‖x‖) ^ (-(N : ℝ))) (muM μ (m + 1) (m + 1)) :=
    (integrable_one_add_norm (by rw [hN]; push_cast; linarith)).const_mul K
  unfold IGc
  refine ig.mono' ?_ (Eventually.of_forall fun x => ?_)
  · refine ((GeneralLinearForms.Proofs₂.HaarGroupIntegrability.measurable_extendByZero₂ F cF).div ?_).aestronglyMeasurable
    have c1 : Continuous fun x : Mx (m + 1) 𝕜 => (of x).det := Continuous.matrix_det continuous_id
    have c2 : Continuous fun x : Mx (m + 1) 𝕜 => ((md (of x).det : ℝ) : ℂ) ^ (m + 1) := by
      unfold md; exact (continuous_ofReal.comp (c1.norm.pow _)).pow _
    exact c2.measurable
  · have p1 : 0 < 1 + ‖x‖ := by positivity
    by_cases h : IsUnit (of x)
    · have := bd h.unit
      have e1 : ex0 F x = F h.unit := by unfold ex0; rw [dif_pos h]
      have e2 : (dt h.unit).val = (of x).det := rfl
      have e3 : (fun a b => h.unit.val a b : Mx (m + 1) 𝕜) = x := rfl
      rw [e2, e3] at this
      rw [e1, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold md; positivity), Real.rpow_neg p1.le, Real.rpow_natCast]
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact this
    · have e1 : ex0 F x = 0 := by unfold ex0; rw [dif_neg h]
      rw [e1, zero_div, norm_zero]; positivity

end GeneralLinearForms.Proofs₂.PartialFourierIntegrability
