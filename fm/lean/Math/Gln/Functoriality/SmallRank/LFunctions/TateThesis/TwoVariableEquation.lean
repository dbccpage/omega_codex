import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
section
open MeasureTheory Complex Filter Set SchwartzMap Topology Matrix
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open scoped Real FourierTransform
noncomputable section
namespace BaseChangeAndInduction.Pc
def sw (Φ : 𝓢(C2, ℂ)) : 𝓢(C2, ℂ) := act (SymplecticTransfer.Jn 2 ℂ) Φ
theorem sw_apply_eq_swap (Φ : 𝓢(C2, ℂ)) (x z : ℂ) : sw Φ (x, z) = Φ (z, x) := by
  simp [sw, act_ap, J_val, Rf]
theorem Dec_Phi (Φ : 𝓢(C2, ℂ)) (M : ℕ) : ∃ A, Dec (⇑Φ) M A := by
  obtain ⟨B, hB⟩ := sn_ex (M + M) Φ
  refine ⟨2 ^ (M + M) * B, fun u v => ?_⟩
  have a := hB.ap (k := M + M) (n := 0) le_rfl (by omega) (u, v)
  rw [norm_iteratedFDeriv_zero] at a
  refine le_trans ?_ a
  have n1 : 1 + ‖u‖ ≤ 1 + ‖((u, v) : C2)‖ := by
    have : ‖u‖ ≤ ‖((u, v) : C2)‖ := le_max_left _ _
    linarith
  have n2 : 1 + ‖v‖ ≤ 1 + ‖((u, v) : C2)‖ := by
    have : ‖v‖ ≤ ‖((u, v) : C2)‖ := le_max_right _ _
    linarith
  calc _ ≤ ‖Φ (u, v)‖ * (1 + ‖((u, v) : C2)‖) ^ M * (1 + ‖((u, v) : C2)‖) ^ M := by gcongr
    _ = _ := by ring
theorem mellin_snd_decay {D : C2 → ℂ} (hm : Measurable D) {A : ℝ} (hD : Dec D 3 A) (k : ℤ) {v : ℂ} (h1 : -1 < v.re) (h2 : v.re < 1 / 2) :
    TC fun x => ∫ y, D (x, y) * chC k v y := by
  have A0 : 0 ≤ A := le_trans (by positivity) (hD 0 0)
  have w := wM_int 3 k h1 (by push_cast; linarith)
  have mχ := LocalHarmonicAnalysis.Lr.Z.measurable_chC₂ k v
  refine ⟨?_, A * ∫ y, ‖wM 3 y * chC k v y‖, fun x => ?_⟩
  · have : StronglyMeasurable (Function.uncurry fun x y : ℂ => D (x, y) * chC k v y) :=
      (hm.mul (mχ.comp measurable_snd)).stronglyMeasurable
    exact this.integral_prod_right.measurable
  · have b : ‖∫ y, D (x, y) * chC k v y‖ ≤ ∫ y, (A * ‖wM 3 x‖) * ‖wM 3 y * chC k v y‖ := by
      refine norm_integral_le_of_norm_le (w.norm.const_mul _) (.of_forall fun y => ?_)
      have := hD.le x y
      rw [norm_mul, norm_mul]
      calc _ ≤ A * (‖wM 3 x‖ * ‖wM 3 y‖) * ‖chC k v y‖ := by gcongr
        _ = _ := by ring
    rw [integral_const_mul] at b
    have p : 0 < (1 + ‖x‖) ^ 3 := by positivity
    rw [wM_norm] at b
    calc _ ≤ (A * ((1 + ‖x‖) ^ 3)⁻¹ * ∫ y, ‖wM 3 y * chC k v y‖) * (1 + ‖x‖) ^ 3 := by gcongr
      _ = _ := by field_simp
theorem TC_of_schwartz (f : 𝓢(ℂ, ℂ)) : TC f := by
  obtain ⟨B, hB⟩ := sn_ex 3 f
  refine ⟨f.continuous.measurable, 2 ^ 3 * B, fun z => ?_⟩
  have a := hB.ap (k := 3) (n := 0) le_rfl (by omega) z
  rw [norm_iteratedFDeriv_zero] at a
  linarith
theorem TC_fourier_of_schwartz (f : 𝓢(ℂ, ℂ)) : TC (FT f) := by
  obtain ⟨m, C, C0, h⟩ := ftdec 3
  obtain ⟨B, hB⟩ := sn_ex m f
  refine ⟨?_, C * B, h f B hB⟩
  have : FT f = fun y => (𝓕 f) (-2 * starRingEnd ℂ y) := funext (ft_eq f)
  rw [this]
  exact ((𝓕 f).continuous.comp (by fun_prop)).measurable
theorem measurable_schwartz_twoVariable (Φ : 𝓢(C2, ℂ)) : Measurable (⇑Φ) := Φ.continuous.measurable
def PartialMellinTransform (Φ : 𝓢(C2, ℂ)) (k : ℤ) (v : ℂ) (x : ℂ) : ℂ := ∫ y, Φ (x, y) * chC k v y
theorem partialMellinTransform_tate_condition (Φ : 𝓢(C2, ℂ)) (k : ℤ) {v : ℂ} (h1 : -1 < v.re) (h2 : v.re < 1 / 2) : TC (PartialMellinTransform Φ k v) := by
  obtain ⟨A, hA⟩ := Dec_Phi Φ 3
  exact mellin_snd_decay (measurable_schwartz_twoVariable Φ) hA k h1 h2
theorem fubini_fourier_partialMellin_eq_integral (Φ : 𝓢(C2, ℂ)) (k : ℤ) {v : ℂ} (h1 : -1 < v.re) (h2 : v.re < 1 / 2) (x : ℂ) :
    FT (PartialMellinTransform Φ k v) (-x) = ∫ y, Bf (sw Φ) y x * chC k v y := by
  obtain ⟨A, hA⟩ := Dec_Phi Φ 3
  have A0 : 0 ≤ A := le_trans (by positivity) (hA 0 0)
  have mχ := LocalHarmonicAnalysis.Lr.Z.measurable_chC₂ k v
  have P := (wM_int 3 0 (v := 0) (by simp) (by simp; norm_num)).mul_prod (wM_int 3 k h1 (by push_cast; linarith))
  have pc : Continuous fun z : ℂ => psi (z * -x) := psi_cont.comp (by fun_prop)
  have I1 : Integrable (fun p : ℂ × ℂ => Φ (p.1, p.2) * chC k v p.2 * psi (p.1 * -x)) (volume.prod volume) := by
    refine Integrable.mono' (P.norm.const_mul A) ?_ (.of_forall fun p => ?_)
    · exact (((measurable_schwartz_twoVariable Φ).mul (mχ.comp measurable_snd)).mul (pc.measurable.comp measurable_fst)).aestronglyMeasurable
    · have := hA.le p.1 p.2
      have c0 : p.1 = 0 ∨ p.1 ≠ 0 := eq_or_ne _ _
      simp only [norm_mul, norm_psi, mul_one]
      have e : ‖chC 0 0 p.1‖ = 1 := by simp [chC]
      rw [e, mul_one]
      calc _ ≤ A * (‖wM 3 p.1‖ * ‖wM 3 p.2‖) * ‖chC k v p.2‖ := by gcongr
        _ = _ := by ring
  calc FT (PartialMellinTransform Φ k v) (-x) = ∫ z, ∫ y, Φ (z, y) * chC k v y * psi (z * -x) := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [PartialMellinTransform, integral_mul_const]
    _ = ∫ y, ∫ z, Φ (z, y) * chC k v y * psi (z * -x) := integral_integral_swap I1
    _ = _ := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [secondFactorIntegratedOperator_apply, sw_apply_eq_swap, ← integral_mul_const]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only; ring
theorem temperedContinuous_B' (Ψ : 𝓢(C2, ℂ)) (k : ℤ) {v : ℂ} (h1 : -1 < v.re) (h2 : v.re < 1 / 2) :
    TC fun x => ∫ y, Bf Ψ y (-x) * chC k v y := by
  obtain ⟨C, b, -, hC⟩ := Bf_dec Ψ 3
  have hD := hC 1
  rw [act_one] at hD
  have hp : Measurable fun p : C2 => ((p.2, -p.1) : C2) := by fun_prop
  have m : Measurable fun p : C2 => Bf Ψ p.2 (-p.1) := (Bf_ms Ψ).comp hp
  have d : Dec (fun p : C2 => Bf Ψ p.2 (-p.1)) 3 (C * hG (1 : G2) ^ b) := fun u v => by
    have := hD v (-u)
    simp only [norm_neg] at this ⊢
    linarith
  exact mellin_snd_decay m d k h1 h2
theorem core (Φ : 𝓢(C2, ℂ)) (L₁ L₂ : ℤ) {w₁ w₂ : ℂ} (a1 : 0 < w₁.re) (a2 : w₁.re < 1) (a3 : 0 < w₂.re) (a4 : w₂.re < 1) :
    ∃ T : ℂ, (∫ x, chC L₁ (w₁ - 1) x * ∫ y, Bf Φ x y * chC L₂ (w₂ - 1) y) =
        (-1) ^ (-L₂) * (gC (-L₂) 0 (1 - w₂) / 2) * T ∧
      (∫ x, chC (-L₁) (-w₁) x * ∫ y, Bf (sw Φ) y x * chC (-L₂) (-w₂) y) = (-1) ^ L₁ * (gC L₁ 0 w₁ / 2) * T := by
  have h1 : -1 < (-w₂).re := by simp; linarith
  have h2 : (-w₂).re < 1 / 2 := by simp; linarith
  set P := PartialMellinTransform Φ (-L₂) (-w₂) with hP
  have tP := partialMellinTransform_tate_condition Φ (-L₂) h1 h2
  have tP' : TC (FT P) := by
    have : FT P = fun x => ∫ y, Bf (sw Φ) y (-x) * chC (-L₂) (-w₂) y := by
      ext y
      have f := fubini_fourier_partialMellin_eq_integral Φ (-L₂) h1 h2 (-y)
      rw [neg_neg] at f
      exact f
    rw [this]
    exact temperedContinuous_B' _ _ h1 h2
  refine ⟨TT L₁ w₁ P, ?_, ?_⟩
  · have e : ∀ x, ∫ y, Bf Φ x y * chC L₂ (w₂ - 1) y = (-1) ^ (-L₂) * (gC (-L₂) 0 (1 - w₂) / 2) * P x := by
      intro x
      have := tate_m (TC_of_schwartz (sl x Φ)) (TC_fourier_of_schwartz _) (-L₂) (w := 1 - w₂) (by simpa using a4) (by simpa using a3)
      simp only [neg_neg, sub_sub_cancel] at this
      have t2 : TT (-L₂) (1 - w₂) (sl x Φ) = P x := by
        simp only [TT, hP, PartialMellinTransform, sl_ap, show 1 - w₂ - 1 = -w₂ by ring]
      rw [t2] at this
      rw [← this]; rfl
    simp only [e, TT]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only; ring
  · have e : ∀ x, ∫ y, Bf (sw Φ) y x * chC (-L₂) (-w₂) y = FT P (-x) := fun x => (fubini_fourier_partialMellin_eq_integral Φ (-L₂) h1 h2 x).symm
    have t := tate_m tP tP' L₁ a1 a2
    simp only [e]
    rw [← t]
    simp only [TT, show 1 - w₁ - 1 = -w₁ by ring]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only; ring
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set SchwartzMap Topology Matrix
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open scoped Real FourierTransform
noncomputable section
namespace BaseChangeAndInduction.Pc
theorem J_d1_val {a : ℂ} (ha : a ≠ 0) : ((SymplecticTransfer.Jn 2 ℂ * BaseChangeAndInduction.d1 a⁻¹ : G2)).val = !![0, 1; a⁻¹, 0] := by
  rw [Units.val_mul, J_val, d1_val (inv_ne_zero ha)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem Bf_act_Jn_mul_d1_inv {a : ℂ} (ha : a ≠ 0) (Φ : 𝓢(C2, ℂ)) (u v : ℂ) :
    Bf (act (SymplecticTransfer.Jn 2 ℂ * BaseChangeAndInduction.d1 a⁻¹) Φ) u v = ((‖a‖ ^ 2 : ℝ) : ℂ) * Bf (sw Φ) u (a * v) := by
  have e : ∀ z, Rf !![0, 1; a⁻¹, 0] (u, z) = (z * a⁻¹, u) := fun z => by simp [Rf]
  have s := int_scale ha fun z => Φ (z * a⁻¹, u) * psi (z * -v)
  have e2 : ∀ b, a * b * a⁻¹ = b := fun b => by field_simp
  simp only [e2] at s
  have z2 : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by simpa using ha
  simp only [secondFactorIntegratedOperator_apply, act_ap, J_d1_val ha, e, sw_apply_eq_swap]
  have s3 : ∫ z, Φ (z, u) * psi (z * -(a * v)) = ∫ b, Φ (b, u) * psi (a * b * -v) := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only
    congr 2; ring
  have o : ((‖a‖ ^ 2 : ℝ) : ℂ) * (((‖a‖ ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, mul_inv_cancel₀ (by simpa using ha)]; simp
  rw [s3, s, ← mul_assoc, o, one_mul]
theorem chC_zero_neg_two {v : ℂ} (hv : v ≠ 0) : chC 0 (-2) v = (((‖v‖ ^ 4)⁻¹ : ℝ) : ℂ) := by
  simp only [chC, zpow_zero, one_mul]
  rw [show (2 * (-2) : ℂ) = ((-4 : ℤ) : ℂ) by norm_num, cpow_intCast]
  simp [_root_.zpow_neg]
section
variable (l₁ l₂ : ℤ) (u₁ u₂ : ℂ)
theorem Wf_J (Φ : 𝓢(C2, ℂ)) {a : ℂ} (ha : a ≠ 0) : Wf l₁ l₂ u₁ u₂ Φ (SymplecticTransfer.Jn 2 ℂ * BaseChangeAndInduction.d1 a⁻¹) =
    (-1) ^ l₁ * chC (-l₁) (-u₁ - 1 / 2) a * ((‖a‖ ^ 2 : ℝ) : ℂ) *
      ∫ v, Bf (sw Φ) v (a / v) * chC (l₁ - l₂) (u₁ - u₂ - 1) v := by
  have d : (SymplecticTransfer.Jn 2 ℂ * BaseChangeAndInduction.d1 a⁻¹ : G2).val.det = -a⁻¹ := by
    rw [J_d1_val ha]; simp [Matrix.det_fin_two_of]
  have c : cg l₁ u₁ (SymplecticTransfer.Jn 2 ℂ * BaseChangeAndInduction.d1 a⁻¹) = (-1) ^ l₁ * chC (-l₁) (-u₁ - 1 / 2) a := by
    rw [cg, d, ch_neg, chC_inv _ _ ha]
    congr 2; ring
  have e : ∫ y, Bf (act (SymplecticTransfer.Jn 2 ℂ * BaseChangeAndInduction.d1 a⁻¹) Φ) y⁻¹ y * chC (l₂ - l₁) (u₂ - u₁ - 1) y =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * ∫ v, Bf (sw Φ) v (a / v) * chC (l₁ - l₂) (u₁ - u₂ - 1) v := by
    rw [← integral_const_mul, ← int_inv (fun y => Bf (act (SymplecticTransfer.Jn 2 ℂ * BaseChangeAndInduction.d1 a⁻¹) Φ) y⁻¹ y * chC (l₂ - l₁) (u₂ - u₁ - 1) y)]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne0] with v hv
    simp only [inv_inv, Bf_act_Jn_mul_d1_inv ha]
    have k : chC (l₂ - l₁) (u₂ - u₁ - 1) v⁻¹ * (((‖v‖ ^ 4)⁻¹ : ℝ) : ℂ) = chC (l₁ - l₂) (u₁ - u₂ - 1) v := by
      rw [chC_inv _ _ hv, ← chC_zero_neg_two hv, chC_mul _ _ _ _ hv]
      congr 1
      · ring
      · ring
    rw [← k, div_eq_mul_inv]
    ring
  rw [Wf, c, e]; ring
theorem Wf_d1' (Φ : 𝓢(C2, ℂ)) {x : ℂ} (hx : x ≠ 0) : Wf l₁ l₂ u₁ u₂ Φ (BaseChangeAndInduction.d1 x) =
    chC l₁ (u₁ + 1 / 2) x * ∫ y, Bf Φ (x / y) y * chC (l₂ - l₁) (u₂ - u₁ - 1) y := by
  have c1 : cg l₁ u₁ 1 = 1 := by simp [cg, chC]
  have e := Wf_d1 l₁ l₂ u₁ u₂ Φ hx 1
  rwa [mul_one, act_one, c1, mul_one] at e
theorem npow (c : ℂ) (x : ℂ) : (‖x‖ : ℂ) ^ c = chC 0 (c / 2) x := by
  simp [chC, mul_div_cancel₀]
theorem complexGamma_shift (l : ℤ) (u s : ℂ) : gC l u s = gC l 0 (s + u) := by
  simp [gC, sub_sub]
theorem complexChar_neg_one (l : ℤ) (v : ℂ) : chC l v (-1) = (-1) ^ l := by
  rw [ch_neg]; simp [chC]
theorem double_zeta_integral_change_of_variables (Φ : 𝓢(C2, ℂ)) (L₁ L₂ : ℤ) {w₁ w₂ : ℂ} (b1 : 0 < w₁.re) (b2 : w₁.re < 1) (b3 : 0 < w₂.re) (b4 : w₂.re < 1) :
    ∫ a, chC L₁ (w₁ - 1) a * ∫ y, Bf Φ (a / y) y * chC (L₂ - L₁) (w₂ - 1 - (w₁ - 1) - 1) y =
      ∫ x, chC L₁ (w₁ - 1) x * ∫ y, Bf Φ x y * chC L₂ (w₂ - 1) y := by
  obtain ⟨C, b, -, hC⟩ := Bf_dec Φ 3
  have hD := hC 1
  rw [act_one] at hD
  exact (unf (Bf_ms Φ) hD L₁ L₂ (v₁ := w₁ - 1) (v₂ := w₂ - 1) (by simpa using b1) (by simpa using b3)
    (by simp; norm_num; linarith) (by simp; norm_num; linarith)).2
theorem zV (Ψ : 𝓢(C2, ℂ)) (L₁ L₂ : ℤ) {w₁ w₂ : ℂ} (b1 : 0 < w₁.re) (b2 : w₁.re < 1) (b3 : 0 < w₂.re) (b4 : w₂.re < 1) :
    ∫ a, chC (-L₁) (-w₁) a * ∫ y, Bf Ψ y (a / y) * chC (-L₂ - -L₁) (-w₂ - -w₁ - 1) y =
      ∫ x, chC (-L₁) (-w₁) x * ∫ y, Bf Ψ y x * chC (-L₂) (-w₂) y := by
  obtain ⟨C', b', -, hC'⟩ := Bf_dec Ψ 3
  have hD' := hC' 1
  rw [act_one] at hD'
  have hp : Measurable fun p : C2 => ((p.2, p.1) : C2) := by fun_prop
  have m' : Measurable fun p : C2 => Bf Ψ p.2 p.1 := (Bf_ms Ψ).comp hp
  have d' : Dec (fun p : C2 => Bf Ψ p.2 p.1) 3 (C' * hG (1 : G2) ^ b') := fun u v => by
    have := hD' v u
    simp only at this ⊢
    linarith
  exact (unf m' d' (-L₁) (-L₂) (v₁ := -w₁) (v₂ := -w₂) (by simpa using b2) (by simpa using b4)
    (by simp; norm_num; linarith) (by simp; norm_num; linarith)).2
theorem zZ (Φ : 𝓢(C2, ℂ)) (l : ℤ) (t : ℝ) (s : ℂ) : Zk (fun x => Wf l₁ l₂ u₁ u₂ Φ (BaseChangeAndInduction.d1 x)) (chC l (t * I)) s =
    ∫ x, chC (l₁ + l) (s + (u₁ + t * I) - 1) x * ∫ y, Bf Φ (x / y) y * chC (l₂ - l₁) (u₂ - u₁ - 1) y := by
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0] with x hx
  rw [Wf_d1' _ _ _ _ Φ hx, npow, dk2]
  have c : chC l₁ (u₁ + 1 / 2) x * chC l (t * I) x * chC 0 ((((2 : ℝ) : ℂ) * (s - 1 / 2) - ((2 : ℝ) : ℂ)) / 2) x = chC (l₁ + l) (s + (u₁ + t * I) - 1) x := by
    rw [chC_mul _ _ _ _ hx, chC_mul _ _ _ _ hx]
    congr 1
    · ring
    · push_cast; ring
  rw [← c]; ring
theorem zZ' (Φ : 𝓢(C2, ℂ)) (l : ℤ) (t : ℝ) (s : ℂ) : Zk (fun x => Wf l₁ l₂ u₁ u₂ Φ (SymplecticTransfer.Jn 2 ℂ * BaseChangeAndInduction.d1 x⁻¹)) (chC (-l) (-(t * I))) (1 - s) =
    (-1) ^ l₁ * ∫ x, chC (-(l₁ + l)) (-(s + (u₁ + t * I))) x * ∫ y, Bf (sw Φ) y (x / y) * chC (l₁ - l₂) (u₁ - u₂ - 1) y := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne0] with x hx
  rw [Wf_J _ _ _ _ Φ hx, npow, dk2]
  have n2 : ((‖x‖ ^ 2 : ℝ) : ℂ) = chC 0 1 x := by
    simp only [chC, zpow_zero, one_mul]
    rw [show (2 * 1 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]; simp
  have c : chC (-l₁) (-u₁ - 1 / 2) x * chC 0 1 x * chC (-l) (-(t * I)) x * chC 0 ((((2 : ℝ) : ℂ) * (1 - s - 1 / 2) - ((2 : ℝ) : ℂ)) / 2) x = chC (-(l₁ + l)) (-(s + (u₁ + t * I))) x := by
    rw [chC_mul _ _ _ _ hx, chC_mul _ _ _ _ hx, chC_mul _ _ _ _ hx]
    congr 1
    · ring
    · push_cast; ring
  rw [n2, ← c]; ring
theorem mul_rearrange_of_sq_eq_one {a b c g₁ g₂ g₂' T : ℂ} (i1 : a * a = 1) (i2 : c * c = 1) (m : g₂ * g₂' = c) :
    a * (a * b * (g₁ / 2) * T) = b * (g₁ * g₂) * (c * (g₂' / 2) * T) := by
  linear_combination (b * (g₁ / 2) * T) * i1 - (b * g₁ * T / 2) * i2 - (b * g₁ * c * T / 2) * m
end
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set SchwartzMap Topology Matrix
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open scoped Real FourierTransform
noncomputable section
namespace BaseChangeAndInduction.Pc
section
variable (l₁ l₂ : ℤ) (u₁ u₂ : ℂ)
theorem whittaker_zeta_functional_equation {α : ℝ} (h1 : |u₁.re| ≤ α) (h2 : |u₂.re| ≤ α) (l : ℤ) (t : ℝ) (Φ : 𝓢(C2, ℂ)) {s : ℂ} (s1 : α < s.re) (s2 : s.re < 1 - α) :
    Zk (fun x => Wf l₁ l₂ u₁ u₂ Φ (SymplecticTransfer.Jn 2 ℂ * BaseChangeAndInduction.d1 x⁻¹)) (chC (-l) (-(t * I))) (1 - s) =
      chC l (t * I) (-1) * (gC (l₁ + l) (u₁ + t * I) s * gC (l₂ + l) (u₂ + t * I) s) *
        Zk (fun x => Wf l₁ l₂ u₁ u₂ Φ (BaseChangeAndInduction.d1 x)) (chC l (t * I)) s := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  have r1 : (s + (u₁ + t * I)).re = s.re + u₁.re := by simp
  have r2 : (s + (u₂ + t * I)).re = s.re + u₂.re := by simp
  have b1 : 0 < (s + (u₁ + t * I)).re := by rw [r1]; linarith
  have b2 : (s + (u₁ + t * I)).re < 1 := by rw [r1]; linarith
  have b3 : 0 < (s + (u₂ + t * I)).re := by rw [r2]; linarith
  have b4 : (s + (u₂ + t * I)).re < 1 := by rw [r2]; linarith
  obtain ⟨T, eU, eV⟩ := core Φ (l₁ + l) (l₂ + l) b1 b2 b3 b4
  have U := double_zeta_integral_change_of_variables Φ (l₁ + l) (l₂ + l) b1 b2 b3 b4
  have V := zV (sw Φ) (l₁ + l) (l₂ + l) b1 b2 b3 b4
  rw [show l₂ + l - (l₁ + l) = l₂ - l₁ by ring, show s + (u₂ + t * I) - 1 - (s + (u₁ + t * I) - 1) - 1 = u₂ - u₁ - 1 by ring] at U
  rw [show -(l₂ + l) - -(l₁ + l) = l₁ - l₂ by ring, show -(s + (u₂ + t * I)) - -(s + (u₁ + t * I)) - 1 = u₁ - u₂ - 1 by ring] at V
  have eZ := (zZ l₁ l₂ u₁ u₂ Φ l t s).trans (U.trans eU)
  have eZ' : Zk (fun x => Wf l₁ l₂ u₁ u₂ Φ (SymplecticTransfer.Jn 2 ℂ * BaseChangeAndInduction.d1 x⁻¹)) (chC (-l) (-(t * I))) (1 - s) = _ :=
    (zZ' l₁ l₂ u₁ u₂ Φ l t s).trans (congrArg _ (V.trans eV))
  rw [eZ, eZ', complexChar_neg_one]
  rw [complexGamma_shift (l₁ + l) (u₁ + t * I) s, complexGamma_shift (l₂ + l) (u₂ + t * I) s, gC_neg]
  have m := gC_mul (l₂ + l) b3 b4
  have i1 : ((-1 : ℂ) ^ l₁) * (-1) ^ l₁ = 1 := by
    rw [← mul_zpow]; simp
  have i2 : ((-1 : ℂ) ^ (l₂ + l)) * (-1) ^ (l₂ + l) = 1 := by
    rw [← mul_zpow]; simp
  rw [zpow_add₀ (a := (-1 : ℂ)) (by norm_num) l₁ l, _root_.zpow_neg, neg1_inv]
  exact mul_rearrange_of_sq_eq_one i1 i2 m
end
end BaseChangeAndInduction.Pc
end
end
section
open MeasureTheory Complex Filter Set SchwartzMap Topology Matrix
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open scoped Real FourierTransform ContDiff
noncomputable section
namespace BaseChangeAndInduction.Pc
def tens {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {q : ℂ → ℂ} (hq : ContDiff ℝ ∞ q) (hd : HasCompactSupport q) :
    𝓢(C2, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun p : C2 => (g p.1 : ℂ) * q p.2)
    (HasCompactSupport.intro (hc.isCompact.prod hd.isCompact) fun p hp => by
      by_cases h1 : p.1 ∈ tsupport g
      · have h2 : p.2 ∉ tsupport q := fun h2 => hp ⟨h1, h2⟩
        simp [image_eq_zero_of_notMem_tsupport h2]
      · simp [image_eq_zero_of_notMem_tsupport h1])
    ((Complex.ofRealCLM.contDiff.comp (hg.comp contDiff_fst)).mul (hq.comp contDiff_snd))
theorem tens_ap {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {q : ℂ → ℂ} (hq : ContDiff ℝ ∞ q) (hd : HasCompactSupport q)
    (p : C2) : tens hg hc hq hd p = (g p.1 : ℂ) * q p.2 := rfl
theorem Bf_tens_eq_mul_fourier {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {q : ℂ → ℂ} (hq : ContDiff ℝ ∞ q) (hd : HasCompactSupport q)
    (x y : ℂ) : Bf (tens hg hc hq hd) x y = (g x : ℂ) * FT q (-y) := by
  simp only [secondFactorIntegratedOperator_apply, tens_ap, FT, ← integral_const_mul, mul_assoc]
def bp : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
def qb (z : ℂ) : ℂ := (bp z : ℂ)
theorem contDiff_qb : ContDiff ℝ ∞ qb := Complex.ofRealCLM.contDiff.comp bp.contDiff
theorem hasCompactSupport_qb : HasCompactSupport qb := bp.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
def qS : 𝓢(ℂ, ℂ) := hasCompactSupport_qb.toSchwartzMap contDiff_qb
theorem coe_qS_eq_qb : (qS : ℂ → ℂ) = qb := rfl
theorem H_cont : Continuous (FT qb) := by
  rw [← coe_qS_eq_qb]
  have : FT qS = fun y => (𝓕 qS) (-2 * starRingEnd ℂ y) := funext (ft_eq qS)
  rw [this]
  exact (𝓕 qS).continuous.comp (by fun_prop)
theorem H_zero : FT qb 0 ≠ 0 := by
  have e : FT qb 0 = ((∫ z, bp z : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp [FT, qb, psi_zero]
  rw [e]
  exact_mod_cast (bp.integral_pos (μ := volume)).ne'
section
variable (l₁ l₂ : ℤ) (u₁ u₂ : ℂ)
theorem exists_ne : ∃ Φ, Wf l₁ l₂ u₁ u₂ Φ 1 ≠ 0 := by
  by_contra hh
  push Not at hh
  set k := chC (l₂ - l₁) (u₂ - u₁ - 1)
  set f : ℂ → ℂ := fun y => (((‖y‖ ^ 4)⁻¹ : ℝ) : ℂ) * (FT qb (-y⁻¹) * k y⁻¹) with hf
  have c1 : cg l₁ u₁ 1 = 1 := by simp [cg, chC]
  have U : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have kc : ContinuousOn k {x | x ≠ 0} := (contDiffOn_complexCharHom _ _).continuousOn
  have ic : ContinuousOn (fun y : ℂ => y⁻¹) ({0}ᶜ : Set ℂ) := continuousOn_inv₀
  have fc : ContinuousOn f ({0}ᶜ : Set ℂ) := by
    refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_)
    · refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.inv₀ (by fun_prop) ?_)
      intro y hy
      have : y ≠ 0 := hy
      positivity
    · exact H_cont.comp_continuousOn ic.neg
    · exact kc.comp ic fun y hy => inv_ne_zero hy
  have Z := U.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := f) (μ := volume)
    (fc.locallyIntegrableOn U.measurableSet) (fun g hg hc _ => by
      have := hh (tens hg hc contDiff_qb hasCompactSupport_qb)
      rw [Wf, c1, one_mul, act_one] at this
      simp only [Bf_tens_eq_mul_fourier] at this
      rw [← int_inv] at this
      rw [← this]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [hf, inv_inv, Complex.real_smul, k]
      ring)
  have E : EqOn f (fun _ => 0) ({0}ᶜ : Set ℂ) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ U fc continuousOn_const
    exact (ae_restrict_iff' U.measurableSet).2 Z
  have H0 : ∀ y : ℂ, y ≠ 0 → FT qb (-y) = 0 := by
    intro y hy
    have := E (show y⁻¹ ∈ ({0}ᶜ : Set ℂ) from inv_ne_zero hy)
    simp only [hf, inv_inv] at this
    have a : (((‖y⁻¹‖ ^ 4)⁻¹ : ℝ) : ℂ) ≠ 0 := by simpa using hy
    have b : k y ≠ 0 := by
      intro h
      have := LocalHarmonicAnalysis.Lr.Z.chC_norm (l₂ - l₁) (u₂ - u₁ - 1) hy
      rw [show chC (l₂ - l₁) (u₂ - u₁ - 1) y = 0 from h, norm_zero] at this
      have p : 0 < ‖y‖ := norm_pos_iff.2 hy
      exact (Real.rpow_pos_of_pos p _).ne this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left a)).resolve_right b
  have : (fun y => FT qb (-y)) = fun _ => 0 :=
    Continuous.ext_on (dense_compl_singleton 0) (H_cont.comp continuous_neg) continuous_const H0
  have := congrFun this 0
  simp only [neg_zero] at this
  exact H_zero this
end
end BaseChangeAndInduction.Pc
end
end
