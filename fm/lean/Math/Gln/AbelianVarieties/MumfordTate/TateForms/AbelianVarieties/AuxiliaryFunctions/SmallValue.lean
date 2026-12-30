import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.Zeros
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ComplexEstimates.SmallFromZeros
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.SiegelLemma
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.SmallValueEstimates

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem core_small (hF : Facts g) (hg : 0 < g) (J : Type) [Fintype J] [DecidableEq J] :
    ∃ r₀ > (0 : ℝ), ∀ (P : Pt g) (j : ℕ) (W : Submodule ℚ (Ten ℚ J (g + g))), AllFix P.X j W →
    ∀ (T : Type) [Fintype T] (p : ℕ) [Fact p.Prime] (A : ℕ), ∃ C : ℕ, ∀ ν ≥ C,
      ∀ (S : Sys (g + g) ν (ν ^ C)) (ψ₀ : T → Ten (ZMod (p ^ ν)) J (g + g)), S.IsAdmissibleSystem₂ p (ν ^ 4) →
      ∃ e : Fin (ν ^ C) → ℤ, e ≠ 0 ∧ (∀ i, |e i| ≤ 1) ∧
        ∀ (k : Mat ℝ (g + g)) (β : Mat ℚ (g + g)) (d : ℕ) (w : T → Ten ℚ J (g + g))
          (ψ : T → Ten ℤ J (g + g)), Reach (bc ℝ W) r₀ ν P.k k → IsSymplecticMatrix β → Den d β → d ≤ ν ^ A →
          nm (qr β) ≤ Real.exp ν → (∀ t, w t ∈ W) → (∀ t i, |(w t i : ℝ)| ≤ ν ^ A) →
          (∀ t, ev (w t) β = fun i => (ψ t i : ℚ)) →
          ‖S.fe j ψ₀ e (X0 (per (cx (k * qr β)))) (md _ ψ)‖ ≤ Real.exp (-Real.exp (ν ^ 2)) := by
  classical
  obtain ⟨r₀, hr₀, -, hmove⟩ := move g J
  refine ⟨r₀, hr₀, ?_⟩
  intro P j W hW T _ p _ A
  obtain ⟨a, hz⟩ := Pt.zeros (T := T) (p := p) hF hg P hW
  obtain ⟨ρ, C', hρ, htiny⟩ := tiny_of_zeros W P.sp
  obtain ⟨c, hc, hc1, hmv⟩ := hmove ρ hρ
  obtain ⟨Cf, hCf, hfe⟩ := Sys.auxiliaryFunction_bound₂ (T := T) (J := J) g p
  obtain ⟨Cp, hCp, hper⟩ := per_bound g
  obtain ⟨Cv, hCv, hvth⟩ := norm_thetaSeries_le_mul_pow g
  obtain ⟨Av, av, hAv, hvp⟩ := norm_thetaSeries_period_le hg
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card T * Fintype.card (J → Fin (g + g)) = m := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K1, Fintype.card (CharacteristicVector₂ (g + g) → CharacteristicVector₂ (g + g) × Fin 32) = K1 := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a * m + 4 * a + 14 = a' := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, (A + 5) * a' = E := ⟨_, rfl⟩
  obtain ⟨Cs, hsg⟩ := siegel g a'
  have hnk1 : 1 ≤ nm P.k := IsSymplecticMatrix.one_le_matrixNorm_of_isSymplectic P.sp hg
  have hKβ1 : 1 ≤ 1 + nm (1 : Mat ℝ (g + g)) := by
    have := matrixNorm_nonneg₅ (1 : Mat ℝ (g + g)); linarith
  have hK01 : 1 ≤ Av * nm P.k ^ av := one_le_mul_of_one_le_of_one_le hAv (one_le_pow₀ hnk1)
  obtain ⟨N₁, hN₁0, hN₁⟩ := eventually_mul_pow_le_exp₂ (2 * Cf * (Av * nm P.k ^ av + 3 * av)) 7
  have hK1n : (0 : ℝ) ≤ K1 * 3 ^ m := by positivity
  have hCv0 : 0 ≤ Cv := by linarith
  have hCfn : 0 ≤ Cf * (Cv * 2 ^ g + ((E * g : ℕ) : ℝ) + 1) :=
    mul_nonneg hCf (add_nonneg (add_nonneg (mul_nonneg hCv0 (by positivity)) (Nat.cast_nonneg _)) zero_le_one)
  have hKβn : 0 ≤ (1 + nm (1 : Mat ℝ (g + g))) ^ Fintype.card J := pow_nonneg (by linarith) _
  have hlogc : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
  obtain ⟨C, hC1, hC2⟩ : ∃ C : ℕ, (A + 5) * Cs ≤ C ∧ (1 + a + Cs + K1 * 3 ^ m +
      Cf * (Cv * 2 ^ g + ((E * g : ℕ) : ℝ) + 1) + Cp + (1 + nm (1 : Mat ℝ (g + g))) ^ Fintype.card J +
      (2 * C' + A + 1) + N₁ + (2 - Real.log c) : ℝ) ≤ C :=
    ⟨max ((A + 5) * Cs) ⌈(1 + a + Cs + K1 * 3 ^ m +
      Cf * (Cv * 2 ^ g + ((E * g : ℕ) : ℝ) + 1) + Cp + (1 + nm (1 : Mat ℝ (g + g))) ^ Fintype.card J +
      (2 * C' + A + 1) + N₁ + (2 - Real.log c) : ℝ)⌉₊, le_max_left _ _,
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)⟩
  refine ⟨C, ?_⟩
  intro ν hν S ψ₀ hS
  have hxN := hC2.trans (show (C : ℝ) ≤ ν by exact_mod_cast hν)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hCs0 : (0 : ℝ) ≤ Cs := Nat.cast_nonneg _
  have hC'0 : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  set x : ℝ := (ν : ℝ) with hx_def
  have hx1 : 1 ≤ x := by linarith
  set Q : ℝ := x ^ (A + 5) with hQ_def
  have hx5 : x ≤ x ^ 5 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 5 := pow_le_pow_right₀ hx1 (by norm_num)
  have hxQ : x ≤ Q := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ Q := pow_le_pow_right₀ hx1 (by omega)
  have hQ1 : 1 ≤ Q := hx1.trans hxQ
  have hQa' : Q ^ a' = x ^ E := by rw [hQ_def, ← pow_mul, hE]
  have hE14 : 14 ≤ E := by
    rw [← hE]
    calc 14 ≤ a' := by omega
      _ ≤ (A + 5) * a' := Nat.le_mul_of_pos_left _ (by omega)
  have hS4 : S.IsAdmissibleSystem₂ p Q := hS.mono (pow_le_pow_right₀ hx1 (by omega))
  set B : ℕ := ⌊Q ^ a⌋₊ with hB
  have hBle : (B : ℝ) ≤ Q ^ a := Nat.floor_le (by positivity)
  let ψof : (T × (J → Fin (g + g)) → Fin (2 * B + 1)) → T → Ten ℤ J (g + g) :=
    fun φ t I => ((φ (t, I) : ℕ) : ℤ) - B
  let f : Fin (ν ^ C) → (CharacteristicVector₂ (g + g) → CharacteristicVector₂ (g + g) × Fin 32) × (T × (J → Fin (g + g)) → Fin (2 * B + 1)) →
      Mat ℂ g → ℂ := fun i c Ω => S.fv j ψ₀ i (tw c.1 Ω) (md (p ^ ν) (ψof c.2))
  have hcard : (Fintype.card ((CharacteristicVector₂ (g + g) → CharacteristicVector₂ (g + g) × Fin 32) ×
      (T × (J → Fin (g + g)) → Fin (2 * B + 1))) : ℝ) ≤ Q ^ a' := by
    have h2 : Fintype.card (T × (J → Fin (g + g)) → Fin (2 * B + 1)) = (2 * B + 1) ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, hm]
    rw [Fintype.card_prod, hK1, h2]
    exact box_count_le_pow K1 m a a' B Q hQ1 hBle (by linarith) (by omega)
  have hCsQ : (Cs : ℝ) ≤ Q := by linarith
  have hQr : Q ^ Cs ≤ ((ν ^ C : ℕ) : ℝ) := by
    push_cast
    rw [hQ_def, ← pow_mul]
    exact pow_le_pow_right₀ hx1 hC1
  have hrQ : ((ν ^ C : ℕ) : ℝ) ≤ Real.exp Q :=
    hS.2.2.2.2.2.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hx1 (by omega)))
  obtain ⟨e, he0, he1, hsm⟩ := hsg Q (ν ^ C) _ f hCsQ hQr hrQ hcard (by
    intro i c Ω hR
    have hH1 : 1 ≤ 2 * Q ^ a' := by have := one_le_pow₀ hQ1 (n := a'); linarith
    refine ⟨?_, Sys.auxiliaryCoordinate_differentiableAt (by linarith) hR c.1 i⟩
    have hX : ∀ β y, ‖tw c.1 Ω β y‖ ≤ Real.exp (Cv * 2 ^ g + ((E * g : ℕ) : ℝ) * x + 1) := by
      intro β y
      rw [norm_twisted_theta_eq]
      calc _ ≤ Cv * (2 * Q ^ a') ^ g := hvth _ Ω _ hH1 hR
        _ ≤ _ := by rw [hQa']; exact mul_two_mul_pow_pow_le_exp Cv x g E hx1
    have hL1 : 1 ≤ Cv * 2 ^ g + ((E * g : ℕ) : ℝ) * x + 1 := by
      have : 0 ≤ Cv * 2 ^ g := mul_nonneg hCv0 (by positivity)
      have : 0 ≤ ((E * g : ℕ) : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    have h := ((hfe ν (ν ^ C) j S ψ₀ (md (p ^ ν) (ψof c.2)) (fun _ => 0) (tw c.1 Ω) (x ^ 4) _ hS
      (one_le_pow₀ hx1) hL1 (by simp)).1 hX).2 i
    refine h.trans (Real.exp_le_exp.mpr ?_)
    rw [hQa']
    exact siegel_parameter_inequality Cf Cv x g E hCf hCv0 hx1 hE14 (by linarith))
  refine ⟨e, he0, he1, ?_⟩
  intro k β d w ψ hR hβ hd hdA hβn hw hwb hev
  have hsmall : ∀ τ (ψ' : T → Ten ℤ J (g + g)) s, IsSymplecticMatrix s → nm s ≤ Q ^ a →
      (∀ t i, |(ψ' t i : ℝ)| ≤ Q ^ a) →
      ‖S.fe j ψ₀ e (tw τ (per (cx s))) (md _ ψ')‖ ≤ Real.exp (-Q ^ a) := by
    intro τ ψ' s hs hns hψ'
    have hbox : ∀ t I, -(B : ℤ) ≤ ψ' t I ∧ ψ' t I ≤ B := fun t I => int_mem_floor_box_of_abs_le (hψ' t I)
    let φ : T × (J → Fin (g + g)) → Fin (2 * B + 1) := fun q =>
      ⟨(ψ' q.1 q.2 + B).toNat, by have := hbox q.1 q.2; omega⟩
    have hφ : ψof φ = ψ' := by
      funext t I
      have := hbox t I
      simp only [ψof, φ]
      omega
    obtain ⟨hPn, hPr⟩ := hper s hs
    have hns1 : 1 ≤ nm s := IsSymplecticMatrix.one_le_matrixNorm_of_isSymplectic hs hg
    have hQa : 1 ≤ Q ^ a := one_le_pow₀ hQ1
    have hΩn : nm (per (cx s)) ≤ Q ^ a' := by
      calc nm (per (cx s)) ≤ Cp * nm s ^ 4 := hPn
        _ ≤ Q * (Q ^ a) ^ 4 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) hns 4) (by positivity) (by linarith)
        _ = Q ^ (4 * a + 1) := by ring
        _ ≤ Q ^ a' := pow_le_pow_right₀ hQ1 (by omega)
    have hΩr : Reg (Q ^ a') (per (cx s)) := by
      refine period_matrix_condition_mono hPr (mul_pos (by linarith) (pow_pos (by linarith) 2)) ?_
      calc Cp * nm s ^ 2 ≤ Q * (Q ^ a) ^ 2 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) hns 2) (by positivity) (by linarith)
        _ = Q ^ (2 * a + 1) := by ring
        _ ≤ Q ^ a' := pow_le_pow_right₀ hQ1 (by omega)
    have h' : ‖S.fe j ψ₀ e (tw τ (per (cx s))) (md (p ^ ν) (ψof φ))‖ ≤ Real.exp (-Q ^ a') :=
      hsm (τ, φ) (per (cx s)) hΩr hΩn
    rw [hφ] at h'
    exact h'.trans (Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ hQ1 (by omega))))
  have hzero := hz Q ν (ν ^ C) S e ψ₀ (by linarith) hS4 he1 hsmall
  have hβq : IsSymplecticMatrix (qr β) := hβ.map (Rat.castHom ℝ)
  set Φ : Mat ℂ (g + g) → ℂ := fun M => S.fe j ψ₀ e (X0 (per (M * cx (qr β)))) (md (p ^ ν) ψ)
    with hΦ
  have hHol : Hol Φ :=
    (Sys.holomorphic_auxiliaryFunction (S := S) (j := j) (ψ₀ := ψ₀) (e := e) (ψ := md (p ^ ν) ψ)).mul_right hβq
  set L₂ : ℝ := Cf * (x ^ 4) ^ 3 * (Av * nm P.k ^ av + av * (2 * x + 1)) with hL₂
  have hLx1 : 1 ≤ Av * nm P.k ^ av + av * (2 * x + 1) := by
    have : 0 ≤ (av : ℝ) * (2 * x + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  have hL₂0 : 0 ≤ L₂ := mul_nonneg (mul_nonneg hCf (by positivity)) (by linarith)
  have hΦb : ∀ s, IsSymplecticMatrix s → nm s ≤ 2 ^ (ν + 1) * nm P.k → ‖Φ (cx s)‖ ≤ Real.exp L₂ := by
    intro s hs hns
    have hs' : IsSymplecticMatrix (s * qr β) := hs.mul hβq
    have e1 : Φ (cx s) = S.fe j ψ₀ e (X0 (per (cx (s * qr β)))) (md (p ^ ν) ψ) := by
      simp only [hΦ, complexifyMatrix_mul₂]
    rw [e1]
    have hn' : nm (s * qr β) ≤ 2 ^ (ν + 1) * nm P.k * Real.exp x :=
      (matrixNorm_mul_le₄ _ _).trans (mul_le_mul hns hβn (matrixNorm_nonneg₅ _) (mul_nonneg (by positivity) (by linarith)))
    have hX : ∀ b y, ‖X0 (per (cx (s * qr β))) b y‖ ≤
        Real.exp (Av * nm P.k ^ av + av * (2 * x + 1)) := by
      intro b y
      rw [norm_thetaCoordinate_eq_norm_theta_add]
      calc _ ≤ Av * nm (s * qr β) ^ av := hvp _ _ hs'
        _ ≤ Av * (2 ^ (ν + 1) * nm P.k * Real.exp x) ^ av :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (matrixNorm_nonneg₅ _) hn' av) (by linarith)
        _ ≤ _ := mul_two_pow_exp_pow_le_exp Av (nm P.k) av ν hAv hnk1
    exact ((hfe ν (ν ^ C) j S ψ₀ (md (p ^ ν) ψ) e _ (x ^ 4) _ hS (one_le_pow₀ hx1) hLx1 he1).1 hX).1
  set Lc : ℕ := ⌈Real.exp (x ^ 3)⌉₊ with hLc
  have hLc2 : 2 ≤ Lc := by
    have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
    have h1 : (2 : ℝ) ≤ Real.exp (x ^ 3) := by linarith [Real.add_one_le_exp (x ^ 3)]
    have h2 : (2 : ℝ) ≤ Lc := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hLcle : (Lc : ℝ) ≤ Real.exp (x ^ 3) + 1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hLcge : Real.exp (x ^ 3) ≤ Lc := Nat.le_ceil _
  have hzeros : ∀ β' ∈ stabG W, ∀ e' : ℕ, Den e' β' → e' ≤ Lc ^ C' → nm (qr β' - 1) ≤ 1 →
      Φ (cx (P.k * qr β')) = 0 := by
    intro β' hβ' e' hde' he' hβ'n
    have hβ'sp : IsSymplecticMatrix β' := hβ'.1
    have hinv : β'⁻¹ ∈ stabG W := inv_mem_stabilizerGroup hβ'
    have e1 : Φ (cx (P.k * qr β')) =
        S.fe j ψ₀ e (X0 (per (cx (P.k * qr (β' * β))))) (md (p ^ ν) ψ) := by
      simp only [hΦ, ← complexifyMatrix_mul₂, qr_mul, mul_assoc]
    rw [e1]
    refine hzero (β' * β) (e' * d) (fun t => ev (w t) β'⁻¹) ψ (hβ'sp.mul hβ) (hde'.mul hd) ?_
      (fun t => hinv.2 (w t) (hw t)) ?_ ?_
    · exact denominator_product_le_exp_pow x A C' e' d Lc hx1 (by linarith) hLcle he' (by rw [hx_def]; exact_mod_cast hdA)
    · intro t i
      have hq' : IsSymplecticMatrix (qr β') := hβ'sp.map (Rat.castHom ℝ)
      have hn1 : nm (qr β') ≤ 1 + nm (1 : Mat ℝ (g + g)) := by
        calc nm (qr β') = nm ((qr β' - 1) + 1) := by rw [sub_add_cancel]
          _ ≤ nm (qr β' - 1) + nm (1 : Mat ℝ (g + g)) := nm_add _ _
          _ ≤ _ := by linarith
      have hinvn : nm (qr β'⁻¹) ≤ 1 + nm (1 : Mat ℝ (g + g)) := by
        rw [qr_inv, hq'.matrixNorm_inv_of_isSymplectic]; exact hn1
      have hmap : ((ev (w t) β'⁻¹ i : ℚ) : ℝ) = ev (fun I => ((w t I : ℚ) : ℝ)) (qr β'⁻¹) i :=
        congrFun (ev_map (Rat.castHom ℝ) (w t) β'⁻¹) i
      rw [hmap]
      calc |ev (fun I => ((w t I : ℚ) : ℝ)) (qr β'⁻¹) i|
          ≤ x ^ A * nm (qr β'⁻¹) ^ Fintype.card J :=
            abs_tensor_eval_le _ _ (by positivity) (fun I => hwb t I) i
        _ ≤ x ^ A * (1 + nm (1 : Mat ℝ (g + g))) ^ Fintype.card J :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (matrixNorm_nonneg₅ _) hinvn _) (by positivity)
        _ ≤ x ^ A * x ^ 5 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Q := by rw [hQ_def, pow_add]
    · intro t
      rw [ev_mul, ← mul_assoc,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hβ'sp.isUnit), one_mul]
      exact hev t
  have h2 : (2 : ℝ) * nm P.k ≤ 2 ^ (ν + 1) * nm P.k := by
    have : (2 : ℝ) ≤ 2 ^ (ν + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (ν + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have htin := htiny Φ Lc (Real.exp L₂) hHol hLc2 (fun s hs hns => hΦb s hs (hns.trans h2)) hzeros
  have e2 : Real.exp L₂ * Real.exp (-(Lc : ℝ)) = Real.exp (-((Lc : ℝ) - L₂)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e2] at htin
  have hmv' := hmv (bc ℝ W) Φ ν P.k k ((Lc : ℝ) - L₂) L₂ hHol P.sp hR hL₂0 hΦb htin
  have e3 : Φ (cx k) = S.fe j ψ₀ e (X0 (per (cx (k * qr β)))) (md (p ^ ν) ψ) := by
    simp only [hΦ, complexifyMatrix_mul₂]
  rw [e3] at hmv'
  refine hmv'.trans (Real.exp_le_exp.mpr ?_)
  exact small_value_exponent_le_neg_exp_sq x c L₂ Lc ν hx_def hx1 hc hc1 hL₂0
    (polynomial_bound_le_exp_sq Cf (Av * nm P.k ^ av) x N₁ av hCf (by linarith) hx1 hN₁ (by linarith)) (by linarith) hLcge

end MumfordTateTateForms
