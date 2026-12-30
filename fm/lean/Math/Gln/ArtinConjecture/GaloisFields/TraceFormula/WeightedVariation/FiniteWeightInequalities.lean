import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.a12_l4n

theorem alg_alpha (Tv Q e Cy K₁ c₁ c₂ Lr M η Cm : ℝ) (hT : 1 ≤ Tv) (hCy : 1 ≤ Cy) (hQ : 0 < Q)
    (hq : Tv ^ e / Cy ≤ Q) (he : 0 ≤ e) (hM : 0 ≤ M) (hCm : 0 ≤ Cm) (hη : 0 ≤ η)
    (hsm : max c₂ 0 * Cm * η ≤ 1 / 2) (hLr1 : 1 ≤ Lr)
    (hLr : Lr ≤ K₁ * Tv ^ c₁ * max 1 (Q * Tv ^ (-e)) ^ c₂) :
    Lr ^ (Cm * (η * M)) * Q ^ (-M) ≤
      max K₁ 1 ^ (Cm * (η * M)) * Cy ^ (M / 2) * Tv ^ (max c₁ 0 * Cm * η * M) * Q ^ (-(M / 2)) *
        Tv ^ (-e * (M / 2)) := by
  have hT0 : 0 < Tv := by linarith
  have hs : 0 ≤ Cm * (η * M) := by positivity
  set m1 := max 1 (Q * Tv ^ (-e)) with hm1
  have hm1' : 1 ≤ m1 := le_max_left _ _
  have hLr' : Lr ≤ max K₁ 1 * Tv ^ max c₁ 0 * m1 ^ max c₂ 0 := by
    refine hLr.trans ?_
    have a1 : Tv ^ c₁ ≤ Tv ^ max c₁ 0 := Real.rpow_le_rpow_of_exponent_le hT (le_max_left _ _)
    have a2 : m1 ^ c₂ ≤ m1 ^ max c₂ 0 := Real.rpow_le_rpow_of_exponent_le hm1' (le_max_left _ _)
    have p1 : 0 ≤ Tv ^ c₁ := Real.rpow_nonneg hT0.le _
    have p2 : 0 ≤ m1 ^ c₂ := Real.rpow_nonneg (by linarith) _
    have p3 : 0 ≤ Tv ^ max c₁ 0 := Real.rpow_nonneg hT0.le _
    rcases le_total K₁ 0 with hK | hK
    · have : K₁ * Tv ^ c₁ * m1 ^ c₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hK p1) p2
      exact this.trans (by positivity)
    · gcongr
      exact le_max_left _ _
  have step1 : Lr ^ (Cm * (η * M)) ≤ max K₁ 1 ^ (Cm * (η * M)) * Tv ^ (max c₁ 0 * Cm * η * M) *
      m1 ^ (max c₂ 0 * Cm * η * M) := by
    calc Lr ^ (Cm * (η * M)) ≤ (max K₁ 1 * Tv ^ max c₁ 0 * m1 ^ max c₂ 0) ^ (Cm * (η * M)) :=
          Real.rpow_le_rpow (by linarith) hLr' hs
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hT0.le _), ← Real.rpow_mul hT0.le,
          ← Real.rpow_mul (by linarith)]
        ring_nf
  have step2 : m1 ^ (max c₂ 0 * Cm * η * M) ≤ m1 ^ (M / 2) :=
    Real.rpow_le_rpow_of_exponent_le hm1' (by nlinarith [le_max_right c₂ 0])
  have hTe : 0 < Tv ^ e := Real.rpow_pos_of_pos hT0 _
  have step3 : m1 ^ (M / 2) * Q ^ (-M) ≤ Cy ^ (M / 2) * Q ^ (-(M / 2)) * Tv ^ (-e * (M / 2)) := by
    have hsplit : Q ^ (-M) = Q ^ (-(M / 2)) * Q ^ (-(M / 2)) := by
      rw [← Real.rpow_add hQ]; ring_nf
    have hCyM : 1 ≤ Cy ^ (M / 2) := Real.one_le_rpow hCy (by linarith)
    have hTeM : Tv ^ (-e * (M / 2)) = (Tv ^ e) ^ (-(M / 2)) := by
      rw [← Real.rpow_mul hT0.le]; ring_nf
    have hQM : 0 ≤ Q ^ (-(M / 2)) := Real.rpow_nonneg hQ.le _
    rcases le_total (Q * Tv ^ (-e)) 1 with hc | hc
    ·
      have : m1 = 1 := by rw [hm1]; exact max_eq_left hc
      rw [this, Real.one_rpow, one_mul, hsplit]
      have h1 : Q ^ (-(M / 2)) ≤ (Tv ^ e / Cy) ^ (-(M / 2)) := by
        rw [Real.rpow_neg hQ.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) hq (by linarith))
      have h2 : (Tv ^ e / Cy) ^ (-(M / 2)) = Cy ^ (M / 2) * Tv ^ (-e * (M / 2)) := by
        rw [Real.div_rpow hTe.le (by linarith), hTeM, Real.rpow_neg (x := Cy) (by linarith) (M / 2), div_inv_eq_mul, mul_comm]
      calc Q ^ (-(M / 2)) * Q ^ (-(M / 2)) ≤ Q ^ (-(M / 2)) * (Cy ^ (M / 2) * Tv ^ (-e * (M / 2))) :=
            mul_le_mul_of_nonneg_left (h1.trans_eq h2) hQM
        _ = Cy ^ (M / 2) * Q ^ (-(M / 2)) * Tv ^ (-e * (M / 2)) := by ring
    · have : m1 = Q * Tv ^ (-e) := by rw [hm1]; exact max_eq_right hc
      rw [this, Real.mul_rpow hQ.le (Real.rpow_nonneg hT0.le _), ← Real.rpow_mul hT0.le]
      have h3 : Q ^ (M / 2) * Q ^ (-M) = Q ^ (-(M / 2)) := by rw [← Real.rpow_add hQ]; ring_nf
      have hp : 0 ≤ Q ^ (-(M / 2)) * Tv ^ (-e * (M / 2)) := mul_nonneg hQM (Real.rpow_nonneg hT0.le _)
      calc Q ^ (M / 2) * Tv ^ (-e * (M / 2)) * Q ^ (-M) = Q ^ (-(M / 2)) * Tv ^ (-e * (M / 2)) := by
            rw [← h3]; ring
        _ ≤ Cy ^ (M / 2) * (Q ^ (-(M / 2)) * Tv ^ (-e * (M / 2))) := le_mul_of_one_le_left hp hCyM
        _ = _ := by ring
  have pK : 0 ≤ max K₁ 1 ^ (Cm * (η * M)) := Real.rpow_nonneg (by positivity) _
  have pT : 0 ≤ Tv ^ (max c₁ 0 * Cm * η * M) := Real.rpow_nonneg hT0.le _
  have pm : 0 ≤ m1 ^ (max c₂ 0 * Cm * η * M) := Real.rpow_nonneg (by linarith) _
  have pQ : 0 ≤ Q ^ (-M) := Real.rpow_nonneg hQ.le _
  calc Lr ^ (Cm * (η * M)) * Q ^ (-M)
      ≤ max K₁ 1 ^ (Cm * (η * M)) * Tv ^ (max c₁ 0 * Cm * η * M) * m1 ^ (max c₂ 0 * Cm * η * M) * Q ^ (-M) :=
        mul_le_mul_of_nonneg_right step1 pQ
    _ ≤ max K₁ 1 ^ (Cm * (η * M)) * Tv ^ (max c₁ 0 * Cm * η * M) * m1 ^ (M / 2) * Q ^ (-M) := by gcongr
    _ = max K₁ 1 ^ (Cm * (η * M)) * Tv ^ (max c₁ 0 * Cm * η * M) * (m1 ^ (M / 2) * Q ^ (-M)) := by ring
    _ ≤ max K₁ 1 ^ (Cm * (η * M)) * Tv ^ (max c₁ 0 * Cm * η * M) *
          (Cy ^ (M / 2) * Q ^ (-(M / 2)) * Tv ^ (-e * (M / 2))) := by gcongr
    _ = _ := by ring

theorem alg_beta (Xv Q Lv B L' CS Ca Cam OS OSp Op Cy M : ℝ) (hX : 1 ≤ Xv) (hQ : 0 < Q) (hLv1 : 1 ≤ Lv)
    (hLv : Lv ≤ Cy * Xv ^ Op) (hB0 : 0 ≤ B) (hB : B ≤ Cy * Xv ^ Op) (hCy : 1 ≤ Cy) (hOp : 0 ≤ Op)
    (hL'1 : 1 ≤ L') (hL' : L' ≤ CS * (Lv * max 1 Q) ^ OS) (hCa : Ca ≤ Cam) (hCam : 0 ≤ Cam) (hOS : OS ≤ OSp)
    (hOSp : 0 ≤ OSp) :
    Ca * L' ^ Ca * (CS * B * (Lv * max 1 Q) ^ OS * Q ^ (-M)) ≤
      (max Ca 0 * max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1))) * Xv ^ (Op * (1 + OSp * (Cam + 1))) *
        max 1 Q ^ (OSp * (Cam + 1)) * Q ^ (-M) := by
  set P := Lv * max 1 Q with hP
  have hm : 1 ≤ max 1 Q := le_max_left _ _
  have hP1 : 1 ≤ P := by nlinarith
  have hP0 : 0 < P := by linarith
  have hX0 : 0 < Xv := by linarith
  have hXO : 1 ≤ Xv ^ Op := Real.one_le_rpow hX hOp
  have hPb : P ≤ Cy * Xv ^ Op * max 1 Q := by rw [hP]; nlinarith
  have hPOS : 0 < P ^ OS := Real.rpow_pos_of_pos hP0 _
  have hCS : 0 < CS := by
    by_contra h
    push_neg at h
    have : CS * P ^ OS ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hPOS.le
    linarith
  have hQM : 0 ≤ Q ^ (-M) := Real.rpow_nonneg hQ.le _
  have hB'' : 0 ≤ CS * B * P ^ OS * Q ^ (-M) := by positivity
  have e1 : P ^ OS ≤ P ^ OSp := Real.rpow_le_rpow_of_exponent_le hP1 hOS
  have hCS1 : CS ≤ max CS 1 := le_max_left _ _
  have hCSp : 0 < max CS 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hL'b : L' ≤ max CS 1 * P ^ OSp :=
    hL'.trans (mul_le_mul hCS1 e1 hPOS.le hCSp.le)
  have e2 : L' ^ Ca ≤ L' ^ Cam := Real.rpow_le_rpow_of_exponent_le hL'1 hCa
  have e3 : L' ^ Cam ≤ max CS 1 ^ Cam * P ^ (OSp * Cam) := by
    calc L' ^ Cam ≤ (max CS 1 * P ^ OSp) ^ Cam := Real.rpow_le_rpow (by linarith) hL'b hCam
      _ = _ := by rw [Real.mul_rpow hCSp.le (Real.rpow_nonneg hP0.le _), ← Real.rpow_mul hP0.le]
  have e4 : CS * B * P ^ OS * Q ^ (-M) ≤ max CS 1 * (Cy * Xv ^ Op) * P ^ OSp * Q ^ (-M) := by
    gcongr
  set γ := OSp * (Cam + 1) with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have e5 : P ^ γ ≤ Cy ^ γ * Xv ^ (Op * γ) * max 1 Q ^ γ := by
    calc P ^ γ ≤ (Cy * Xv ^ Op * max 1 Q) ^ γ := Real.rpow_le_rpow hP0.le hPb hγ0
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow (by linarith) (by positivity),
          ← Real.rpow_mul hX0.le]
  have pL : 0 ≤ L' ^ Ca := Real.rpow_nonneg (by linarith) _
  have pL2 : 0 ≤ L' ^ Cam := Real.rpow_nonneg (by linarith) _
  have pCa : 0 ≤ max Ca 0 := le_max_right _ _
  have pCSc : 0 ≤ max CS 1 ^ Cam := Real.rpow_nonneg hCSp.le _
  have pPc : 0 ≤ P ^ (OSp * Cam) := Real.rpow_nonneg hP0.le _
  have pPs : 0 ≤ P ^ OSp := Real.rpow_nonneg hP0.le _
  have eP : P ^ (OSp * Cam) * P ^ OSp = P ^ γ := by rw [← Real.rpow_add hP0, hγ]; ring_nf
  have eCS : max CS 1 ^ Cam * max CS 1 = max CS 1 ^ (Cam + 1) := by
    rw [Real.rpow_add hCSp, Real.rpow_one]
  have eCy : Cy * Cy ^ γ = Cy ^ (1 + γ) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
  have eX : Xv ^ Op * Xv ^ (Op * γ) = Xv ^ (Op * (1 + γ)) := by rw [← Real.rpow_add hX0]; ring_nf
  calc Ca * L' ^ Ca * (CS * B * P ^ OS * Q ^ (-M))
      ≤ max Ca 0 * L' ^ Ca * (CS * B * P ^ OS * Q ^ (-M)) := by
        gcongr; exact le_max_left _ _
    _ ≤ max Ca 0 * L' ^ Cam * (max CS 1 * (Cy * Xv ^ Op) * P ^ OSp * Q ^ (-M)) := by gcongr
    _ ≤ max Ca 0 * (max CS 1 ^ Cam * P ^ (OSp * Cam)) * (max CS 1 * (Cy * Xv ^ Op) * P ^ OSp * Q ^ (-M)) := by
        gcongr
    _ = max Ca 0 * (max CS 1 ^ Cam * max CS 1) * Cy * Xv ^ Op * (P ^ (OSp * Cam) * P ^ OSp) * Q ^ (-M) := by ring
    _ = max Ca 0 * max CS 1 ^ (Cam + 1) * Cy * Xv ^ Op * P ^ γ * Q ^ (-M) := by rw [eCS, eP]
    _ ≤ max Ca 0 * max CS 1 ^ (Cam + 1) * Cy * Xv ^ Op * (Cy ^ γ * Xv ^ (Op * γ) * max 1 Q ^ γ) * Q ^ (-M) := by
        gcongr
    _ = max Ca 0 * max CS 1 ^ (Cam + 1) * (Cy * Cy ^ γ) * (Xv ^ Op * Xv ^ (Op * γ)) * max 1 Q ^ γ * Q ^ (-M) := by ring
    _ = _ := by rw [eCy, eX]

theorem alg_final (Tv Xv Q e Cy K₁ c₁ c₂ Lr M η Cm rf2 Rf2 Lv B L' CS Ca Cam OS OSp Op : ℝ)
    (hT : 1 ≤ Tv) (hX : 1 ≤ Xv) (hCy : 1 ≤ Cy) (hQ : 0 < Q) (hq : Tv ^ e / Cy ≤ Q) (he : 0 ≤ e) (hM : 0 ≤ M)
    (hCm : 0 ≤ Cm) (hη : 0 ≤ η) (hsm : max c₂ 0 * Cm * η ≤ 1 / 2) (hLr1 : 1 ≤ Lr)
    (hLr : Lr ≤ K₁ * Tv ^ c₁ * max 1 (Q * Tv ^ (-e)) ^ c₂) (hrf : 0 ≤ rf2) (hRf : rf2 ≤ Rf2)
    (hLv1 : 1 ≤ Lv) (hLv : Lv ≤ Cy * Xv ^ Op) (hB0 : 0 ≤ B) (hB : B ≤ Cy * Xv ^ Op) (hOp : 0 ≤ Op)
    (hL'1 : 1 ≤ L') (hL' : L' ≤ CS * (Lv * max 1 Q) ^ OS) (hCa : Ca ≤ Cam) (hCa0 : max Ca 0 ≤ Cam) (hCam : 0 ≤ Cam)
    (hOS : OS ≤ OSp) (hOSp : 0 ≤ OSp) :
    rf2 * Lr ^ (Cm * (η * M)) * (Ca * L' ^ Ca * (CS * B * (Lv * max 1 Q) ^ OS * Q ^ (-M))) ≤
      (Rf2 * (Cam * max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1))) * max K₁ 1 ^ (Cm * (η * M)) * Cy ^ (M / 2)) *
        Tv ^ (max c₁ 0 * Cm * η * M) * Xv ^ (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1)) *
        max 1 Q ^ (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1)) * Q ^ (-(M / 2)) * Tv ^ (-e * (M / 2)) := by
  have hb := alg_beta Xv Q Lv B L' CS Ca Cam OS OSp Op Cy M hX hQ hLv1 hLv hB0 hB hCy hOp hL'1 hL' hCa hCam hOS hOSp
  have ha := alg_alpha Tv Q e Cy K₁ c₁ c₂ Lr M η Cm hT hCy hQ hq he hM hCm hη hsm hLr1 hLr
  set γ := OSp * (Cam + 1)
  set O' := Op * (1 + γ) + γ
  have hγ : 0 ≤ γ := by positivity
  have hT0 : 0 < Tv := by linarith
  have pLr : 0 ≤ Lr ^ (Cm * (η * M)) := Real.rpow_nonneg (by linarith) _
  have pXa : 0 ≤ Xv ^ (Op * (1 + γ)) := Real.rpow_nonneg (by linarith) _
  have pmg : 0 ≤ max 1 Q ^ γ := Real.rpow_nonneg (by linarith [le_max_left 1 Q]) _
  have pKb : 0 ≤ Cam * max CS 1 ^ (Cam + 1) * Cy ^ (1 + γ) := by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ max CS 1 by linarith [le_max_right CS 1]) (Cam + 1)
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ Cy by linarith) (1 + γ)
    positivity
  have hKb : max Ca 0 * max CS 1 ^ (Cam + 1) * Cy ^ (1 + γ) ≤ Cam * max CS 1 ^ (Cam + 1) * Cy ^ (1 + γ) := by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ max CS 1 by linarith [le_max_right CS 1]) (Cam + 1)
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ Cy by linarith) (1 + γ)
    gcongr
  have x1 : Xv ^ (Op * (1 + γ)) ≤ Xv ^ O' := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hOpγ : 0 ≤ Op * (1 + γ) := by positivity
  have x2 : max 1 Q ^ γ ≤ max 1 Q ^ O' :=
    Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith)
  have pQ : 0 ≤ Q ^ (-M) := Real.rpow_nonneg hQ.le _
  have pR : 0 ≤ max K₁ 1 ^ (Cm * (η * M)) * Cy ^ (M / 2) * Tv ^ (max c₁ 0 * Cm * η * M) * Q ^ (-(M / 2)) *
      Tv ^ (-e * (M / 2)) := by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ max K₁ 1 by linarith [le_max_right K₁ 1]) (Cm * (η * M))
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ Cy by linarith) (M / 2)
    have := Real.rpow_nonneg hT0.le (max c₁ 0 * Cm * η * M)
    have := Real.rpow_nonneg hQ.le (-(M / 2))
    have := Real.rpow_nonneg hT0.le (-e * (M / 2))
    positivity
  calc rf2 * Lr ^ (Cm * (η * M)) * (Ca * L' ^ Ca * (CS * B * (Lv * max 1 Q) ^ OS * Q ^ (-M)))
      ≤ rf2 * Lr ^ (Cm * (η * M)) * ((max Ca 0 * max CS 1 ^ (Cam + 1) * Cy ^ (1 + γ)) * Xv ^ (Op * (1 + γ)) *
          max 1 Q ^ γ * Q ^ (-M)) := mul_le_mul_of_nonneg_left hb (mul_nonneg hrf pLr)
    _ ≤ Rf2 * Lr ^ (Cm * (η * M)) * ((Cam * max CS 1 ^ (Cam + 1) * Cy ^ (1 + γ)) * Xv ^ O' *
          max 1 Q ^ O' * Q ^ (-M)) := by
        have pXO : 0 ≤ Xv ^ O' := Real.rpow_nonneg (by linarith) _
        have in1 : (max Ca 0 * max CS 1 ^ (Cam + 1) * Cy ^ (1 + γ)) * Xv ^ (Op * (1 + γ)) * max 1 Q ^ γ * Q ^ (-M) ≤
            (Cam * max CS 1 ^ (Cam + 1) * Cy ^ (1 + γ)) * Xv ^ O' * max 1 Q ^ O' * Q ^ (-M) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hKb x1 pXa pKb) x2 pmg (mul_nonneg pKb pXO)) pQ
        have in0 : 0 ≤ (max Ca 0 * max CS 1 ^ (Cam + 1) * Cy ^ (1 + γ)) * Xv ^ (Op * (1 + γ)) * max 1 Q ^ γ * Q ^ (-M) := by
          have := Real.rpow_nonneg (show (0 : ℝ) ≤ max CS 1 by linarith [le_max_right CS 1]) (Cam + 1)
          have := Real.rpow_nonneg (show (0 : ℝ) ≤ Cy by linarith) (1 + γ)
          have : 0 ≤ max Ca 0 := le_max_right _ _
          positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_right hRf pLr) in1 in0 (mul_nonneg (hrf.trans hRf) pLr)
    _ = Rf2 * (Cam * max CS 1 ^ (Cam + 1) * Cy ^ (1 + γ)) * Xv ^ O' * max 1 Q ^ O' *
          (Lr ^ (Cm * (η * M)) * Q ^ (-M)) := by ring
    _ ≤ Rf2 * (Cam * max CS 1 ^ (Cam + 1) * Cy ^ (1 + γ)) * Xv ^ O' * max 1 Q ^ O' *
          (max K₁ 1 ^ (Cm * (η * M)) * Cy ^ (M / 2) * Tv ^ (max c₁ 0 * Cm * η * M) * Q ^ (-(M / 2)) *
            Tv ^ (-e * (M / 2))) := by
        have : 0 ≤ Rf2 := hrf.trans hRf
        have := Real.rpow_nonneg (show (0 : ℝ) ≤ Xv by linarith) O'
        have := Real.rpow_nonneg (show (0 : ℝ) ≤ max 1 Q by linarith [le_max_left 1 Q]) O'
        gcongr
    _ = _ := by ring

end ArtinGaloisProofs.a12_l4n
