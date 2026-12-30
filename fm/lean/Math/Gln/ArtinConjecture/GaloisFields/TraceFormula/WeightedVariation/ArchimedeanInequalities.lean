import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.DyadicSum
import Mathlib.Algebra.Order.Chebyshev
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.a12_l4n

theorem archimedean_weight_power_inequality (c Xv Q Lv B L' CS Ca Cam OS OSp Op Cy M : ℝ) (hX : 1 ≤ Xv) (hQ : 0 < Q) (hLv1 : 1 ≤ Lv)
    (hLv : Lv ≤ Cy * Xv ^ Op) (hB0 : 0 ≤ B) (hB : B ≤ Cy * Xv ^ Op) (hCy : 1 ≤ Cy) (hOp : 0 ≤ Op)
    (hL'1 : 1 ≤ L') (hL' : L' ≤ CS * (Lv * max 1 Q) ^ OS) (hCa : Ca ≤ Cam) (hCam : 0 ≤ Cam) (hOS : OS ≤ OSp)
    (hOSp : 0 ≤ OSp) :
    c * L' ^ Ca * (CS * B * (Lv * max 1 Q) ^ OS * Q ^ (-M)) ≤
      (max c 0 * max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1))) * Xv ^ (Op * (1 + OSp * (Cam + 1))) *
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
  have pCa : 0 ≤ max c 0 := le_max_right _ _
  have pCSc : 0 ≤ max CS 1 ^ Cam := Real.rpow_nonneg hCSp.le _
  have pPc : 0 ≤ P ^ (OSp * Cam) := Real.rpow_nonneg hP0.le _
  have pPs : 0 ≤ P ^ OSp := Real.rpow_nonneg hP0.le _
  have eP : P ^ (OSp * Cam) * P ^ OSp = P ^ γ := by rw [← Real.rpow_add hP0, hγ]; ring_nf
  have eCS : max CS 1 ^ Cam * max CS 1 = max CS 1 ^ (Cam + 1) := by
    rw [Real.rpow_add hCSp, Real.rpow_one]
  have eCy : Cy * Cy ^ γ = Cy ^ (1 + γ) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
  have eX : Xv ^ Op * Xv ^ (Op * γ) = Xv ^ (Op * (1 + γ)) := by rw [← Real.rpow_add hX0]; ring_nf
  calc c * L' ^ Ca * (CS * B * P ^ OS * Q ^ (-M))
      ≤ max c 0 * L' ^ Ca * (CS * B * P ^ OS * Q ^ (-M)) := by
        gcongr; exact le_max_left _ _
    _ ≤ max c 0 * L' ^ Cam * (max CS 1 * (Cy * Xv ^ Op) * P ^ OSp * Q ^ (-M)) := by gcongr
    _ ≤ max c 0 * (max CS 1 ^ Cam * P ^ (OSp * Cam)) * (max CS 1 * (Cy * Xv ^ Op) * P ^ OSp * Q ^ (-M)) := by
        gcongr
    _ = max c 0 * (max CS 1 ^ Cam * max CS 1) * Cy * Xv ^ Op * (P ^ (OSp * Cam) * P ^ OSp) * Q ^ (-M) := by ring
    _ = max c 0 * max CS 1 ^ (Cam + 1) * Cy * Xv ^ Op * P ^ γ * Q ^ (-M) := by rw [eCS, eP]
    _ ≤ max c 0 * max CS 1 ^ (Cam + 1) * Cy * Xv ^ Op * (Cy ^ γ * Xv ^ (Op * γ) * max 1 Q ^ γ) * Q ^ (-M) := by
        gcongr
    _ = max c 0 * max CS 1 ^ (Cam + 1) * (Cy * Cy ^ γ) * (Xv ^ Op * Xv ^ (Op * γ)) * max 1 Q ^ γ * Q ^ (-M) := by ring
    _ = _ := by rw [eCy, eX]


theorem alg_q (Tv Q e Cy M : ℝ) (hT : 1 ≤ Tv) (hCy : 1 ≤ Cy) (hQ : 0 < Q) (hq : Tv ^ e / Cy ≤ Q) (hM : 0 ≤ M) :
    Q ^ (-M) ≤ Cy ^ (M / 2) * Q ^ (-(M / 2)) * Tv ^ (-e * (M / 2)) := by
  have hT0 : 0 < Tv := by linarith
  have hCy0 : 0 < Cy := by linarith
  have hTe : 0 < Tv ^ e / Cy := div_pos (Real.rpow_pos_of_pos hT0 _) hCy0
  have h1 : Q ^ (-M) = Q ^ (-(M / 2)) * Q ^ (-(M / 2)) := by rw [← Real.rpow_add hQ]; ring_nf
  have h2 : Q ^ (-(M / 2)) ≤ (Tv ^ e / Cy) ^ (-(M / 2)) := rpow_neg_anti hTe hq (by linarith)
  have h3 : (Tv ^ e / Cy) ^ (-(M / 2)) = Cy ^ (M / 2) * Tv ^ (-e * (M / 2)) := by
    rw [Real.div_rpow (Real.rpow_pos_of_pos hT0 _).le hCy0.le, ← Real.rpow_mul hT0.le, Real.rpow_neg hCy0.le,
      div_inv_eq_mul]
    ring_nf
  have p : 0 ≤ Q ^ (-(M / 2)) := Real.rpow_nonneg hQ.le _
  rw [h1]
  calc Q ^ (-(M / 2)) * Q ^ (-(M / 2)) ≤ Q ^ (-(M / 2)) * (Tv ^ e / Cy) ^ (-(M / 2)) :=
        mul_le_mul_of_nonneg_left h2 p
    _ = _ := by rw [h3]; ring

theorem alg_arch (c Xv Q Lv B L' CS Ca Cam OS OSp Op Cy M Tv e : ℝ) (hX : 1 ≤ Xv) (hQ : 0 < Q) (hLv1 : 1 ≤ Lv)
    (hLv : Lv ≤ Cy * Xv ^ Op) (hB0 : 0 ≤ B) (hB : B ≤ Cy * Xv ^ Op) (hCy : 1 ≤ Cy) (hOp : 0 ≤ Op)
    (hL'1 : 1 ≤ L') (hL' : L' ≤ CS * (Lv * max 1 Q) ^ OS) (hCa : Ca ≤ Cam) (hCam : 0 ≤ Cam) (hOS : OS ≤ OSp)
    (hOSp : 0 ≤ OSp) (hT : 1 ≤ Tv) (hq : Tv ^ e / Cy ≤ Q) (hM : 0 ≤ M) :
    c * L' ^ Ca * (CS * B * (Lv * max 1 Q) ^ OS * Q ^ (-M)) ≤
      max c 0 * ((max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1)) * Cy ^ (M / 2)) *
        Xv ^ (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1)) *
        max 1 Q ^ (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1)) * Q ^ (-(M / 2)) * Tv ^ (-e * (M / 2))) := by
  have hb := archimedean_weight_power_inequality c Xv Q Lv B L' CS Ca Cam OS OSp Op Cy M hX hQ hLv1 hLv hB0 hB hCy hOp hL'1 hL' hCa hCam hOS hOSp
  have hqq := alg_q Tv Q e Cy M hT hCy hQ hq hM
  have hγ : 0 ≤ OSp * (Cam + 1) := mul_nonneg hOSp (by linarith)
  have hp1 : 0 ≤ Op * (1 + OSp * (Cam + 1)) := mul_nonneg hOp (by linarith)
  have a1 : Xv ^ (Op * (1 + OSp * (Cam + 1))) ≤ Xv ^ (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have a2 : max 1 Q ^ (OSp * (Cam + 1)) ≤ max 1 Q ^ (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith)
  have hCSp : 0 < max CS 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc0 : 0 ≤ max c 0 := le_max_right _ _
  have q1 : 0 ≤ max CS 1 ^ (Cam + 1) := Real.rpow_nonneg hCSp.le _
  have q2 : 0 ≤ Cy ^ (1 + OSp * (Cam + 1)) := Real.rpow_nonneg (by linarith) _
  have q3 : 0 ≤ Xv ^ (Op * (1 + OSp * (Cam + 1))) := Real.rpow_nonneg (by linarith) _
  have q4 : 0 ≤ max 1 Q ^ (OSp * (Cam + 1)) := Real.rpow_nonneg (by linarith [le_max_left 1 Q]) _
  have q5 : 0 ≤ Q ^ (-M) := Real.rpow_nonneg hQ.le _
  refine hb.trans ?_
  calc max c 0 * max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1)) * Xv ^ (Op * (1 + OSp * (Cam + 1))) *
        max 1 Q ^ (OSp * (Cam + 1)) * Q ^ (-M)
      ≤ max c 0 * max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1)) *
          Xv ^ (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1)) *
          max 1 Q ^ (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1)) *
          (Cy ^ (M / 2) * Q ^ (-(M / 2)) * Tv ^ (-e * (M / 2))) := by gcongr
    _ = _ := by ring

theorem pt_alg (Cp a s K : ℝ) (m : ℕ) {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (ha : 1 ≤ a) (hs : 0 ≤ s)
    (hK : 0 ≤ K) (hN : K ≤ (m : ℝ) + 1) (hle : a ≤ Cp * ∑ i, v i) :
    Cp ^ (s + 1) * a ^ K ≤ max Cp 1 ^ (s + 1) * max Cp 1 ^ (m + 1) * (n : ℝ) ^ m * ∑ i, v i ^ (m + 1) := by
  have hsum : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hv i
  have hCp : 0 < Cp := by
    by_contra h
    push Not at h
    have : Cp * ∑ i, v i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hsum
    linarith
  have e1 : a ^ K ≤ a ^ ((m + 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le ha (by push_cast; linarith)
  rw [Real.rpow_natCast] at e1
  have e2 : a ^ (m + 1) ≤ (Cp * ∑ i, v i) ^ (m + 1) := pow_le_pow_left₀ (by linarith) hle _
  have e3 : (∑ i, v i) ^ (m + 1) ≤ (n : ℝ) ^ m * ∑ i, v i ^ (m + 1) := by
    simpa using pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := v) (fun i _ => hv i) m
  have e4 : Cp ^ (s + 1) ≤ max Cp 1 ^ (s + 1) := Real.rpow_le_rpow hCp.le (le_max_left _ _) (by linarith)
  have e5 : Cp ^ (m + 1) ≤ max Cp 1 ^ (m + 1) := pow_le_pow_left₀ hCp.le (le_max_left _ _) _
  have p1 : 0 ≤ Cp ^ (s + 1) := Real.rpow_nonneg hCp.le _
  have p2 : 0 ≤ a ^ K := Real.rpow_nonneg (by linarith) _
  have p3 : 0 ≤ (n : ℝ) ^ m * ∑ i, v i ^ (m + 1) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun i _ => pow_nonneg (hv i) _)
  have p4 : 0 ≤ max Cp 1 ^ (s + 1) := Real.rpow_nonneg (by linarith [le_max_right Cp 1]) _
  calc Cp ^ (s + 1) * a ^ K ≤ Cp ^ (s + 1) * (Cp ^ (m + 1) * ((n : ℝ) ^ m * ∑ i, v i ^ (m + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ p1
        calc a ^ K ≤ (Cp * ∑ i, v i) ^ (m + 1) := e1.trans e2
          _ = Cp ^ (m + 1) * (∑ i, v i) ^ (m + 1) := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left e3 (pow_nonneg hCp.le _)
    _ ≤ max Cp 1 ^ (s + 1) * (max Cp 1 ^ (m + 1) * ((n : ℝ) ^ m * ∑ i, v i ^ (m + 1))) := by
        gcongr
    _ = _ := by ring

end ArtinGaloisProofs.a12_l4n
