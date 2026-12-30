import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.PairSeriesContinuation
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean

theorem single_le_prod_one {m : ℕ} (v : Fin m → ℝ) (hv : ∀ a, 1 ≤ v a) (a : Fin m) : v a ≤ ∏ b, v b := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have h1 : 1 ≤ ∏ b ∈ Finset.univ.erase a, v b := by
    calc (1 : ℝ) = ∏ _b ∈ Finset.univ.erase a, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun b _ => hv b
  exact le_mul_of_one_le_right (by linarith [hv a]) h1

theorem one_le_prod_one {m : ℕ} (v : Fin m → ℝ) (hv : ∀ a, 1 ≤ v a) : 1 ≤ ∏ b, v b := by
  calc (1 : ℝ) = ∏ _b : Fin m, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun b _ => hv b

set_option maxHeartbeats 800000 in
theorem dn_abs (m : ℕ) (w : Fin m → ℂ) (p : Fin m → Fin m → ℂ) (v : Fin m → ℝ) (hv : ∀ a, 1 ≤ v a)
    (Ko Kp P₀ P₁ q : ℝ) (hKo : 0 ≤ Ko) (hP₁ : 0 ≤ P₁)
    (hw : ∀ a, ‖w a‖ ≤ Ko * v a ^ P₀ * v a ^ (-q)) (hp : ∀ a b, a < b → ‖p a b‖ ≤ Kp * (v a * v b) ^ P₁) :
    ‖(∏ a, w a) * ∏ a, ∏ b, if a < b then p a b else 1‖ ≤
      (max 1 Ko) ^ m * (max 1 Kp) ^ (m * m) * ∏ a, v a ^ (P₀ + 2 * P₁ * (m : ℝ) ^ 2 - q) := by
  set V := ∏ b, v b with hV
  have hV1 : 1 ≤ V := one_le_prod_one v hv
  have hv0 : ∀ a, 0 < v a := fun a => by linarith [hv a]
  have hVP : 1 ≤ V ^ (2 * P₁) := Real.one_le_rpow hV1 (by linarith)
  have hmp : 0 ≤ max 1 Kp := le_trans zero_le_one (le_max_left _ _)
  have hmo : 0 ≤ max 1 Ko := le_trans zero_le_one (le_max_left _ _)
  have hpair : ∀ a b, ‖(if a < b then p a b else 1 : ℂ)‖ ≤ max 1 Kp * V ^ (2 * P₁) := by
    intro a b
    split_ifs with hab
    · refine (hp a b hab).trans ?_
      have hvv : v a * v b ≤ V ^ 2 := by
        rw [sq]; exact mul_le_mul (single_le_prod_one v hv a) (single_le_prod_one v hv b) (hv0 b).le (by linarith)
      have h2 : (v a * v b) ^ P₁ ≤ V ^ (2 * P₁) := by
        calc (v a * v b) ^ P₁ ≤ (V ^ 2) ^ P₁ := Real.rpow_le_rpow (mul_nonneg (hv0 a).le (hv0 b).le) hvv hP₁
          _ = V ^ (2 * P₁) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have : 0 ≤ (v a * v b) ^ P₁ := Real.rpow_nonneg (mul_nonneg (hv0 a).le (hv0 b).le) _
      calc Kp * (v a * v b) ^ P₁ ≤ max 1 Kp * (v a * v b) ^ P₁ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) this
        _ ≤ max 1 Kp * V ^ (2 * P₁) := mul_le_mul_of_nonneg_left h2 hmp
    · rw [norm_one]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 Kp * V ^ (2 * P₁) := mul_le_mul (le_max_left _ _) hVP zero_le_one hmp
  have hP : ‖∏ a, ∏ b, (if a < b then p a b else 1 : ℂ)‖ ≤ (max 1 Kp * V ^ (2 * P₁)) ^ (m * m) := by
    rw [norm_prod]
    calc ∏ a, ‖∏ b, (if a < b then p a b else 1 : ℂ)‖ ≤ ∏ _a : Fin m, (max 1 Kp * V ^ (2 * P₁)) ^ m := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
          rw [norm_prod]
          calc ∏ b, ‖(if a < b then p a b else 1 : ℂ)‖ ≤ ∏ _b : Fin m, max 1 Kp * V ^ (2 * P₁) :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b _ => hpair a b
            _ = _ := by simp
      _ = _ := by simp [← pow_mul]
  have hW : ‖∏ a, w a‖ ≤ (max 1 Ko) ^ m * ∏ a, v a ^ (P₀ - q) := by
    rw [norm_prod]
    calc ∏ a, ‖w a‖ ≤ ∏ a, (max 1 Ko * v a ^ (P₀ - q)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => (hw a).trans ?_
          rw [mul_assoc, ← Real.rpow_add (hv0 a), ← sub_eq_add_neg]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (hv0 a).le _)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hVm : (V ^ (2 * P₁)) ^ (m * m) = ∏ a, v a ^ (2 * P₁ * (m : ℝ) ^ 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hV, ← Real.finsetProd_rpow _ _ (fun a _ => (hv0 a).le)]
    congr 1; funext a; congr 1; push_cast; ring
  rw [norm_mul]
  calc ‖∏ a, w a‖ * ‖∏ a, ∏ b, (if a < b then p a b else 1 : ℂ)‖
      ≤ ((max 1 Ko) ^ m * ∏ a, v a ^ (P₀ - q)) * (max 1 Kp * V ^ (2 * P₁)) ^ (m * m) :=
        mul_le_mul hW hP (norm_nonneg _)
          (mul_nonneg (pow_nonneg hmo _) (Finset.prod_nonneg fun a _ => Real.rpow_nonneg (hv0 a).le _))
    _ = (max 1 Ko) ^ m * (max 1 Kp) ^ (m * m) * ((∏ a, v a ^ (P₀ - q)) * (V ^ (2 * P₁)) ^ (m * m)) := by
        rw [mul_pow]; ring
    _ = _ := by
        rw [hVm, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← Real.rpow_add (hv0 a)]; congr 1; ring

theorem bad_abs {m : ℕ} (v u : Fin m → ℝ) (hu : ∀ a, 1 ≤ u a) (hvu : ∀ a, u a ≤ v a) (H : ℝ) (hH : 0 < H)
    (hbad : H ≤ ∏ a, u a) (e Q₀ : ℝ) (he : 2 * Q₀ ≤ e) (hQ : 0 ≤ Q₀) :
    ∏ a, v a ^ (-e) ≤ H ^ (-(e / 2)) * ∏ a, u a ^ (-Q₀) := by
  have hu0 : ∀ a, 0 < u a := fun a => by linarith [hu a]
  have hv0 : ∀ a, 0 < v a := fun a => lt_of_lt_of_le (hu0 a) (hvu a)
  have hsplit : ∏ a, v a ^ (-e) = (∏ a, v a) ^ (-(e / 2)) * ∏ a, v a ^ (-(e / 2)) := by
    rw [← Real.finsetProd_rpow _ _ (fun a _ => (hv0 a).le), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_add (hv0 a)]; congr 1; ring
  rw [hsplit]
  have hprod : H ≤ ∏ a, v a := hbad.trans (Finset.prod_le_prod₀ (fun a _ => (hu0 a).le) fun a _ => hvu a)
  have he0 : 0 ≤ e := by linarith
  have h1 : (∏ a, v a) ^ (-(e / 2)) ≤ H ^ (-(e / 2)) :=
    Real.rpow_le_rpow_of_nonpos hH hprod (by linarith)
  have h2 : ∏ a, v a ^ (-(e / 2)) ≤ ∏ a, u a ^ (-Q₀) := by
    refine Finset.prod_le_prod₀ (fun a _ => Real.rpow_nonneg (hv0 a).le _) fun a _ => ?_
    calc v a ^ (-(e / 2)) ≤ u a ^ (-(e / 2)) := Real.rpow_le_rpow_of_nonpos (hu0 a) (hvu a) (by linarith)
      _ ≤ u a ^ (-Q₀) := Real.rpow_le_rpow_of_exponent_le (hu a) (by linarith)
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun a _ => Real.rpow_nonneg (hv0 a).le _) (Real.rpow_nonneg hH.le _)

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem num_le (R : ℕ) (ρ ρ' : (ArtinGalois.PW.base T).Form) (hR : (ArtinGalois.PW.base T).rank ρ ≤ R ∧ (ArtinGalois.PW.base T).rank ρ' ≤ R)
    (h1 : 1 ≤ (ArtinGalois.PW.base T).rank ρ ∧ 1 ≤ (ArtinGalois.PW.base T).rank ρ') (g : ℂ → ℂ) (hg : IsEntireRankinSelbergExtension (W0 T Tw n gc) ρ ρ' g)
    (K₁ CL : ℝ) (hgb : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 →
      ‖g z‖ ≤ K₁ * ((ArtinGalois.PW.base T).cond ρ * (ArtinGalois.PW.base T).cond ρ' * (2 + ‖z‖)) ^ (CL * 1))
    (z : ℂ) (hz : -2 / ((R : ℝ) ^ 2 + 1) < z.re) (hz1 : |z.re| ≤ 1) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (hzδ : δ₀ ≤ ‖z‖)
    (V : ℝ) (hV : (ArtinGalois.PW.base T).cond ρ * (ArtinGalois.PW.base T).cond ρ' * (2 + ‖z‖) ≤ V)
    (hc : 1 ≤ (ArtinGalois.PW.base T).cond ρ ∧ 1 ≤ (ArtinGalois.PW.base T).cond ρ') :
    ‖(W0 T Tw n gc).DL ρ ρ' z‖ ≤ |K₁| * (1 + δ₀⁻¹) * V ^ |CL| := by
  have hb1 : 1 ≤ (ArtinGalois.PW.base T).cond ρ * (ArtinGalois.PW.base T).cond ρ' * (2 + ‖z‖) := by
    have := one_le_mul_of_one_le_of_one_le hc.1 hc.2
    nlinarith [norm_nonneg z]
  refine (norm_DL_le_norm_mul_one_add_inv T Tw n gc R ρ ρ' hR h1 g hg z hz δ₀ hδ₀ hzδ).trans ?_
  have hg' := hgb z (by linarith [neg_abs_le z.re]) (by linarith [le_abs_self z.re])
  rw [mul_one] at hg'
  have hpow : ((ArtinGalois.PW.base T).cond ρ * (ArtinGalois.PW.base T).cond ρ' * (2 + ‖z‖)) ^ CL ≤ V ^ |CL| :=
    (Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self CL)).trans (Real.rpow_le_rpow (by linarith) hV (abs_nonneg _))
  have hnn : 0 ≤ ((ArtinGalois.PW.base T).cond ρ * (ArtinGalois.PW.base T).cond ρ' * (2 + ‖z‖)) ^ CL := Real.rpow_nonneg (by linarith) _
  have hgz : ‖g z‖ ≤ |K₁| * V ^ |CL| :=
    hg'.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hnn).trans (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)))
  have : 0 ≤ 1 + δ₀⁻¹ := by positivity
  calc ‖g z‖ * (1 + δ₀⁻¹) ≤ |K₁| * V ^ |CL| * (1 + δ₀⁻¹) := mul_le_mul_of_nonneg_right hgz this
    _ = _ := by ring

theorem den_le (ρ ρ' : (ArtinGalois.PW.base T).Form) (t : ℝ) (Kb Cb : ℝ) (hKb : 0 < Kb)
    (hbr : Kb * ((ArtinGalois.PW.base T).cond ρ * (ArtinGalois.PW.base T).cond ρ' * (1 + |t|)) ^ (-Cb) ≤
      ‖(W0 T Tw n gc).DD ρ ρ' (t * I)‖)
    (V : ℝ) (hV : (ArtinGalois.PW.base T).cond ρ * (ArtinGalois.PW.base T).cond ρ' * (1 + |t|) ≤ V)
    (hc : 1 ≤ (ArtinGalois.PW.base T).cond ρ ∧ 1 ≤ (ArtinGalois.PW.base T).cond ρ') :
    ‖((W0 T Tw n gc).DL ρ ρ' (t * I))⁻¹‖ ≤ Kb⁻¹ * V ^ |Cb| := by
  have hb1 : 1 ≤ (ArtinGalois.PW.base T).cond ρ * (ArtinGalois.PW.base T).cond ρ' * (1 + |t|) := by
    have := one_le_mul_of_one_le_of_one_le hc.1 hc.2
    nlinarith [abs_nonneg t]
  have hV0 : 0 < V := by linarith
  refine (norm_inv_DL_le_inv_norm_DD T Tw n gc ρ ρ' t).trans ?_
  have hlow : Kb * V ^ (-|Cb|) ≤ ‖(W0 T Tw n gc).DD ρ ρ' (t * I)‖ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hKb.le) hbr
    exact (Real.rpow_le_rpow_of_nonpos (by linarith) hV (by linarith [abs_nonneg Cb])).trans
      (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith [le_abs_self Cb]))
  have hpos : 0 < Kb * V ^ (-|Cb|) := mul_pos hKb (Real.rpow_pos_of_pos hV0 _)
  exact (inv_anti₀ hpos hlow).trans_eq (by rw [mul_inv, Real.rpow_neg hV0.le, inv_inv])
end
end ArtinGaloisProofs.a12_fin5z
