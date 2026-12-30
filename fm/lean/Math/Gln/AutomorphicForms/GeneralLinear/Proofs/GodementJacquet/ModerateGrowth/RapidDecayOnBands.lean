import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IdeleNorms.LogNormOfProducts

open Matrix RamanujanSelberg Complex

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RapidDecayOnBands
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

lemma abs_le_max_abs_of_mem_Icc {a b x : ℝ} (h : x ∈ Set.Icc a b) : |x| ≤ max |a| |b| :=
  abs_le.2 ⟨by linarith [h.1, neg_abs_le a, le_max_left |a| |b|], by linarith [h.2, le_abs_self b, le_max_right |a| |b|]⟩

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_ht → St_ht2 → RapidDecayStability := by
  intro hB hW hH hH2 k _ _ n e he
  have hL : IdeleLogNormProperties k := hB.ln k
  have hA : AdelicHeightRules k n := hH k n
  have h1 : ∀ g : G k n, 1 ≤ hh g := fun g => (hA.one g).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r a b
    obtain ⟨C0, hC0⟩ := he r (-b) (-a)
    refine ⟨((n : ℝ) + 1) ^ r * C0, fun g hg => ?_⟩
    have hg' : lnd (transposeInverse₃ g) ∈ Set.Icc (-b) (-a) := by
      rw [lnd_tinv_eq_neg_lnd hL hW]; exact ⟨by linarith [hg.2], by linarith [hg.1]⟩
    obtain ⟨γ0, hγ0⟩ := hC0 (transposeInverse₃ g) hg'
    refine ⟨transposeInverse₃ γ0, ?_⟩
    have eq : (rat (transposeInverse₃ γ0) * g : G k n) = transposeInverse₃ (rat γ0 * transposeInverse₃ g) := by
      rw [((hW (Ad k) n).1 _ _).1, ((hW (Ad k) n).1 g g).2.1, tinv_rat_eq_rat_tinv hW]
    have hb : hh (rat (transposeInverse₃ γ0) * g) ≤ ((n : ℝ) + 1) * hh (rat γ0 * transposeInverse₃ g) := by
      rw [eq]; exact (hA.one _).2.2.1
    have hp : hh (rat (transposeInverse₃ γ0) * g) ^ r ≤ (((n : ℝ) + 1) * hh (rat γ0 * transposeInverse₃ g)) ^ r :=
      pow_le_pow_left₀ (by linarith [h1 (rat (transposeInverse₃ γ0) * g)]) hb r
    have hn0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ r := by positivity
    simp only [Function.comp]
    calc ‖e (transposeInverse₃ g)‖ * hh (rat (transposeInverse₃ γ0) * g) ^ r ≤ ‖e (transposeInverse₃ g)‖ * (((n : ℝ) + 1) * hh (rat γ0 * transposeInverse₃ g)) ^ r :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = ((n : ℝ) + 1) ^ r * (‖e (transposeInverse₃ g)‖ * hh (rat γ0 * transposeInverse₃ g) ^ r) := by rw [mul_pow]; ring
      _ ≤ ((n : ℝ) + 1) ^ r * C0 := mul_le_mul_of_nonneg_left hγ0 hn0
  · intro c r a b
    obtain ⟨C0, hC0⟩ := he r a b
    set D := max |a| |b|
    refine ⟨Real.exp (|c.re| * D) * C0, fun g hg => ?_⟩
    obtain ⟨γ, hγ⟩ := hC0 g hg
    refine ⟨γ, ?_⟩
    have hl : |lnd g| ≤ D := abs_le_max_abs_of_mem_Icc hg
    have hex : ‖exp (c * lnd g)‖ ≤ Real.exp (|c.re| * D) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      have : (c * (lnd g : ℂ)).re = c.re * lnd g := by simp
      rw [this]
      calc c.re * lnd g ≤ |c.re * lnd g| := le_abs_self _
        _ = |c.re| * |lnd g| := abs_mul _ _
        _ ≤ |c.re| * D := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
    have hh0 : 0 ≤ ‖e g‖ * hh (rat γ * g) ^ r := mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith [h1 (rat γ * g)]) r)
    rw [norm_mul]
    calc ‖e g‖ * ‖exp (c * lnd g)‖ * hh (rat γ * g) ^ r = ‖exp (c * lnd g)‖ * (‖e g‖ * hh (rat γ * g) ^ r) := by ring
      _ ≤ Real.exp (|c.re| * D) * C0 := mul_le_mul hex hγ hh0 (Real.exp_pos _).le
  · intro r F a b hF hQ
    obtain ⟨-, C2, hC2⟩ := hF
    obtain ⟨C1, hC1⟩ := he r a b
    refine ⟨max C2 0 * C1, fun g hg => ?_⟩
    obtain ⟨γ, hγ⟩ := hC1 g hg
    have hFg : F (rat γ * g) = F g := hQ γ g (fun a _ h _ => absurd a.isLt (not_lt.2 h))
    have hh1 := h1 (rat γ * g)
    have hFb : ‖F g‖ ≤ max C2 0 * hh (rat γ * g) ^ r := by
      rw [← hFg]; exact (hC2 _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) r))
    rw [norm_mul]
    calc ‖F g‖ * ‖e g‖ ≤ max C2 0 * hh (rat γ * g) ^ r * ‖e g‖ := mul_le_mul_of_nonneg_right hFb (norm_nonneg _)
      _ = max C2 0 * (‖e g‖ * hh (rat γ * g) ^ r) := by ring
      _ ≤ max C2 0 * C1 := mul_le_mul_of_nonneg_left hγ (le_max_right _ _)
  · intro hn hz
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have mv : ∀ X : G k n, ∃ s : ℝ, lnd (blockScalarDiagonal n (zr k s) * X : G k n) = 0 ∧ |s| ≤ |lnd X| := by
      intro X
      refine ⟨-lnd X / n, ?_, ?_⟩
      · rw [lnd_mul_eq_add₂ hL, lnd_dia_eq_natCast_mul_ln hL, (hL.zr _).1]
        have : (n : ℝ) * (-lnd X / n) = -lnd X := by field_simp
        linarith
      · rw [abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < n)]
        exact div_le_self (abs_nonneg _) hnr
    constructor
    · obtain ⟨C, hC⟩ := he 0 0 0
      refine ⟨C, fun g => ?_⟩
      obtain ⟨s, hs, -⟩ := mv g
      obtain ⟨γ, hγ⟩ := hC _ ⟨hs.ge, hs.le⟩
      rw [pow_zero, mul_one, hz] at hγ
      exact hγ
    · intro r
      obtain ⟨c0, hc0, -⟩ := hH2 k n
      refine ⟨r * (c0 + 1), fun a b => ?_⟩
      obtain ⟨C1, hC1⟩ := he r 0 0
      set D := max |a| |b|
      refine ⟨(6 * Real.exp (D + c0)) ^ r * max C1 0, fun g hg => ?_⟩
      set S := Set.range fun γ : GL (Fin n) k => hh (rat γ * g)
      have hSn : S.Nonempty := ⟨_, 1, rfl⟩
      have hSb : BddBelow S := ⟨1, by rintro _ ⟨γ, rfl⟩; exact h1 _⟩
      have hm1 : 1 ≤ sInf S := le_csInf hSn (by rintro _ ⟨γ, rfl⟩; exact h1 _)
      obtain ⟨_, ⟨γ, rfl⟩, hγlt⟩ := exists_lt_of_csInf_lt hSn (lt_add_one (sInf S))
      have hmin : ∀ γ' : GL (Fin n) k, hh (rat γ * g) ≤ 2 * hh (rat γ' * g) := by
        intro γ'
        have := csInf_le hSb ⟨γ', rfl⟩
        linarith
      refine ⟨γ, fun y => ?_⟩
      obtain ⟨s, hs, hsl⟩ := mv (g * y)
      set X := (blockScalarDiagonal n (zr k s) * (g * y) : G k n) with hXd
      obtain ⟨γ', hγ'⟩ := hC1 X ⟨hs.ge, hs.le⟩
      have hzX : ‖e (g * y)‖ = ‖e X‖ := (hz _ _).symm
      have hdec : (rat γ' * g : G k n) = (blockScalarDiagonal n (zr k s))⁻¹ * (rat γ' * X) * y⁻¹ := by
        rw [hXd, ← mul_assoc (rat γ'), ← adelic_scalar_mul_comm]
        group
      have hhd : hh (blockScalarDiagonal n (zr k s) : G k n) ≤ 3 * Real.exp |s| := by
        rw [dia_eq_dg_const]; exact hA.zr (fun _ => s) |s| (abs_nonneg _) (fun _ => le_rfl)
      have hy1 := h1 y
      have hX1 := h1 (rat γ' * X)
      have hb1 : hh (rat γ' * g) ≤ hh (blockScalarDiagonal n (zr k s) : G k n) * hh (rat γ' * X) * hh y := by
        rw [hdec]
        calc hh ((blockScalarDiagonal n (zr k s))⁻¹ * (rat γ' * X) * y⁻¹) ≤ hh ((blockScalarDiagonal n (zr k s))⁻¹ * (rat γ' * X)) * hh y⁻¹ :=
              (hA.one _).2.2.2 _
          _ ≤ hh ((blockScalarDiagonal n (zr k s))⁻¹) * hh (rat γ' * X) * hh y⁻¹ :=
              mul_le_mul_of_nonneg_right ((hA.one _).2.2.2 _) (by linarith [h1 y⁻¹])
          _ = hh (blockScalarDiagonal n (zr k s) : G k n) * hh (rat γ' * X) * hh y := by rw [(hA.one _).2.1, (hA.one y).2.1]
      have hlg : |lnd g| ≤ D := abs_le_max_abs_of_mem_Icc hg
      have hsl' : |s| ≤ D + c0 + c0 * Real.log (hh y) := by
        have h3 : |lnd (g * y)| ≤ |lnd g| + |lnd y| := by rw [lnd_mul_eq_add₂ hL]; exact abs_add_le _ _
        have h4 := hc0 y
        nlinarith
      have hy0 : 0 < hh y := by linarith
      have hexp : Real.exp |s| ≤ Real.exp (D + c0) * hh y ^ c0 := by
        calc Real.exp |s| ≤ Real.exp (D + c0 + c0 * Real.log (hh y)) := Real.exp_le_exp.2 hsl'
          _ = Real.exp (D + c0) * hh y ^ c0 := by
            rw [Real.exp_add, show (c0 : ℝ) * Real.log (hh y) = Real.log (hh y ^ c0) by rw [Real.log_pow],
              Real.exp_log (pow_pos hy0 _)]
      have hE0 : 0 ≤ Real.exp (D + c0) := (Real.exp_pos _).le
      have key : hh (rat γ * g) ≤ (6 * Real.exp (D + c0)) * hh y ^ (c0 + 1) * hh (rat γ' * X) := by
        have s1 : hh (blockScalarDiagonal n (zr k s) : G k n) * hh (rat γ' * X) * hh y ≤ 3 * Real.exp |s| * hh (rat γ' * X) * hh y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhd (by linarith)) (by linarith)
        have s2 : 3 * Real.exp |s| * hh (rat γ' * X) * hh y ≤ 3 * (Real.exp (D + c0) * hh y ^ c0) * hh (rat γ' * X) * hh y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
        have e3 : 3 * (Real.exp (D + c0) * hh y ^ c0) * hh (rat γ' * X) * hh y =
            (Real.exp (D + c0) * 3) * hh y ^ (c0 + 1) * hh (rat γ' * X) := by rw [pow_succ]; ring
        have := hmin γ'
        nlinarith
      have hkey_pow : hh (rat γ * g) ^ r ≤ ((6 * Real.exp (D + c0)) * hh y ^ (c0 + 1)) ^ r * hh (rat γ' * X) ^ r := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [h1 (rat γ * g)]) key r
      rw [hzX]
      calc ‖e X‖ * hh (rat γ * g) ^ r ≤ ‖e X‖ * (((6 * Real.exp (D + c0)) * hh y ^ (c0 + 1)) ^ r * hh (rat γ' * X) ^ r) :=
            mul_le_mul_of_nonneg_left hkey_pow (norm_nonneg _)
        _ = (6 * Real.exp (D + c0)) ^ r * (‖e X‖ * hh (rat γ' * X) ^ r) * hh y ^ (r * (c0 + 1)) := by
            rw [mul_pow, ← pow_mul, mul_comm (c0 + 1) r]; ring
        _ ≤ (6 * Real.exp (D + c0)) ^ r * max C1 0 * hh y ^ (r * (c0 + 1)) := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hy0.le _)
            exact mul_le_mul_of_nonneg_left (hγ'.trans (le_max_left _ _)) (by positivity)

end GeneralLinearForms.GodementJacquet.RapidDecayOnBands
