import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.HolomorphicSections.HolomorphicFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.ShiftOperators.LastPlaceShift

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetOperatorBound
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.Proofs₂.FrechetLieDerivative GeneralLinearForms.Proofs₂.HolomorphicSectionFamilies GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem prodb (h2 : St_k2) (N : ℕ) : ∀ u : GL (Fin n) 𝕜 → ℂ, Sm u → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : GL (Fin n) 𝕜 → ℂ, Sm f → ∀ B, PBk N f B → PBk N (u * f) (C * B) := by
  have h0 : ∀ u : GL (Fin n) 𝕜 → ℂ, Sm u → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, IsUnitaryGL x → ‖u x‖ ≤ C := by
    intro u hu
    obtain ⟨Φ, H⟩ := rep_one hu
    obtain ⟨C, hC⟩ := (h2 𝕜 n).1.exists_bound_of_continuousOn H.cont.continuousOn
    exact ⟨|C|, abs_nonneg _, fun x hx => (hC x hx).trans (le_abs_self _)⟩
  induction N with
  | zero =>
    intro u hu
    obtain ⟨C, hC0, hC⟩ := h0 u hu
    refine ⟨C, hC0, fun f _ B hB w hw x hx => ?_⟩
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    show ‖u x * f x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hC x hx) (hB [] le_rfl x hx) (norm_nonneg _) hC0
  | succ N ih =>
    intro u hu
    obtain ⟨C0, hC00, hC0⟩ := h0 u hu
    obtain ⟨C1, hC10, hC1⟩ := ih u hu
    have hq : ∀ q : Fin n × Fin n × Bool, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : GL (Fin n) 𝕜 → ℂ, Sm f → ∀ B, PBk N f B → PBk N (fld q u * f) (C * B) := fun q => ih _ (Sm_fld_of_Sm₂ hu q)
    choose Cq hCq0 hCq using hq
    have hS0 : 0 ≤ ∑ q, Cq q := Finset.sum_nonneg fun q _ => hCq0 q
    refine ⟨C0 + C1 + ∑ q, Cq q, by positivity, fun f hf B hB w hw x hx => ?_⟩
    have hB0 := derivBound_nonneg₂ hB
    rcases List.eq_nil_or_concat' w with rfl | ⟨w, q, rfl⟩
    · show ‖u x * f x‖ ≤ _
      rw [norm_mul]
      have hfx : ‖f x‖ ≤ B := hB [] (Nat.zero_le _) x hx
      have := mul_le_mul (hC0 x hx) hfx (norm_nonneg _) hC00
      have e : (C0 + C1 + ∑ q, Cq q) * B = C0 * B + C1 * B + (∑ q, Cq q) * B := by ring
      rw [e]
      linarith [mul_nonneg hC10 hB0, mul_nonneg hS0 hB0]
    · have hw' : w.length ≤ N := by simp at hw; omega
      have e : wordDerivative (w ++ [q]) (u * f) = wordDerivative w (fld q u * f) + wordDerivative w (u * fld q f) := by
        rw [wordDeriv_concat₂]
        have : fld q (u * f) = (1 : ℂ) • (fld q u * f) + u * fld q f := by rw [one_smul]; exact li_mul_eq_leibniz hu hf _
        rw [this, wordDeriv_smul_add₂ (smooth_mul_of_smooth (Sm_fld_of_Sm₂ hu q) hf) (smooth_mul_of_smooth hu (Sm_fld_of_Sm₂ hf q)), one_smul]
      rw [e, Pi.add_apply]
      have t1 := hCq q f hf B (derivBound_mono_order (Nat.le_succ N) hB) w hw' x hx
      have t2 := hC1 (fld q f) (Sm_fld_of_Sm₂ hf q) B (derivBound_basisField hB q) w hw' x hx
      have t3 : Cq q ≤ ∑ q, Cq q := Finset.single_le_sum (fun q _ => hCq0 q) (Finset.mem_univ q)
      refine (norm_add_le _ _).trans ?_
      have e : (C0 + C1 + ∑ q, Cq q) * B = C0 * B + C1 * B + (∑ q, Cq q) * B := by ring
      rw [e]
      linarith [mul_nonneg hC00 hB0, mul_le_mul_of_nonneg_right t3 hB0]

theorem holomorphicDeriv_eq_basisField (a b : Fin n) (f : GL (Fin n) 𝕜 → ℂ) : dH a b f = ((Module.finrank ℝ 𝕜 : ℂ))⁻¹ • ((-I) • fld (a, b, true) f + fld (a, b, false) f) := by
  funext g
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  show (li (single a b 1) f g - I * li (single a b RCLike.I) f g) / (Module.finrank ℝ 𝕜 : ℂ) = _
  rw [div_eq_inv_mul]
  have e1 : fld (a, b, true) f g = li (single a b RCLike.I) f g := by simp [fld]
  have e2 : fld (a, b, false) f g = li (single a b 1) f g := by simp [fld]
  rw [e1, e2]; ring

theorem smooth_const_smul₂ {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (c : ℂ) : Sm (c • f) := by
  have := smooth_smul_add₃ hf smooth_zero_function₂ c
  simpa using this

theorem wordDeriv_smul₂ {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (c : ℂ) (w : DerivativeWord n) : wordDerivative w (c • f) = c • wordDerivative w f := by
  have := wordDeriv_smul_add₂ hf smooth_zero_function₂ c w
  simpa [wordDeriv_zero₂] using this

theorem smooth_holomorphicDeriv {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (a b : Fin n) : Sm (dH a b f) := by
  rw [holomorphicDeriv_eq_basisField]; exact smooth_const_smul₂ (smooth_smul_add₃ (Sm_fld_of_Sm₂ hf _) (Sm_fld_of_Sm₂ hf _) _) _

theorem dHb {N : ℕ} {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) {B : ℝ} (hB : PBk (N + 1) f B) (a b : Fin n) : PBk N (dH a b f) (2 * B) := by
  intro w hw x hx
  have hB0 := derivBound_nonneg₂ hB
  rw [holomorphicDeriv_eq_basisField, wordDeriv_smul₂ (smooth_smul_add₃ (Sm_fld_of_Sm₂ hf _) (Sm_fld_of_Sm₂ hf _) _), wordDeriv_smul_add₂ (Sm_fld_of_Sm₂ hf _) (Sm_fld_of_Sm₂ hf _)]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have t1 := derivBound_basisField hB (a, b, true) w hw x hx
  have t2 := derivBound_basisField hB (a, b, false) w hw x hx
  have hd : ‖((Module.finrank ℝ 𝕜 : ℂ))⁻¹‖ ≤ 1 := by
    have : 1 ≤ Module.finrank ℝ 𝕜 := Module.finrank_pos
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast this)
  rw [norm_mul]
  have t3 : ‖-I * wordDerivative w (fld (a, b, true) f) x + wordDerivative w (fld (a, b, false) f) x‖ ≤ 2 * B := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; linarith
  calc _ ≤ 1 * (2 * B) := mul_le_mul hd t3 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem smooth_and_bound_wordDeriv (w : List (Fin n × Fin n)) : ∀ (N : ℕ) (g : GL (Fin n) 𝕜 → ℂ), Sm g → ∀ B, PBk (N + w.length) g B → Sm (holomorphicFieldWord w g) ∧ PBk N (holomorphicFieldWord w g) (2 ^ w.length * B) := by
  induction w with
  | nil => intro N g hg B hB; exact ⟨hg, by simpa [holomorphicFieldWord] using hB⟩
  | cons p w ih =>
    intro N g hg B hB
    have := ih (N + 1) g hg B (by rw [List.length_cons] at hB; convert hB using 1; ring)
    refine ⟨smooth_holomorphicDeriv this.1 _ _, ?_⟩
    have h2 := dHb this.1 this.2 p.1 p.2
    have e : (2 : ℝ) ^ (p :: w).length * B = 2 * (2 ^ w.length * B) := by rw [List.length_cons, pow_succ]; ring
    rw [e]
    exact h2

theorem main : St_k1 → LieDerivativeRules → St_k2 → PartitionOfUnityLeibnizRule → DerivativeProductNormBound := by
  intro _ _ h2 _ 𝕜 _ n w k N
  obtain ⟨C, _, hC⟩ := prodb (𝕜 := 𝕜) h2 (N + w.length) (ub k) (GeneralLinearForms.Proofs₂.LastPlaceShiftOperator.smooth_lastPlace_auxFunction k)
  refine ⟨2 ^ w.length * C, fun f hf B hB => ?_⟩
  have := (smooth_and_bound_wordDeriv w N _ (smooth_mul_of_smooth (GeneralLinearForms.Proofs₂.LastPlaceShiftOperator.smooth_lastPlace_auxFunction k) hf) _ (hC f hf B hB)).2
  rw [mul_assoc]
  exact this

end GeneralLinearForms.Proofs₂.JacquetOperatorBound
