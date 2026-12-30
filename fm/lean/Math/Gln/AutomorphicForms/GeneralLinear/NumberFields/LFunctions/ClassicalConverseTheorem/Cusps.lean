import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.DilatedCoefficients

open NumberField Filter Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Cusps
open Classes
variable (κ : ArchimedeanType) (f : ℍ → ℂ)

def F (z : ℍ) : ℝ := ‖f z‖ * √z.im ^ κ.k
lemma F_act {g : M2} (hg : 0 < g.det) (z : ℍ) : F κ (act κ f g) z = F κ f (gl g • z) := by
  have h0 : (0 : ℝ) < g.det := by exact_mod_cast hg
  rw [F, F, act_apply κ f hg, im_smul_eq_div_normSq, gl_det hg.ne', denom_gl hg.ne', abs_of_pos h0, Real.sqrt_div' _ (normSq_nonneg _),
    Real.sqrt_mul h0.le, ← Complex.norm_def]
  simp only [norm_mul, norm_inv, norm_zpow, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_zpow, mul_zpow, zpow_neg]
  ring
def Bd : Prop := ∀ h > 0, ∃ C, ∀ (z : ℍ) (w : ℂ), z * w = -1 → h ≤ w.im → F κ f z ≤ C
variable {κ f}
lemma bd_base (A : Datum κ) (h1 : St_series A) (h2 : St_cauchy A) : Bd κ A.f := fun h h0 => by
  have Q0 := A.pos
  obtain ⟨C, hC⟩ := h1.2.2.1 (h / A.Q) (by positivity)
  refine ⟨C, fun z w e hw => ?_⟩
  have Q1 : (A.Q : ℂ) ≠ 0 := by exact_mod_cast Q0.ne'
  have w0 : w ≠ 0 := by rintro rfl; simp at e
  let u : ℍ := ⟨w / A.Q, by rw [div_ofReal_im]; exact div_pos (h0.trans_le hw) Q0⟩
  have hu : (u : ℂ) = w / A.Q := rfl
  have iu : (J • u).im = w.im / A.Q := by rw [← UpperHalfPlane.coe_im, coe_J_smul, hu]; simp [div_ofReal_im, neg_div]
  have hz : (z : ℂ) = -1 / w := by field_simp; exact e
  have := h2 u
  rw [show -1 / (A.Q * u : ℂ) = z by rw [hu, hz]; field_simp, ofComplex_apply] at this
  refine le_of_eq_of_le ?_ (hC (J • u) (by rw [iu]; gcongr))
  have n : ‖(√A.Q * u : ℂ)‖ * √z.im = √(J • u).im := by
    rw [Complex.norm_def, ← Real.sqrt_mul (normSq_nonneg _), iu, ← UpperHalfPlane.coe_im, hz, hu]
    congr 1
    have := normSq_eq_zero.not.2 w0
    simp [Real.mul_self_sqrt Q0.le, div_im]
    field_simp
  rw [F, this, ← n, norm_mul, norm_mul, norm_zpow, mul_zpow, norm_conj]
  simp [sign, A.norm]; ring
lemma Gen.bd {S : Set (Datum κ)} (h3 : St_four κ) (h1 : ForAllData St_series) (h2 : ForAllData St_cauchy) {c} (h : Gen S c) : ∃ f, Expands κ f c ∧ Bd κ f := by
  induction h with
  | @base A _ => exact ⟨A.f, (h1 κ A).1, bd_base A (h1 κ A) (h2 κ A)⟩
  | @dil c d hd _ ih =>
    obtain ⟨f, a, b⟩ := ih
    refine ⟨_, ((h3.1 f c a).2.2.2 d hd).1, fun h h0 => ?_⟩
    obtain ⟨C, hC⟩ := b (h / d) (by positivity)
    have d0 : 0 < (dg d 1).det := by simpa using hd
    have d1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    refine ⟨C, fun z w e hw => F_act κ f d0 z ▸ hC _ (w / d) ?_ (by rw [div_natCast_im]; gcongr)⟩
    rw [coe_gl_smul d0, ← e]; simp [dg]; field_simp
  | add _ _ i j =>
    obtain ⟨f, a, b⟩ := i
    obtain ⟨g, a', b'⟩ := j
    refine ⟨_, ex_add a a', fun h h0 => ?_⟩
    obtain ⟨C, hC⟩ := b h h0
    obtain ⟨C', hC'⟩ := b' h h0
    refine ⟨C + C', fun z w e hw => le_trans ?_ (add_le_add (hC z w e hw) (hC' z w e hw))⟩
    rw [F, F, F, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  | smul x _ i =>
    obtain ⟨f, a, b⟩ := i
    refine ⟨_, ex_smul x a, fun h h0 => ?_⟩
    obtain ⟨C, hC⟩ := b h h0
    refine ⟨‖x‖ * C, fun z w e hw => le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hC z w e hw) (norm_nonneg x))⟩
    simp [F, mul_assoc]
end Cusps
open Cusps

theorem s_cusps (h3 : ∀ κ, St_four κ) (h1 : ForAllData St_series) (h2 : ForAllData St_cauchy) : ForAllData St_cusps := by
  intro κ D S hD hS N hN hf
  have : NeZero N := ⟨hN.ne'⟩
  have bd : ∀ x : ℚ, Bd κ (act κ D.f (up x)) := fun x => by
    obtain ⟨g, a, b⟩ := (gen_ex hS x.den x.den_ne_zero x.num _ (.base hD)).bd (h3 κ) h1 h2
    rwa [ex_uniq (((h3 κ).1 _ _ (h1 κ D).1).2.1 x) (ex_congr a fun n => by rw [Rat.cast_def])]
  have sl : ∀ (γ : SL(2, ℤ)) z, F κ (D.f ∣[κ.k] γ) z = F κ D.f (γ • z) := fun γ z => by
    rw [← act_ratCastSL_eq_slash, F_act κ _ (by simp), gl_ratCastSL]; rfl
  have one : ∀ γ : SL(2, ℤ), ∃ C, ∀ z : ℍ, 1 / 2 ≤ z.im → F κ D.f (γ • z) ≤ C := fun γ => by
    have dt : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.det_coe
    by_cases h : γ 1 0 = 0
    · obtain ⟨C, hC⟩ := (h1 κ D).2.2.1 (1 / 2) (by norm_num)
      refine ⟨C, fun z hz => hC _ ?_⟩
      rw [h, mul_zero, sub_zero] at dt
      rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, h]
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' dt with ⟨-, e⟩ | ⟨-, e⟩ <;> simpa [e] using hz
    obtain ⟨C, hC⟩ := bd (γ 0 0 / γ 1 0) (1 / 2) (by norm_num)
    refine ⟨C, fun z hz => ?_⟩
    have e : zq γ = up (γ 0 0 / γ 1 0) * (up (-(γ 0 0 / γ 1 0)) * zq γ) := by
      rw [← mul_assoc]; simp [up, ← Matrix.one_fin_two]
    have d0 : 0 < (up (-(γ 0 0 / γ 1 0)) * zq γ).det := by simp
    rw [← sl, ← act_ratCastSL_eq_slash, e, act_mul κ _ (by simp) d0.ne', F_act κ _ d0]
    refine hC _ (γ 1 0 * (γ 1 0 * z + γ 1 1)) ?_ ?_
    · have c0 : (γ 1 0 : ℂ) ≠ 0 := by exact_mod_cast h
      have c1 : (γ 1 0 * z + γ 1 1 : ℂ) ≠ 0 := by rw [← ModularGroup.denom_apply]; exact denom_ne_zero _ _
      have dt' : (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℂ) = 1 := by exact_mod_cast dt
      rw [coe_gl_smul d0]
      simp [up, Matrix.mul_apply]
      field_simp
      linear_combination -dt'
    · have : (1 : ℝ) ≤ γ 1 0 * γ 1 0 := by exact_mod_cast Int.add_one_le_iff.2 (mul_self_pos.2 h)
      simp only [mul_im, add_im, intCast_im, intCast_re, UpperHalfPlane.coe_im]
      nlinarith
  choose C hC using one
  obtain ⟨B, hB⟩ := (Set.finite_range fun x : SL(2, ℤ) ⧸ Gamma1 N => C x.out⁻¹).bddAbove
  refine Submodule.subset_span ⟨(h1 κ D).2.1, ⟨B, fun z => ?_⟩, N, hN, fun γ h => hf γ ?_⟩
  · obtain ⟨γ, h⟩ := ModularGroup.exists_one_half_le_im_smul z
    obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul (Gamma1 N) γ
    refine le_trans (le_of_eq_of_le ?_ (hC _ _ h)) (hB ⟨γ, rfl⟩)
    rw [e, mul_inv_rev, mul_smul, inv_smul_smul, ← sl, hf _ (inv_mem δ.2), F]
  · rw [Gamma_mem] at h; rw [Gamma1_mem]; tauto

end GeneralLinearForms.ClassicalNewforms
