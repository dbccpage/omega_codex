import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaVerticalStripGrowth
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

def HasExpPiGrowthInStrips (h : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ C, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖h s‖ ≤ C * Real.exp (Real.pi * |s.im|)

lemma sb_inv_Gamma (h : InvGammaStripBound) : HasExpPiGrowthInStrips fun s => (Gamma s)⁻¹ := by
  intro a b
  obtain ⟨C, hC⟩ := h a b
  refine ⟨|C|, abs_nonneg _, fun s h1 h2 => (hC s h1 h2).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le

lemma sb_const_mul {h : ℂ → ℂ} (hh : HasExpPiGrowthInStrips h) (c : ℂ) : HasExpPiGrowthInStrips fun s => c * h s := by
  intro a b
  obtain ⟨C, hC0, hC⟩ := hh a b
  refine ⟨‖c‖ * C, by positivity, fun s h1 h2 => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC s h1 h2) (norm_nonneg _)

lemma sb_cpow_mul {h : ℂ → ℂ} (hh : HasExpPiGrowthInStrips h) (c : ℝ) (hc : 0 < c) : HasExpPiGrowthInStrips fun s => (c : ℂ) ^ s * h s := by
  intro a b
  obtain ⟨C, hC0, hC⟩ := hh a b
  refine ⟨(c ^ a + c ^ b) * C, by positivity, fun s h1 h2 => ?_⟩
  rw [norm_mul, mul_assoc, Complex.norm_cpow_eq_rpow_re_of_pos hc]
  have hp : c ^ s.re ≤ c ^ a + c ^ b := by
    have ha : 0 < c ^ a := Real.rpow_pos_of_pos hc _
    have hb : 0 < c ^ b := Real.rpow_pos_of_pos hc _
    rcases le_total 1 c with h | h
    · have := Real.rpow_le_rpow_of_exponent_le h h2
      linarith
    · have := Real.rpow_le_rpow_of_exponent_ge hc h h1
      linarith
  exact mul_le_mul hp (hC s h1 h2) (norm_nonneg _) (by positivity)

lemma sb_comp_div_two {h : ℂ → ℂ} (hh : HasExpPiGrowthInStrips h) : HasExpPiGrowthInStrips fun s => h (s / 2) := by
  intro a b
  obtain ⟨C, hC0, hC⟩ := hh (a / 2) (b / 2)
  refine ⟨C, hC0, fun s h1 h2 => ?_⟩
  have e1 : (s / 2).re = s.re / 2 := by simp
  have e2 : (s / 2).im = s.im / 2 := by simp
  refine (hC (s / 2) (by rw [e1]; linarith) (by rw [e1]; linarith)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
  rw [e2, abs_div]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  have := abs_nonneg s.im
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

lemma sb_comp_add_const {h : ℂ → ℂ} (hh : HasExpPiGrowthInStrips h) (u : ℂ) : HasExpPiGrowthInStrips fun s => h (s + u) := by
  intro a b
  obtain ⟨C, hC0, hC⟩ := hh (a + u.re) (b + u.re)
  refine ⟨C * Real.exp (Real.pi * |u.im|), by positivity, fun s h1 h2 => ?_⟩
  refine (hC (s + u) (by rw [add_re]; linarith) (by rw [add_re]; linarith)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
  rw [add_im, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  have := abs_add_le s.im u.im
  linarith

lemma stripBound_comp_neg {h : ℂ → ℂ} (hh : HasExpPiGrowthInStrips h) : HasExpPiGrowthInStrips fun s => h (-s) := by
  intro a b
  obtain ⟨C, hC0, hC⟩ := hh (-b) (-a)
  refine ⟨C, hC0, fun s h1 h2 => ?_⟩
  have := hC (-s) (by rw [neg_re]; linarith) (by rw [neg_re]; linarith)
  rwa [neg_im, abs_neg] at this

lemma sb_inv_GammaR (h : InvGammaStripBound) : HasExpPiGrowthInStrips fun s => (Gammaℝ s)⁻¹ := by
  have := sb_comp_div_two (sb_cpow_mul (sb_inv_Gamma h) Real.pi Real.pi_pos)
  convert this using 2 with s
  rw [Gammaℝ_def, mul_inv, neg_div, cpow_neg, inv_inv]

lemma sb_inv_GammaC (h : InvGammaStripBound) : HasExpPiGrowthInStrips fun s => (Gammaℂ s)⁻¹ := by
  have := sb_const_mul (sb_cpow_mul (sb_inv_Gamma h) (2 * Real.pi) (by positivity)) (2⁻¹)
  convert this using 2 with s
  rw [Gammaℂ_def, mul_inv, mul_inv, cpow_neg, inv_inv]
  push_cast
  ring

lemma sb_iL_apply (h : InvGammaStripBound) (𝕜 : Type) [RCLike 𝕜] (i : ℤ) : HasExpPiGrowthInStrips fun s => iL 𝕜 (i, s) := by
  unfold iL
  by_cases hd : dd 𝕜 = 1
  · simp only [hd, if_true]
    exact sb_comp_add_const (sb_inv_GammaR h) _
  · simp only [hd, if_false]
    exact sb_comp_add_const (sb_inv_GammaC h) _

lemma sb_iR_apply (h : InvGammaStripBound) (𝕜 : Type) [RCLike 𝕜] (i : ℤ) : HasExpPiGrowthInStrips fun s => iR 𝕜 (i, s) := by
  have := sb_const_mul (stripBound_comp_neg (sb_comp_add_const (sb_iL_apply h 𝕜 (-i)) 1)) (I ^ (-(wt 𝕜 i : ℤ)))
  convert this using 2 with s
  simp only [iR]
  rw [sub_eq_neg_add]

lemma differentiable_iL (𝕜 : Type) [RCLike 𝕜] (i : ℤ) : Differentiable ℂ fun s => iL 𝕜 (i, s) := by
  unfold iL
  by_cases hd : dd 𝕜 = 1
  · simp only [hd, if_true]
    exact differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)
  · simp only [hd, if_false]
    exact differentiable_Gammaℂ_inv.comp (differentiable_id.add_const _)

lemma differentiable_iR (𝕜 : Type) [RCLike 𝕜] (i : ℤ) : Differentiable ℂ fun s => iR 𝕜 (i, s) := by
  exact ((differentiable_iL 𝕜 (-i)).comp (differentiable_id.const_sub 1)).const_mul (I ^ (-(wt 𝕜 i : ℤ)))

lemma quad (t c : ℝ) : -(t + c) ^ 2 + Real.pi * |t + c| ≤ -t ^ 2 / 2 + (3 * c ^ 2 + Real.pi ^ 2 + Real.pi * |c|) := by
  have h1 : |t + c| ≤ |t| + |c| := abs_add_le t c
  have h2 : Real.pi * |t + c| ≤ Real.pi * |t| + Real.pi * |c| := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  have h3 : Real.pi * |t| ≤ t ^ 2 / 4 + Real.pi ^ 2 := by
    have := sq_nonneg (|t| / 2 - Real.pi)
    have e := sq_abs t
    nlinarith
  have h4 : 0 ≤ (t / 2 + 2 * c) ^ 2 := sq_nonneg _
  nlinarith

lemma fac {h : ℂ → ℂ} (hh : HasExpPiGrowthInStrips h) (z : ℂ) (a b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
    ‖exp ((s + z) ^ 2) * h (s + z)‖ ≤ C * Real.exp (-s.im ^ 2 / 2) := by
  obtain ⟨C, hC0, hC⟩ := hh (a + z.re) (b + z.re)
  refine ⟨Real.exp ((a + z.re) ^ 2 + (b + z.re) ^ 2 + (3 * z.im ^ 2 + Real.pi ^ 2 + Real.pi * |z.im|)) * C, by positivity,
    fun s h1 h2 => ?_⟩
  have hb := hC (s + z) (by rw [add_re]; linarith) (by rw [add_re]; linarith)
  rw [norm_mul, Complex.norm_exp]
  have e : ((s + z) ^ 2).re = (s.re + z.re) ^ 2 - (s.im + z.im) ^ 2 := by
    simp [sq, mul_re]
  rw [e]
  rw [add_im] at hb
  have hs : (s.re + z.re) ^ 2 ≤ (a + z.re) ^ 2 + (b + z.re) ^ 2 := by
    rcases le_total 0 (s.re + z.re) with h | h <;> nlinarith [sq_nonneg (a + z.re), sq_nonneg (b + z.re)]
  have hq := quad s.im z.im
  calc Real.exp ((s.re + z.re) ^ 2 - (s.im + z.im) ^ 2) * ‖h (s + z)‖
      ≤ Real.exp ((s.re + z.re) ^ 2 - (s.im + z.im) ^ 2) * (C * Real.exp (Real.pi * |s.im + z.im|)) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = C * Real.exp ((s.re + z.re) ^ 2 - (s.im + z.im) ^ 2 + Real.pi * |s.im + z.im|) := by
        rw [Real.exp_add]; ring
    _ ≤ C * Real.exp ((a + z.re) ^ 2 + (b + z.re) ^ 2 + (3 * z.im ^ 2 + Real.pi ^ 2 + Real.pi * |z.im|) + -s.im ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC0
    _ = _ := by rw [Real.exp_add]; ring

lemma prod_bd (g : CharacterEntry → ℂ → ℂ) (E : ℂ → ℝ) (hE0 : ∀ s, 0 ≤ E s) (S : Set ℂ)
    (h : ∀ x, ∃ C, 0 ≤ C ∧ ∀ s ∈ S, ‖g x s‖ ≤ C * E s) (L : Multiset CharacterEntry) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ S, ‖(L.map fun x => g x s).prod‖ ≤ C * E s ^ Multiset.card L := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨1, zero_le_one, fun s _ => by simp⟩
  | cons x L ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨D, hD0, hD⟩ := h x
    refine ⟨D * C, by positivity, fun s hs => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    calc ‖g x s‖ * ‖(L.map fun x => g x s).prod‖ ≤ (D * E s) * (C * E s ^ Multiset.card L) :=
          mul_le_mul (hD s hs) (hC s hs) (norm_nonneg _) (mul_nonneg hD0 (hE0 s))
      _ = _ := by ring

lemma prod_dif (g : CharacterEntry → ℂ → ℂ) (h : ∀ x, Differentiable ℂ (g x)) (L : Multiset CharacterEntry) :
    Differentiable ℂ fun s => (L.map fun x => g x s).prod := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons x L ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h x).mul ih

lemma all (h : ℤ → ℂ → ℂ) (hd : ∀ i, Differentiable ℂ (h i)) (hb : ∀ i, HasExpPiGrowthInStrips (h i)) (L : Multiset CharacterEntry) :
    Differentiable ℂ (fun s => (L.map fun x : CharacterEntry => exp ((s + x.2) ^ 2) * h x.1 (s + x.2)).prod) ∧
    (L ≠ 0 → ∀ a b : ℝ, ∃ C, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖(L.map fun x : CharacterEntry => exp ((s + x.2) ^ 2) * h x.1 (s + x.2)).prod‖ ≤ C * Real.exp (-s.im ^ 2 / 2)) := by
  refine ⟨prod_dif (fun x s => exp ((s + x.2) ^ 2) * h x.1 (s + x.2)) (fun x => ?_) L, fun hL a b => ?_⟩
  · exact (((differentiable_id.add_const _).pow 2).cexp).mul ((hd x.1).comp (differentiable_id.add_const _))
  · obtain ⟨C, hC0, hC⟩ := prod_bd (fun x s => exp ((s + x.2) ^ 2) * h x.1 (s + x.2)) (fun s => Real.exp (-s.im ^ 2 / 2))
      (fun s => (Real.exp_pos _).le) {s | a ≤ s.re ∧ s.re ≤ b}
      (fun x => by
        obtain ⟨C, hC0, hC⟩ := fac (hb x.1) x.2 a b
        exact ⟨C, hC0, fun s hs => hC s hs.1 hs.2⟩) L
    refine ⟨C, hC0, fun s h1 h2 => (hC s ⟨h1, h2⟩).trans (mul_le_mul_of_nonneg_left ?_ hC0)⟩
    refine pow_le_of_le_one (Real.exp_pos _).le ?_ (by simpa using hL)
    rw [Real.exp_le_one_iff]
    have := sq_nonneg s.im
    linarith

theorem main : InvGammaStripBound → GammaFactorsEntireGaussianDecay := by
  intro hig 𝕜 _ L
  obtain ⟨d1, b1⟩ := all (fun i s => iL 𝕜 (i, s)) (differentiable_iL 𝕜) (sb_iL_apply hig 𝕜) L
  obtain ⟨d2, b2⟩ := all (fun i s => iR 𝕜 (i, s)) (differentiable_iR 𝕜) (sb_iR_apply hig 𝕜) L
  refine ⟨d1, d2, fun hL a b => ?_⟩
  obtain ⟨C1, h10, h1⟩ := b1 hL a b
  obtain ⟨C2, h20, h2⟩ := b2 hL a b
  refine ⟨C1 + C2, fun s ha hb => ⟨(h1 s ha hb).trans ?_, (h2 s ha hb).trans ?_⟩⟩ <;>
  · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    linarith

end GeneralLinearForms.Proofs₂.GammaVerticalStripGrowth
