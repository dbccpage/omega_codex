import Mathlib
open Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.t6_conv
variable {n : ℕ}

abbrev Msq (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

def inverseFormValue (x : Fin n → ℂ) (Y : Msq n) : ℝ := (star x ⬝ᵥ (Y⁻¹ *ᵥ x)).re

theorem conv_prod {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] {C : Set V} (f : ι → V → ℝ)
    (hf : ∀ i, ∀ p ∈ C, 0 < f i p) (hc : ∀ i, ConcaveOn ℝ C fun p => (f i p)⁻¹) (hC : Convex ℝ C)
    {c : ℝ} (c0 : 0 < c) : Convex ℝ {p | p ∈ C ∧ ∏ i, f i p < c} := by
  have hl : ∀ i, ConcaveOn ℝ C fun p => Real.log (f i p)⁻¹ := fun i => by
    refine ⟨hC, fun p hp q hq a b ha hb hab => ?_⟩
    have hp' : 0 < (f i p)⁻¹ := inv_pos.2 (hf i p hp)
    have hq' : 0 < (f i q)⁻¹ := inv_pos.2 (hf i q hq)
    have h1 := (hc i).2 hp hq ha hb hab
    have h2 := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hp') (Set.mem_Ioi.2 hq') ha hb hab
    have hm : 0 < a • (f i p)⁻¹ + b • (f i q)⁻¹ :=
      convex_Ioi (0 : ℝ) (Set.mem_Ioi.2 hp') (Set.mem_Ioi.2 hq') ha hb hab
    exact h2.trans (Real.log_le_log hm h1)
  have hL : ConcaveOn ℝ C fun p => ∑ i, Real.log (f i p)⁻¹ := by
    refine ⟨hC, fun p hp q hq a b ha hb hab => ?_⟩
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (hl i).2 hp hq ha hb hab
  convert hL.convex_gt (-Real.log c) using 1
  ext p
  show (p ∈ C ∧ _) ↔ (p ∈ C ∧ _)
  refine and_congr_right fun hp => ?_
  have e : ∑ i, Real.log (f i p)⁻¹ = -Real.log (∏ i, f i p) := by
    rw [Real.log_prod fun i _ => (hf i p hp).ne', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Real.log_inv _
  rw [e, neg_lt_neg_iff, Real.log_lt_log_iff (Finset.prod_pos fun i _ => hf i p hp) c0]

theorem star_dot (x a : Fin n → ℂ) : star (star x ⬝ᵥ a) = star a ⬝ᵥ x := by
  rw [star_dotProduct, star_star, dotProduct_comm]

theorem ge_inv {Y : Msq n} (hY : Y.PosDef) {x y a : Fin n → ℂ} (hy : Y *ᵥ y = x)
    (hr : 0 < (star x ⬝ᵥ y).re) (ha : star x ⬝ᵥ a = 1) :
    ((star x ⬝ᵥ y).re)⁻¹ ≤ (star a ⬝ᵥ (Y *ᵥ a)).re := by
  have hH : Yᴴ = Y := hY.isHermitian
  set r := (star x ⬝ᵥ y).re with hrdef
  have hs : star y ᵥ* Y = star x := by rw [← hy, star_mulVec, hH]
  have e1 : star y ⬝ᵥ (Y *ᵥ a) = 1 := by rw [dotProduct_mulVec, hs, ha]
  have e2 : star a ⬝ᵥ (Y *ᵥ y) = 1 := by rw [hy, ← star_dot, ha, star_one]
  have e3 : (star y ⬝ᵥ (Y *ᵥ y)).re = r := by rw [dotProduct_mulVec, hs]
  have h0 := hY.posSemidef.dotProduct_mulVec_nonneg (a - ((r⁻¹ : ℝ) : ℂ) • y)
  have h1 := (Complex.le_def.1 h0).1
  have hexp : star (a - ((r⁻¹ : ℝ) : ℂ) • y) ⬝ᵥ (Y *ᵥ (a - ((r⁻¹ : ℝ) : ℂ) • y)) =
      star a ⬝ᵥ (Y *ᵥ a) - ((r⁻¹ : ℝ) : ℂ) * (star a ⬝ᵥ (Y *ᵥ y)) - ((r⁻¹ : ℝ) : ℂ) * (star y ⬝ᵥ (Y *ᵥ a))
        + ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * (star y ⬝ᵥ (Y *ᵥ y)) := by
    simp only [star_sub, star_smul, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hexp, e1, e2] at h1
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Complex.mul_im, e3] at h1
  have hri : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  nlinarith [h1, hri]

theorem posDef_comb {Y Z : Msq n} (hY : Y.PosDef) (hZ : Z.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : (a • Y + b • Z).PosDef := by
  have key : ∀ (t : ℝ) (W : Msq n), t • W = (t : ℂ) • W := fun t W => by ext i j; simp
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    simpa [this] using hZ
  rcases hb.eq_or_lt with rfl | hb'
  · have : a = 1 := by linarith
    simpa [this] using hY
  rw [key, key]
  exact (hY.smul (Complex.zero_lt_real.2 ha')).add (hZ.smul (Complex.zero_lt_real.2 hb'))

theorem qvalue_eq {Y : Msq n} (hY : Y.PosDef) {x : Fin n → ℂ} : (inverseFormValue x Y : ℂ) = star x ⬝ᵥ (Y⁻¹ *ᵥ x) := by
  have h := Complex.le_def.1 (hY.inv.posSemidef.dotProduct_mulVec_nonneg x)
  exact Complex.ext (by simp [inverseFormValue]) (by simpa using h.2)

theorem qvalue_pos {Y : Msq n} (hY : Y.PosDef) {x : Fin n → ℂ} (hx : x ≠ 0) : 0 < inverseFormValue x Y :=
  (Complex.pos_iff.1 (hY.inv.dotProduct_mulVec_pos hx)).1

theorem inv_inverseFormValue_le {Y : Msq n} (hY : Y.PosDef) {x a : Fin n → ℂ} (hx : x ≠ 0) (ha : star x ⬝ᵥ a = 1) :
    (inverseFormValue x Y)⁻¹ ≤ (star a ⬝ᵥ (Y *ᵥ a)).re := by
  have hu : IsUnit Y.det := (isUnit_iff_isUnit_det _).1 hY.isUnit
  exact ge_inv hY (mulVec_mulVec .. |>.trans (by rw [mul_nonsing_inv Y hu, one_mulVec])) (qvalue_pos hY hx) ha

theorem exists_inv_inverseFormValue_eq {Y : Msq n} (hY : Y.PosDef) {x : Fin n → ℂ} (hx : x ≠ 0) :
    ∃ a, star x ⬝ᵥ a = 1 ∧ (inverseFormValue x Y)⁻¹ = (star a ⬝ᵥ (Y *ᵥ a)).re := by
  have hu : IsUnit Y.det := (isUnit_iff_isUnit_det _).1 hY.isUnit
  have hr := qvalue_pos hY hx
  have hc := qvalue_eq hY (x := x)
  have hrc : (inverseFormValue x Y : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hyx : Y *ᵥ (Y⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv Y hu, one_mulVec]
  refine ⟨(((inverseFormValue x Y)⁻¹ : ℝ) : ℂ) • (Y⁻¹ *ᵥ x), ?_, ?_⟩
  · rw [dotProduct_smul, ← hc]
    simp [hrc]
  · have hs : star (Y⁻¹ *ᵥ x) ⬝ᵥ x = (inverseFormValue x Y : ℂ) := by
      rw [← star_dot, ← hc, Complex.star_def, Complex.conj_ofReal]
    simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, hyx, hs, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
    have e : (((inverseFormValue x Y)⁻¹ : ℝ) : ℂ) * ((((inverseFormValue x Y)⁻¹ : ℝ) : ℂ) * (inverseFormValue x Y : ℂ)) = (((inverseFormValue x Y)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv]
      field_simp
    rw [e, Complex.ofReal_re]

theorem concave_inv_inverseFormValue {x : Fin n → ℂ} (hx : x ≠ 0) {Y Z : Msq n} (hY : Y.PosDef) (hZ : Z.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (inverseFormValue x Y)⁻¹ + b * (inverseFormValue x Z)⁻¹ ≤ (inverseFormValue x (a • Y + b • Z))⁻¹ := by
  obtain ⟨u, hu, e⟩ := exists_inv_inverseFormValue_eq (posDef_comb hY hZ ha hb hab) hx
  rw [e]
  have h1 := inv_inverseFormValue_le hY hx hu
  have h2 := inv_inverseFormValue_le hZ hx hu
  have : (star u ⬝ᵥ ((a • Y + b • Z) *ᵥ u)).re = a * (star u ⬝ᵥ (Y *ᵥ u)).re + b * (star u ⬝ᵥ (Z *ᵥ u)).re := by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul]
  rw [this]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

end ArtinGaloisProofs.t6_conv
