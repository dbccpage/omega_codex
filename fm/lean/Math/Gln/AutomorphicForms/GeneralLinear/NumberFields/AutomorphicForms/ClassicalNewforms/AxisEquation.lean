import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.AxisSeries

open NumberField Filter Complex CongruenceSubgroup MeasureTheory Topology Asymptotics
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (HasEigenvalue Rapid IsSmooth along)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Axis
variable {κ : ArchimedeanType} {c : ℤ → ℂ} {f : ℍ → ℂ} {e : ℕ} {δ ξ : ℂ} {Q y : ℝ}

def dif (κ : ArchimedeanType) (f : ℍ → ℂ) (Q : ℝ) (ξ : ℂ) (z : ℍ) : ℂ := f (ofComplex (-1 / (Q * z))) - ξ * (√Q * z : ℂ) ^ κ.k * conj (f (J • z))

lemma dif_eq (hy : 0 < y) (x : ℝ) : dif κ f Q ξ (ofComplex (x + y * I)) =
    f (ofComplex (-1 / (Q * (x + y * I)))) - ξ * (√Q * (x + y * I) : ℂ) ^ κ.k * conj (f (ofComplex ((-x : ℝ) + y * I))) := by
  have i : 0 < (x + y * I).im := by simpa using hy
  rw [dif, J_smul, ofComplex_apply_of_im_pos i]
  congr 5; simp [add_comm]

lemma inv_eq (hQ : 0 < Q) (hy : 0 < y) : -1 / (Q * (y * I)) = (1 / (Q * y) : ℝ) * I := by
  have := ofReal_ne_zero.2 hQ.ne'
  have := ofReal_ne_zero.2 hy.ne'
  push_cast; field_simp; simp

lemma dif_value (hW : St_bessel κ) (hc : Expands κ f c) (hp : ∀ n : ℕ, c (-n) = δ * c n) (hδ : conj δ = δ) (hQ : 0 < Q) (hy : 0 < y) :
    (√(1 / (Q * y)) : ℂ) ^ κ.k * dif κ f Q ξ (ofComplex (y * I)) = (1 + δ) * (axis κ 0 c (1 / (Q * y)) - I ^ κ.k * ξ * conj (axis κ 0 c y)) := by
  have a := dif_eq (κ := κ) (f := f) (Q := Q) (ξ := ξ) hy 0
  simp only [ofReal_zero, zero_add, neg_zero] at a
  have b := congrArg conj (value hW hc hp hy)
  simp only [map_mul, map_add, map_one, hδ, map_zpow₀, conj_ofReal] at b
  have r : √(1 / (Q * y)) * (√Q * y) = √y := by
    have := Real.sqrt_pos.2 hQ
    have := Real.sqrt_pos.2 hy
    rw [one_div, Real.sqrt_inv, Real.sqrt_mul hQ.le]; field_simp; exact (Real.sq_sqrt hy.le).symm
  have r' : (√(1 / (Q * y)) : ℂ) ^ κ.k * (√Q * (y * I) : ℂ) ^ κ.k = I ^ κ.k * (√y : ℂ) ^ κ.k := by
    rw [← mul_zpow, ← mul_zpow, ← r]; congr 1; push_cast; ring
  rw [a, inv_eq hQ hy, mul_sub, value hW hc hp (by positivity)]
  linear_combination (-ξ * conj (f (ofComplex (y * I)))) * r' - I ^ κ.k * ξ * b

lemma dif_slope (hW : St_bessel κ) (hc : Expands κ f c) (hp : ∀ n : ℕ, c (-n) = δ * c n) (hδ : conj δ = δ) (hQ : 0 < Q) (hy : 0 < y)
    (hk : κ.k = 0) (hs : IsSmooth (f ∘ ofComplex)) : HasDerivAt (fun x : ℝ => dif κ f Q ξ (ofComplex (x + y * I)))
      (-(2 * π * I / y) * (1 - δ) * (axis κ 1 c (1 / (Q * y)) + ξ * conj (axis κ 1 c y))) 0 := by
  have Q0 := ofReal_ne_zero.2 hQ.ne'
  have y0 := ofReal_ne_zero.2 hy.ne'
  have hy' : 0 < 1 / (Q * y) := by positivity
  have a := slope hW hc hp hy
  have b := slope hW hc hp hy'
  simp only [hk, zpow_zero, one_mul, mul_one, dif_eq hy] at a b ⊢
  replace b := (hs.re hy' 0).unique b
  have d : HasDerivAt (fun x : ℝ => -1 / (Q * (x + y * I))) ((-1 / (Q * y ^ 2) : ℝ) • (1 : ℂ)) 0 := by
    have := (((ofRealCLM.hasDerivAt (x := 0)).add_const (y * I)).const_mul (Q : ℂ)).inv (by simp [Q0, y0])
    convert this.neg using 1
    · funext x; simp [neg_div]
    · simp [mul_pow]; field_simp
  have u := (hs.hasFDerivAt hy' 0).comp_hasDerivAt_of_eq 0 d (by simpa using (inv_eq hQ hy).symm)
  rw [map_smul] at u
  have v := ((a.scomp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) (by simp)).star).const_mul ξ
  convert u.sub v using 1
  · rfl
  rw [along] at b
  rw [b]
  simp only [real_smul, star_def, map_mul, map_div₀, map_sub, map_one, hδ, conj_ofReal, conj_I, map_ofNat]
  push_cast; field_simp; ring

lemma smul (hc : Expands κ f c) (a : ℂ) : Expands κ (a • f) fun n => a * c n := by
  obtain ⟨h0, ⟨B, hB⟩, h⟩ := hc
  refine ⟨by simp [h0], ⟨‖a‖ * B, fun n => by rw [norm_mul]; gcongr; exact hB n⟩, fun z => ?_⟩
  convert (h z).mul_left a using 1
  · funext n; ring
  · simp only [Pi.smul_apply, smul_eq_mul]; ring

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {b : ℕ → ℂ}
lemma odd (h : Normal κ χ f b e ξ) (he : e = 1) : κ.k = 0 := by
  cases κ with
  | maass t => rfl
  | hol w =>
    refine (h.ne (funext fun z => ?_)).elim
    have : f z = (-1) ^ e * f z := congrFun h.parity.2 z
    rw [he] at this
    rw [Pi.zero_apply]; linear_combination this / 2

end Axis
open Axis
theorem s_axis (h1 : ∀ κ, St_space κ) (h2 : ∀ κ, St_bessel κ) (h3 : ∀ κ, St_four κ) (h4 : ∀ κ, FormSpaceCharacterization₂ κ) : All St_axis := by
  intro κ N χ hN f b e ξ h
  have hV := (((h4 κ N hN).1 χ f).1 h.form).1
  obtain ⟨u, A, v⟩ := h3 κ
  obtain ⟨hc, -, hp⟩ := v f hV h.form.act_up_one
  have he := h.parity.1
  have hQ : (0 : ℝ) < N := by exact_mod_cast hN
  replace hp (n : ℕ) : co κ f (-n) = (if κ.k = 0 then (-1) ^ e else 0) * co κ f n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hc.1]
    rw [hp n (by exact_mod_cast hn), h.parity.2, (u _ _ (smul hc _)).1]; simp
  have hδ : conj (if κ.k = 0 then (-1 : ℂ) ^ e else 0) = if κ.k = 0 then (-1) ^ e else 0 := by split_ifs <;> simp
  have hd (z) : dif κ f N ξ z = 0 := by rw [dif, ofReal_natCast, h.fricke.2, sub_self]
  have E : ∀ y > 0, axis κ e (co κ f) (1 / (N * y)) = sign κ e ξ * conj (axis κ e (co κ f) y) := fun y hy => by
    interval_cases e
    · have := dif_value (ξ := ξ) (h2 κ) hc hp hδ hQ hy
      rw [hd, mul_zero, zero_eq_mul, sub_eq_zero] at this
      rw [this.resolve_left (by split_ifs <;> norm_num), sign, pow_zero, mul_one]
    · have k := odd h rfl
      have s : IsSmooth (f ∘ ofComplex) := by
        have := (((h1 κ).1 f).1 hV).1
        cases κ with
        | maass t => exact HasEigenvalue.isSmooth this
        | hol w => exact absurd k (by simp only [ArchimedeanType.k]; omega)
      have := dif_slope (ξ := ξ) (h2 κ) hc hp hδ hQ hy k s
      simp only [hd] at this
      have := (mul_eq_zero.1 (this.unique (hasDerivAt_const _ _))).resolve_left (by simp [k, hy.ne'])
      rw [sign, k]; simp only [zpow_zero, pow_one]; linear_combination this
  refine ⟨⟨cont (h2 κ) hc he, top (h2 κ) hc he, fun n => ?_⟩, E⟩
  have t : Tendsto (fun y : ℝ => 1 / (N * y)) (𝓝[>] 0) atTop := by
    simpa only [one_div, mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.2 hQ)
  refine .trans (.of_bound 1 (eventually_mem_nhdsWithin.mono fun y hy => ?_)) (((top (h2 κ) hc he n).comp_tendsto t).trans ?_)
  · simp only [Function.comp, E y hy]; simp [sign, h.fricke.1]
  · refine ((isBigO_refl _ _).const_mul_left ((N : ℝ) ^ n)).congr_left fun y => ?_
    simp [mul_pow]

end GeneralLinearForms.ClassicalNewforms
