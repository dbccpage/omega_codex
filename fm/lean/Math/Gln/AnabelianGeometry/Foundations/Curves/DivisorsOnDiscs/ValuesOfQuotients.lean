import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorsOnDiscs.TwistedGluedSpace
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section V
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem valuation_le_one_of_val₂ {V : HPlace k L} {f : L} {c : k} (h : Val V f c) : V.1.valuation f ≤ 1 := by
  rw [val_iff_valuation_sub_lt_one] at h
  have e : f = (f - algebraMap k L c) + algebraMap k L c := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h.le ((V.1.valuation_le_one_iff _).2 (V.2.1 c)))

theorem place_val_mul {V : HPlace k L} {f g : L} {c d : k} (hf : Val V f c) (hg : Val V g d) :
    Val V (f * g) (c * d) := by
  have hg1 := valuation_le_one_of_val₂ hg
  rw [val_iff_valuation_sub_lt_one] at *
  have e : f * g - algebraMap k L (c * d) =
      (f - algebraMap k L c) * g + algebraMap k L c * (g - algebraMap k L d) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hg1) hf
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))) hg

theorem place_val_pow {V : HPlace k L} {f : L} {c : k} (hf : Val V f c) (n : ℕ) :
    Val V (f ^ n) (c ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, val_iff_valuation_sub_lt_one, map_one, sub_self, map_zero]; exact zero_lt_one
  | succ n ih => rw [pow_succ, pow_succ]; exact place_val_mul ih hf

theorem valuation_eq_one_of_val_ne_zero₂ {V : HPlace k L} {f : L} {c : k} (hf : Val V f c) (hc : c ≠ 0) :
    V.1.valuation f = 1 := by
  rw [val_iff_valuation_sub_lt_one] at hf
  have e : f = (f - algebraMap k L c) + algebraMap k L c := by ring
  have h' : V.1.valuation (f - algebraMap k L c) < V.1.valuation (algebraMap k L c) := by
    rw [valuation_algebraMap_const_eq_one₉ V hc]; exact hf
  rw [e, V.1.valuation.map_add_eq_of_lt_right h', valuation_algebraMap_const_eq_one₉ V hc]

theorem place_val_inv {V : HPlace k L} {f : L} {c : k} (hf : Val V f c) (hc : c ≠ 0) :
    Val V f⁻¹ c⁻¹ := by
  have hu := valuation_eq_one_of_val_ne_zero₂ hf hc
  have hf0 : f ≠ 0 := by intro h; rw [h, map_zero] at hu; exact zero_ne_one hu
  have hcF : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  rw [val_iff_valuation_sub_lt_one] at *
  have e : f⁻¹ - algebraMap k L c⁻¹ = (algebraMap k L c - f) * (f⁻¹ * (algebraMap k L c)⁻¹) := by
    rw [map_inv₀]; field_simp
  rw [e, map_mul, map_mul, map_inv₀, map_inv₀, hu, valuation_algebraMap_const_eq_one₉ V hc, inv_one, mul_one,
    mul_one, ← Valuation.map_neg, neg_sub]
  exact hf

theorem ne_zero_of_val_ne_zero₂ {V : HPlace k L} {f : L} {c : k} (hf : Val V f c) (hc : c ≠ 0) : f ≠ 0 := by
  have hu := valuation_eq_one_of_val_ne_zero₂ hf hc
  intro h; rw [h, map_zero] at hu; exact zero_ne_one hu
end V

section C
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem mem_and_inv_mem_of_over_bad (hM2 : M2) {D E : HDiv Ω F} (hDon : M.IsSupportedOverGoodPoints D) (hEon : M.IsSupportedOverGoodPoints E) {h : F}
    (hh : IsPrincipalDivisorOf h E) (huF : ∀ V : HPlace Ω F, ∃ t, IsUnif V t) {a : F} (ha : a ∈ LSp D) {w : M.SpecialFibrePlace}
    (hw : ¬ M.Gd w) {Q : HPlace Ω F} (hQ : M.PlaceReducesTo₂ Q w) : a ∈ Q.1 ∧ h⁻¹ ∈ Q.1 := by
  obtain ⟨τ, hτ⟩ := huF Q
  constructor
  · have := mem_riemannRochSpace_iff_inL₃.1 ha Q τ hτ
    rw [divisor_apply_eq_zero_of_over_bad M hM2 hDon hw hQ, neg_zero, zpow_zero] at this
    exact (Q.1.valuation_le_one_iff _).1 this
  · have hv := hh.2 Q τ hτ
    rw [divisor_apply_eq_zero_of_over_bad M hM2 hEon hw hQ, zpow_zero] at hv
    rw [← Q.1.valuation_le_one_iff, map_inv₀, hv, inv_one]

theorem red_inv_of_valuation_eq_one {i : Fin M.n} {y : F} (hy : (M.V i).valuation y = 1) :
    M.red i y⁻¹ = (M.red i y)⁻¹ := by
  have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have hm : y ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 hy.le
  have hm' : y⁻¹ ∈ M.V i := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hy, inv_one]
  have h1 := LtL_red_mul M hm hm'
  rw [mul_inv_cancel₀ hy0, reduction_eq_residueMap M i (one_mem _)] at h1
  have h1' : M.red i y * M.red i y⁻¹ = 1 := by rw [← h1]; exact map_one (M.R i)
  exact eq_inv_of_mul_eq_one_right h1'

theorem val_red_mul_pow_mul_inv (hM2 : M2) {D E : HDiv Ω F} (hDon : M.IsSupportedOverGoodPoints D) (hEon : M.IsSupportedOverGoodPoints E) {h : F}
    (hh : IsPrincipalDivisorOf h E) (huF : ∀ V : HPlace Ω F, ∃ t, IsUnif V t) (N : ℕ) (hN : 0 < N) (c : Fin M.n → Ω)
    (hc : ∀ i, (M.V i).valuation (algebraMap Ω F (c i ^ N) * h) = 1) {a a' : F} (ha : a ∈ LSp D)
    (ha' : a' ∈ LSp D) (hA : ∀ i, algebraMap Ω F (c i) * a ∈ M.V i)
    (hA' : ∀ i, algebraMap Ω F (c i) * a' ∈ M.V i) {w : M.SpecialFibrePlace} (hw : ¬ M.Gd w) :
    ∃ c0 : κ, ∀ w', M.SameChartValues w w' → Val w'.2 (M.red w'.1 (algebraMap Ω F (c w'.1) * a) *
      M.red w'.1 (algebraMap Ω F (c w'.1) * a') ^ (N - 1) *
        (M.red w'.1 (algebraMap Ω F (c w'.1 ^ N) * h))⁻¹) c0 := by
  have hM := hM2 l Ω κ F b M
  have hc0 : ∀ j, c j ≠ 0 := by
    intro j h0; have := hc j; rw [h0, zero_pow hN.ne', map_zero, zero_mul, map_zero] at this
    exact zero_ne_one this
  have hh0 : h ≠ 0 := hh.1
  set x := a * a' ^ (N - 1) * h⁻¹ with hx
  have hxe : ∀ j, x = (algebraMap Ω F (c j) * a) * (algebraMap Ω F (c j) * a') ^ (N - 1) *
      (algebraMap Ω F (c j ^ N) * h)⁻¹ := by
    intro j
    have hcF : algebraMap Ω F (c j) ≠ 0 := (_root_.map_ne_zero _).2 (hc0 j)
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [hx, map_pow, Nat.add_sub_cancel, mul_pow, pow_succ]
    field_simp
  have hinvV : ∀ j, (algebraMap Ω F (c j ^ N) * h)⁻¹ ∈ M.V j := fun j => by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hc j, inv_one]
  have hxV : ∀ j, x ∈ M.V j := fun j => by
    rw [hxe j]; exact mul_mem (mul_mem (hA j) (pow_mem (hA' j) _)) (hinvV j)
  have hred : ∀ j, M.red j x = M.red j (algebraMap Ω F (c j) * a) *
      M.red j (algebraMap Ω F (c j) * a') ^ (N - 1) * (M.red j (algebraMap Ω F (c j ^ N) * h))⁻¹ := by
    intro j
    rw [hxe j, LtL_red_mul M (mul_mem (hA j) (pow_mem (hA' j) _)) (hinvV j),
      LtL_red_mul M (hA j) (pow_mem (hA' j) _), LtL_red_pow M (hA' j), red_inv_of_valuation_eq_one M (hc j)]
  have hQ1 : ∀ Q, M.PlaceReducesTo₂ Q w → x ∈ Q.1 := by
    intro Q hQ
    obtain ⟨h1, h2⟩ := mem_and_inv_mem_of_over_bad M hM2 hDon hEon hh huF ha hw hQ
    obtain ⟨h1', -⟩ := mem_and_inv_mem_of_over_bad M hM2 hDon hEon hh huF ha' hw hQ
    exact mul_mem (mul_mem h1 (pow_mem h1' _)) h2
  obtain ⟨c1, hc1, -⟩ := (hM.2.2 w).2.2 x hQ1 (fun w' _ => hxV w'.1)
  exact ⟨c1, fun w' hs => by rw [← hred]; exact hc1 w' hs⟩
end C
end PadicSections.G.LocalCurveModels
