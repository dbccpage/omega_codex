import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorsOnDiscs.ScaledReduction
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem val_mul_pow_mul_inv {k L : Type} [Field k] [Field L] [Algebra k L] {V : HPlace k L}
    {f f' H τ : L} {p1 p2 lam : k} (N : ℕ) (hN : 0 < N) (hτ : τ ≠ 0) (h1 : Val V (f * τ) p1)
    (h2 : Val V (f' * τ) p2) (h3 : Val V (H * τ ^ N) lam) (hl : lam ≠ 0) :
    Val V (f * f' ^ (N - 1) * H⁻¹) (p1 * p2 ^ (N - 1) * lam⁻¹) := by
  have hH : H ≠ 0 := by
    intro h0; have := ne_zero_of_val_ne_zero₂ h3 hl; rw [h0, zero_mul] at this; exact this rfl
  have e : f * f' ^ (N - 1) * H⁻¹ = (f * τ) * (f' * τ) ^ (N - 1) * (H * τ ^ N)⁻¹ := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel, mul_pow, pow_succ]
    field_simp
  rw [e]
  exact place_val_mul (place_val_mul h1 (place_val_pow h2 _)) (place_val_inv h3 hl)

section K
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem val_pow_div_over_bad_point (hM2 : M2) {D E : HDiv Ω F} (hDon : M.IsSupportedOverGoodPoints D) (hEon : M.IsSupportedOverGoodPoints E) {h : F}
    (hh : IsPrincipalDivisorOf h E) (huF : ∀ V : HPlace Ω F, ∃ t, IsUnif V t) (N : ℕ) (hN : 0 < N) (c : Fin M.n → Ω)
    (hc : ∀ i, (M.V i).valuation (algebraMap Ω F (c i ^ N) * h) = 1) {a : F} (ha : a ∈ LSp D)
    (hA : ∀ i, algebraMap Ω F (c i) * a ∈ M.V i) {w : M.SpecialFibrePlace} (hw : ¬ M.Gd w) :
    ∃ c0 : κ, (∀ w', M.SameChartValues w w' → Val w'.2 (M.red w'.1 (algebraMap Ω F (c w'.1) * a) *
      M.red w'.1 (algebraMap Ω F (c w'.1) * a) ^ (N - 1) *
        (M.red w'.1 (algebraMap Ω F (c w'.1 ^ N) * h))⁻¹) c0) ∧
      ∀ Q, M.PlaceReducesTo₂ Q w → ∃ c' : b.O, Val Q (a ^ N * h⁻¹) c'.1 ∧ b.r c' = c0 := by
  have hM := hM2 l Ω κ F b M
  have hc0 : ∀ j, c j ≠ 0 := by
    intro j h0; have := hc j; rw [h0, zero_pow hN.ne', map_zero, zero_mul, map_zero] at this
    exact zero_ne_one this
  have hh0 : h ≠ 0 := hh.1
  set x := a ^ N * h⁻¹ with hx
  have hxe : ∀ j, x = (algebraMap Ω F (c j) * a) * (algebraMap Ω F (c j) * a) ^ (N - 1) *
      (algebraMap Ω F (c j ^ N) * h)⁻¹ := by
    intro j
    have hcF : algebraMap Ω F (c j) ≠ 0 := (_root_.map_ne_zero _).2 (hc0 j)
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [hx, map_pow, Nat.add_sub_cancel, mul_pow, pow_succ, pow_succ]
    field_simp
  have hinvV : ∀ j, (algebraMap Ω F (c j ^ N) * h)⁻¹ ∈ M.V j := fun j => by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hc j, inv_one]
  have hxV : ∀ j, x ∈ M.V j := fun j => by
    rw [hxe j]; exact mul_mem (mul_mem (hA j) (pow_mem (hA j) _)) (hinvV j)
  have hred : ∀ j, M.red j x = M.red j (algebraMap Ω F (c j) * a) *
      M.red j (algebraMap Ω F (c j) * a) ^ (N - 1) * (M.red j (algebraMap Ω F (c j ^ N) * h))⁻¹ := by
    intro j
    rw [hxe j, LtL_red_mul M (mul_mem (hA j) (pow_mem (hA j) _)) (hinvV j),
      LtL_red_mul M (hA j) (pow_mem (hA j) _), LtL_red_pow M (hA j), red_inv_of_valuation_eq_one M (hc j)]
  have hQ1 : ∀ Q, M.PlaceReducesTo₂ Q w → x ∈ Q.1 := by
    intro Q hQ
    obtain ⟨h1, h2⟩ := mem_and_inv_mem_of_over_bad M hM2 hDon hEon hh huF ha hw hQ
    exact mul_mem (pow_mem h1 _) h2
  obtain ⟨c1, hc1, hc2⟩ := (hM.2.2 w).2.2 x hQ1 (fun w' _ => hxV w'.1)
  exact ⟨c1, fun w' hs => by rw [← hred]; exact hc1 w' hs, hc2⟩
end K
end PadicSections.G.LocalCurveModels
