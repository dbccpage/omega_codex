import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.PoleOrders
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.SimplePoleResidue

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {Δ : CoordinateDerivation₂ C}
variable (p : ℕ) [hp : Fact p.Prime] [CharP C.F p]
variable (hA : ∀ f : C.F, Δ.dr f = 0 ↔ ∃ e : C.F, f = e ^ p)
variable (hB : ∀ τ : C.F, Δ.dr τ ≠ 0 → ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ))

include hA hB in
theorem exists_iterate_cartier_simple_pole {V : C.CurvePlace₂} {τ : C.F} (hτ : B.IsUnif V τ) (hdr : Δ.dr τ ≠ 0)
    (hdisc : ∀ f : C.F, f ≠ 0 → ∃ m : ℤ, V.1.valuation f = V.1.valuation τ ^ m) (n : ℕ) :
    ∀ h : C.F, V.1.valuation (h / Δ.dr τ) ≤ V.1.valuation τ ^ (-(n : ℤ)) →
      ∃ e : ℕ, V.1.valuation ((Δ.CartierOperator p)^[e] h / Δ.dr τ) ≤ V.1.valuation τ ^ (-(1 : ℤ)) := by
  have g0 := valuation_unif_pos hτ
  have g1 := hτ.1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h hh
    by_cases hn : n ≤ 1
    · refine ⟨0, hh.trans ?_⟩
      rw [zpow_le_zpow_iff_right_of_lt_one₀ g0 g1]; omega
    have hp2 := hp.out.two_le
    set d := (n + p - 1) / p with hd
    have h1 : n + p - 1 < d * p + p := Nat.lt_div_mul_add hp.out.pos
    have h2 : d * p ≤ n + p - 1 := Nat.div_mul_le_self _ _
    have hnd : n ≤ p * d := by
      have : n + p - 1 < p * d + p := by rw [mul_comm]; exact h1
      generalize p * d = X at this ⊢; omega
    have hdn : d < n := by
      by_contra hc
      push Not at hc
      have h3 : n * p ≤ d * p := Nat.mul_le_mul_right p hc
      have h4 : n * p + 1 ≤ n + p := by
        have := le_trans h3 h2
        generalize n * p = X at this ⊢; omega
      have h5 : 2 ≤ n := by omega
      nlinarith [Nat.mul_le_mul h5 hp2]
    obtain ⟨b, hb, -⟩ := hB τ hdr (h / Δ.dr τ)
    have hh2 : V.1.valuation (∑ i, b i ^ p * τ ^ (i : ℕ)) ≤ V.1.valuation τ ^ (-((p : ℤ) * d + 0)) := by
      rw [← hb]; refine hh.trans ?_
      rw [zpow_le_zpow_iff_right_of_lt_one₀ g0 g1]
      have : (n : ℤ) ≤ (p : ℤ) * d := by exact_mod_cast hnd
      omega
    have hl := valuation_last_coeff_le p hτ hdisc b d 0 le_rfl zero_le_one hh2
    have hh' : h = (∑ i, b i ^ p * τ ^ (i : ℕ)) * Δ.dr τ := by rw [← hb]; field_simp
    have e1 : Δ.CartierOperator p h / Δ.dr τ = b (LastIndexPrime p) := by
      rw [hh', cartier_sum_pow_mul_deriv Δ p hA hB τ hdr b]; field_simp
    obtain ⟨e, he⟩ := ih d hdn (Δ.CartierOperator p h) (by rw [e1]; simpa using hl)
    exact ⟨e + 1, by rwa [Function.iterate_succ_apply]⟩

include hA hB in
theorem residue_eq_residue_iterate_cartier_pow (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {τ : C.F} (hτ : B.IsUnif V τ) (hdr : Δ.dr τ ≠ 0)
    (e : ℕ) : ∀ h : C.F, C.cf V τ 1 (h / Δ.dr τ) = C.cf V τ 1 ((Δ.CartierOperator p)^[e] h / Δ.dr τ) ^ (p ^ e) := by
  induction e with
  | zero => intro h; simp
  | succ e ih =>
    intro h
    rw [← residue_cartier_pow_eq_residue p hA hB hc hτ hdr h, ih (Δ.CartierOperator p h), Function.iterate_succ_apply, ← pow_mul,
      pow_succ, mul_comm]

end PadicSections.G.Mv
