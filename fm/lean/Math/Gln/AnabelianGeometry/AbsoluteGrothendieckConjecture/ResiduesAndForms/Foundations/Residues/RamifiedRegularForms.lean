import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RationalPointResidues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.IntegralForms

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem derivation_polynomial_of_extendsRatFuncDeriv {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D) (q : k[X]) :
    D (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q)) =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (derivative q)) := by
  rw [hD, ratDeriv_algebraMap_thm]

theorem place_valuation_natCast_eq_one (V : Place k F) {n : ℕ} (hn : n ≠ 0) : V.1.valuation (n : F) = 1 := by
  have h : (n : F) = algebraMap k F (n : k) := by simp
  rw [h]
  exact places_val_const V (Nat.cast_ne_zero.2 hn)

theorem val_der_le {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D) (V : Place k F) {p : k[X]}
    (hp : p.Monic) (hirr : Irreducible p) (hV : LiesOver V p) {t : F} (ht : IsUnif V t) {e : ℕ}
    (he : V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) =
      V.1.valuation t ^ e)
    (hDt : D t ≠ 0) (hder : ∀ z ∈ V.1, D z / D t ∈ V.1) :
    V.1.valuation (D t) * V.1.valuation t ^ (e - 1) ≤ 1 := by
  set P := algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) with hPdef
  obtain ⟨ht0, ht1, -⟩ := ht
  have hvt0 : V.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hvt : 0 < V.1.valuation t := zero_lt_iff.2 hvt0
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · exfalso
      have hV' : V.1.valuation P < 1 := hV
      rw [he, h0, pow_zero] at hV'
      exact lt_irrefl _ hV'
    · exact h0
  have hI := places_not_infty_of_liesOver V hp hirr hV
  set u := P / t ^ e with hu
  have hte : t ^ e ≠ 0 := pow_ne_zero _ ht0
  have hPu : P = u * t ^ e := by rw [hu, div_mul_cancel₀ _ hte]
  have hvu : V.1.valuation u = 1 := by
    rw [hu, map_div₀, he, map_pow, div_self (pow_ne_zero _ hvt0)]
  have huV : u ∈ V.1 := (V.1.valuation_le_one_iff _).1 (le_of_eq hvu)
  have hdiff : D P = D u * t ^ e + u * ((e : F) * t ^ (e - 1) * D t) := by
    rw [hPu, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  have hkey : D P / D t = (D u / D t) * t ^ e + (e : F) * u * t ^ (e - 1) := by
    rw [hdiff]
    field_simp
  have hw : D u / D t ∈ V.1 := hder u huV
  have h1 : V.1.valuation ((D u / D t) * t ^ e) <
      V.1.valuation ((e : F) * u * t ^ (e - 1)) := by
    rw [map_mul, map_mul, map_mul, place_valuation_natCast_eq_one V (by omega), hvu, one_mul, one_mul,
      map_pow, map_pow]
    calc V.1.valuation (D u / D t) * V.1.valuation t ^ e ≤ V.1.valuation t ^ e :=
          mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 hw)
      _ < V.1.valuation t ^ (e - 1) := pow_lt_pow_right_of_lt_one₀ hvt ht1 (by omega)
  have h2 : V.1.valuation (D P / D t) = V.1.valuation t ^ (e - 1) := by
    rw [hkey, Valuation.map_add_eq_of_lt_right _ h1, map_mul, map_mul,
      place_valuation_natCast_eq_one V (by omega), hvu, one_mul, one_mul, map_pow]
  have hPd : D P ∈ V.1 := by
    rw [hPdef, derivation_polynomial_of_extendsRatFuncDeriv hD]
    exact mem_of_not_liesOverInfty V hI _
  have h3 : V.1.valuation (D P / D t) ≤ (V.1.valuation (D t))⁻¹ := by
    rw [map_div₀, div_eq_mul_inv]
    exact mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 hPd)
  rw [h2] at h3
  have hvD : V.1.valuation (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 hDt
  calc V.1.valuation (D t) * V.1.valuation t ^ (e - 1) ≤
        V.1.valuation (D t) * (V.1.valuation (D t))⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hvD

theorem mul_pow_mem (V : Place k F) {D : Derivation k F F} {f t : F} {e : ℕ}
    (hDt : D t ≠ 0) (hf : f / D t ∈ V.1)
    (hord : V.1.valuation (D t) * V.1.valuation t ^ (e - 1) ≤ 1) : f * t ^ (e - 1) ∈ V.1 := by
  have h : f * t ^ (e - 1) = (f / D t) * (D t * t ^ (e - 1)) := by
    field_simp
  rw [← V.1.valuation_le_one_iff, h, map_mul, map_mul, map_pow]
  exact mul_le_one' ((V.1.valuation_le_one_iff _).2 hf) hord

theorem isRegularAt_mul_pow (hdx : ExtendsRatFuncDeriv (dx k F)) (V : Place k F) {p : k[X]}
    (hp : p.Monic) (hirr : Irreducible p) (hV : LiesOver V p) {e : ℕ}
    (he : ∀ t : F, IsUnif V t →
      V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) =
        V.1.valuation t ^ e)
    (hder : ∀ t : F, IsUnif V t → dx k F t ≠ 0 → ∀ z ∈ V.1, dx k F z / dx k F t ∈ V.1)
    {f : F} (hreg : IsRegularAt V f) : ∃ t : F, IsUnif V t ∧ f * t ^ (e - 1) ∈ V.1 := by
  obtain ⟨t, ht, hDt, hf⟩ := hreg
  exact ⟨t, ht, mul_pow_mem V hDt hf
    (val_der_le hdx V hp hirr hV ht (he t ht) hDt (hder t ht hDt))⟩

theorem derivation_X_of_extendsRatFuncDeriv {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D) :
    D (algebraMap (RatFunc k) F RatFunc.X) = 1 := by
  rw [hD, ← RatFunc.algebraMap_X, ratDeriv_algebraMap_thm, derivative_X, map_one, map_one]

theorem infty_mul_pow_mem {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D) (V : Place k F)
    (hVi : LiesOverInfty V) {t : F} (ht : IsUnif V t) {e : ℕ}
    (he : V.1.valuation (algebraMap (RatFunc k) F RatFunc.X)⁻¹ = V.1.valuation t ^ e)
    (hDt : D t ≠ 0) (hder : ∀ z ∈ V.1, D z / D t ∈ V.1) {f : F} (hf : f / D t ∈ V.1) :
    algebraMap (RatFunc k) F RatFunc.X ^ 2 * f * t ^ (e - 1) ∈ V.1 := by
  set x := algebraMap (RatFunc k) F RatFunc.X with hxdef
  have hvx : 1 < V.1.valuation x := hVi
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvx; exact absurd hvx (not_lt.2 zero_le)
  set s := x⁻¹ with hsdef
  have hs0 : s ≠ 0 := inv_ne_zero hx0
  obtain ⟨ht0, ht1, -⟩ := ht
  have hvt0 : V.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hvt : 0 < V.1.valuation t := zero_lt_iff.2 hvt0
  have hvs : V.1.valuation s = V.1.valuation t ^ e := he
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · exfalso
      have h1 : V.1.valuation s < 1 := by
        rw [hsdef, map_inv₀]; exact inv_lt_one_of_one_lt₀ hvx
      rw [hvs, h0, pow_zero] at h1
      exact lt_irrefl _ h1
    · exact h0
  set u := s / t ^ e with hu
  have hte : t ^ e ≠ 0 := pow_ne_zero _ ht0
  have hsu : s = u * t ^ e := by rw [hu, div_mul_cancel₀ _ hte]
  have hvu : V.1.valuation u = 1 := by
    rw [hu, map_div₀, hvs, map_pow, div_self (pow_ne_zero _ hvt0)]
  have huV : u ∈ V.1 := (V.1.valuation_le_one_iff _).1 (le_of_eq hvu)
  have hDs : D s = -s ^ 2 := by
    rw [hsdef, Derivation.leibniz_inv, derivation_X_of_extendsRatFuncDeriv hD, smul_eq_mul, mul_one]
  have hdiff : D s = D u * t ^ e + u * ((e : F) * t ^ (e - 1) * D t) := by
    conv_lhs => rw [hsu]
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  have hkey : -s ^ 2 / D t = (D u / D t) * t ^ e + (e : F) * u * t ^ (e - 1) := by
    rw [← hDs, hdiff]
    field_simp
  have hw : D u / D t ∈ V.1 := hder u huV
  have h1 : V.1.valuation ((D u / D t) * t ^ e) <
      V.1.valuation ((e : F) * u * t ^ (e - 1)) := by
    rw [map_mul, map_mul, map_mul, place_valuation_natCast_eq_one V (by omega), hvu, one_mul, one_mul,
      map_pow, map_pow]
    calc V.1.valuation (D u / D t) * V.1.valuation t ^ e ≤ V.1.valuation t ^ e :=
          mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 hw)
      _ < V.1.valuation t ^ (e - 1) := pow_lt_pow_right_of_lt_one₀ hvt ht1 (by omega)
  have h2 : V.1.valuation (-s ^ 2 / D t) = V.1.valuation t ^ (e - 1) := by
    rw [hkey, Valuation.map_add_eq_of_lt_right _ h1, map_mul, map_mul,
      place_valuation_natCast_eq_one V (by omega), hvu, one_mul, one_mul, map_pow]
  have hid : x ^ 2 * f * t ^ (e - 1) = (f / D t) * (x ^ 2 * (D t * t ^ (e - 1))) := by
    field_simp
  have hid2 : V.1.valuation (x ^ 2 * (D t * t ^ (e - 1))) = 1 := by
    have hvD : V.1.valuation (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 hDt
    rw [map_div₀, Valuation.map_neg, map_pow, hsdef, map_inv₀] at h2
    rw [map_mul, map_mul, map_pow, map_pow, ← h2]
    have hvx0 : V.1.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
    field_simp
  rw [← V.1.valuation_le_one_iff, hid, map_mul, hid2, mul_one]
  exact (V.1.valuation_le_one_iff _).2 hf

theorem baseRes_trace_eq_zero (hdx : ExtendsRatFuncDeriv (dx k F)) (V : Place k F) {p : k[X]}
    (hp : p.Monic) (hirr : Irreducible p) (hV : LiesOver V p) {e₀ : ℕ}
    (he : ∀ t : F, IsUnif V t →
      V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) =
        V.1.valuation t ^ e₀)
    (hder : ∀ t : F, IsUnif V t → dx k F t ≠ 0 → ∀ z ∈ V.1, dx k F z / dx k F t ∈ V.1)
    (hdisc : ∀ W : Place k F, LiesOver W p → ∃ t : F, IsUnif W t ∧ ∃ e : ℕ,
      W.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) =
        W.1.valuation t ^ e)
    (htr : ∀ g : F, (∀ W : Place k F, LiesOver W p → ∃ t : F, IsUnif W t ∧ ∃ e : ℕ,
      W.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) =
        W.1.valuation t ^ e ∧ g * t ^ (e - 1) ∈ W.1) →
      ¬ p ∣ (Algebra.trace (RatFunc k) F g).denom)
    {f c : F} (hc : IsCut V f c) (hreg : IsRegularAt V f) :
    baseRes V (Algebra.trace (RatFunc k) F (c * f)) = 0 := by
  obtain ⟨⟨h1, -⟩, jumpPattern_of_ne⟩ := hc
  rw [reg_baseRes_of_liesOver V hp hirr hV]
  refine res_eq_zero_of_not_dvd_thm hp hirr _ (htr _ fun W hW => ?_)
  by_cases hWV : W = V
  · subst hWV
    obtain ⟨t, ht, hft⟩ := isRegularAt_mul_pow hdx W hp hirr hW he hder hreg
    refine ⟨t, ht, e₀, he t ht, ?_⟩
    have htV : t ^ (e₀ - 1) ∈ W.1 :=
      pow_mem ((W.1.valuation_le_one_iff _).1 (le_of_lt ht.2.1)) _
    have : c * f * t ^ (e₀ - 1) = (c - 1) * f * t ^ (e₀ - 1) + f * t ^ (e₀ - 1) := by ring
    rw [this]
    exact add_mem (mul_mem h1 htV) hft
  · obtain ⟨t, ht, e, hte⟩ := hdisc W hW
    refine ⟨t, ht, e, hte, ?_⟩
    have htW : t ^ (e - 1) ∈ W.1 :=
      pow_mem ((W.1.valuation_le_one_iff _).1 (le_of_lt ht.2.1)) _
    have hcomap := comap_eq_of_liesOver hp hirr hW hV
    exact mul_mem (jumpPattern_of_ne W hWV hcomap).1 htW

theorem baseRes_trace_eq_zero_infty (hdx : ExtendsRatFuncDeriv (dx k F)) (V : Place k F)
    (hVi : LiesOverInfty V) {e₀ : ℕ}
    (he : ∀ t : F, IsUnif V t →
      V.1.valuation (algebraMap (RatFunc k) F RatFunc.X)⁻¹ = V.1.valuation t ^ e₀)
    (hder : ∀ t : F, IsUnif V t → dx k F t ≠ 0 → ∀ z ∈ V.1, dx k F z / dx k F t ∈ V.1)
    (hdisc : ∀ W : Place k F, LiesOverInfty W → ∃ t : F, IsUnif W t ∧ ∃ e : ℕ,
      W.1.valuation (algebraMap (RatFunc k) F RatFunc.X)⁻¹ = W.1.valuation t ^ e)
    (htr : ∀ g : F, (∀ W : Place k F, LiesOverInfty W → ∃ t : F, IsUnif W t ∧ ∃ e : ℕ,
      W.1.valuation (algebraMap (RatFunc k) F RatFunc.X)⁻¹ = W.1.valuation t ^ e ∧
        algebraMap (RatFunc k) F RatFunc.X ^ 2 * g * t ^ (e - 1) ∈ W.1) →
      (RatFunc.X ^ 2 * Algebra.trace (RatFunc k) F g).num.natDegree ≤
        (RatFunc.X ^ 2 * Algebra.trace (RatFunc k) F g).denom.natDegree)
    {f c : F} (hc : IsCut V f c) (hreg : IsRegularAt V f) :
    baseRes V (Algebra.trace (RatFunc k) F (c * f)) = 0 := by
  obtain ⟨⟨-, h2⟩, jumpPattern_of_ne⟩ := hc
  rw [reg_baseRes_of_infty V hVi]
  refine reg_resInfty_eq_zero _ (htr _ fun W hW => ?_)
  by_cases hWV : W = V
  · subst hWV
    obtain ⟨t, ht, hDt, hf⟩ := hreg
    refine ⟨t, ht, e₀, he t ht, ?_⟩
    have hft := infty_mul_pow_mem hdx W hW ht (he t ht) hDt (hder t ht hDt) hf
    have htV : t ^ (e₀ - 1) ∈ W.1 :=
      pow_mem ((W.1.valuation_le_one_iff _).1 (le_of_lt ht.2.1)) _
    have : algebraMap (RatFunc k) F RatFunc.X ^ 2 * (c * f) * t ^ (e₀ - 1) =
        algebraMap (RatFunc k) F RatFunc.X ^ 2 * ((c - 1) * f) * t ^ (e₀ - 1) +
          algebraMap (RatFunc k) F RatFunc.X ^ 2 * f * t ^ (e₀ - 1) := by ring
    rw [this]
    exact add_mem (mul_mem h2 htV) hft
  · obtain ⟨t, ht, e, hte⟩ := hdisc W hW
    refine ⟨t, ht, e, hte, ?_⟩
    have htW : t ^ (e - 1) ∈ W.1 :=
      pow_mem ((W.1.valuation_le_one_iff _).1 (le_of_lt ht.2.1)) _
    have hcomap := comap_eq_of_liesOverInfty hW hVi
    exact mul_mem (jumpPattern_of_ne W hWV hcomap).2 htW

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
