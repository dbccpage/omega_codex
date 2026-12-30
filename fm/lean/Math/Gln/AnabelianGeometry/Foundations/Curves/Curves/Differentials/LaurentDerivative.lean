import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.FormsResiduesStatements

namespace PadicSections
namespace V

open B

section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem laurentSeries_X_zpow_eq_single (m : ℤ) : (LaurentSeriesX : LaurentSeries k) ^ m = HahnSeries.single m 1 := by
  have hn : ∀ n : ℕ, (LaurentSeriesX : LaurentSeries k) ^ n = HahnSeries.single (n : ℤ) 1 := by
    intro n
    unfold LaurentSeriesX
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hn]
  · rw [zpow_neg, zpow_natCast, hn]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl

theorem laurentResidueMulDeriv_single₃ (m : ℤ) (b : LaurentSeries k) :
    LaurentResidueMulDeriv (HahnSeries.single m 1) b = ((-m : ℤ) : k) * b.coeff (-m) := by
  unfold LaurentResidueMulDeriv
  rw [finsum_eq_single _ (-m)]
  · rw [neg_neg, HahnSeries.coeff_single_same, mul_one]
  · intro n hn
    rw [HahnSeries.coeff_single_of_ne (by omega), mul_zero]

theorem laurentResidueMulDeriv_X₃ (a : LaurentSeries k) : LaurentResidueMulDeriv a LaurentSeriesX = a.coeff (-1) := by
  unfold LaurentResidueMulDeriv LaurentSeriesX
  rw [finsum_eq_single _ 1]
  · rw [HahnSeries.coeff_single_same]; simp
  · intro n hn
    rw [HahnSeries.coeff_single_of_ne hn, mul_zero, zero_mul]

theorem laurentSeries_coeff_single_mul (m j : ℤ) (g : LaurentSeries k) :
    (HahnSeries.single m 1 * g).coeff j = g.coeff (j - m) := by
  have := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := g) (a := j - m) (b := m)
  rw [sub_add_cancel, one_mul] at this
  exact this

end

end V
end PadicSections

namespace PadicSections
namespace V

open B

section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem differential_eq_smul_laurentDerivative (hΩ : Module.finrank F (KaehlerDifferential k F) = 1) {V : HPlace k F}
    {r : KaehlerDifferential k F →ₗ[k] k} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hE : IsLaurentExpansionAt V t φ)
    (hr : ∀ f h : F, r (f • KaehlerDifferential.D k F h) = LaurentResidueMulDeriv (φ f) (φ h)) :
    KaehlerDifferential.D k F t ≠ 0 ∧ ∀ h : F, ∃ u : F,
      KaehlerDifferential.D k F h = u • KaehlerDifferential.D k F t ∧
      ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ h).coeff (n + 1) := by
  obtain ⟨-, hφt, -⟩ := hE
  have hφz : ∀ m : ℤ, φ (t ^ m) = HahnSeries.single m 1 := by
    intro m; rw [map_zpow₀, hφt, laurentSeries_X_zpow_eq_single]
  have hdt : KaehlerDifferential.D k F t ≠ 0 := by
    intro h0
    have h1 := hr (t ^ (-1 : ℤ)) t
    rw [h0, smul_zero, map_zero, hφz, hφt, laurentResidueMulDeriv_X₃, HahnSeries.coeff_single_same] at h1
    exact one_ne_zero h1.symm
  refine ⟨hdt, fun h => ?_⟩
  obtain ⟨u, hu⟩ := (finrank_eq_one_iff_of_nonzero' _ hdt).1 hΩ (KaehlerDifferential.D k F h)
  refine ⟨u, hu.symm, fun n => ?_⟩
  have h1 := hr (t ^ (-1 - n)) h
  rw [← hu, smul_smul, hφz, laurentResidueMulDeriv_single₃] at h1
  have h2 := hr (t ^ (-1 - n) * u) t
  rw [h1, map_mul, hφz, hφt, laurentResidueMulDeriv_X₃, laurentSeries_coeff_single_mul] at h2
  have e1 : (-1 : ℤ) - (-1 - n) = n := by ring
  have e2 : -(-1 - n) = n + 1 := by ring
  rw [e1, e2] at h2
  exact h2.symm

end

end V
end PadicSections

namespace PadicSections
namespace V

open B

section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem laurentSeries_coeff_mul_single (m j : ℤ) (g : LaurentSeries k) :
    (g * HahnSeries.single m 1).coeff j = g.coeff (j - m) := by
  have := HahnSeries.coeff_mul_single_add (r := (1 : k)) (x := g) (a := j - m) (b := m)
  rw [sub_add_cancel, mul_one] at this
  exact this

theorem valuation_le_zpow_iff_coeff_eq_zero₃ {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hE : IsLaurentExpansionAt V t φ) (f : F) (n : ℤ) :
    V.1.valuation f ≤ V.1.valuation t ^ n ↔ ∀ i : ℤ, i < n → (φ f).coeff i = 0 := by
  obtain ⟨ht, hφt, hreg⟩ := hE
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have ht0' : t ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  have hpos : 0 < V.1.valuation t ^ n := zpow_pos (zero_lt_iff.2 ht0) n
  have e1 : V.1.valuation f ≤ V.1.valuation t ^ n ↔ V.1.valuation (f * t ^ (-n)) ≤ 1 := by
    rw [map_mul, map_zpow₀, zpow_neg, mul_inv_le_iff₀ hpos, one_mul]
  rw [e1, hreg, map_mul, map_zpow₀, hφt, laurentSeries_X_zpow_eq_single]
  constructor
  · intro h i hi
    have := h (i - n) (by omega)
    rw [laurentSeries_coeff_mul_single] at this
    rw [← this]; congr 1; ring
  · intro h i hi
    rw [laurentSeries_coeff_mul_single]
    exact h _ (by omega)

theorem valuation_derivative_le_one₂ {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hE : IsLaurentExpansionAt V t φ) {h u : F}
    (hu : ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ h).coeff (n + 1))
    (hh : V.1.valuation h ≤ 1) : V.1.valuation u ≤ 1 := by
  rw [hE.2.2] at hh ⊢
  intro n hn
  rw [hu n]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h1 | h1
  · rw [hh _ h1, mul_zero]
  · rw [h1, Int.cast_zero, zero_mul]

theorem valuation_derivative_uniformizer_eq_one₂ {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hE : IsLaurentExpansionAt V t φ) {t' u : F} (ht' : IsUnif V t')
    (hu : ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ t').coeff (n + 1)) :
    V.1.valuation u = 1 := by
  have ht := hE.1
  have hreg' : V.1.valuation t' ≤ 1 := ht'.1.le
  have h1 := valuation_derivative_le_one₂ hE hu hreg'
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have h2 : V.1.valuation u ≤ V.1.valuation t ^ (1 : ℤ) := by
    rw [zpow_one]; exact ht.2 u hlt
  have h3 := (valuation_le_zpow_iff_coeff_eq_zero₃ hE u 1).1 h2 0 (by norm_num)
  rw [hu 0] at h3
  simp only [zero_add, Int.cast_one, one_mul] at h3
  have h4 : V.1.valuation t' ≤ V.1.valuation t ^ (1 : ℤ) := by
    rw [zpow_one]; exact ht.2 t' ht'.1
  have h5 := (valuation_le_zpow_iff_coeff_eq_zero₃ hE t' 1).1 h4
  have h6 : V.1.valuation t' ≤ V.1.valuation t ^ (2 : ℤ) := by
    refine (valuation_le_zpow_iff_coeff_eq_zero₃ hE t' 2).2 fun i hi => ?_
    rcases lt_or_eq_of_le (show i ≤ 1 by omega) with h7 | h7
    · exact h5 i h7
    · rw [h7]; exact h3
  have h8 : V.1.valuation t ≤ V.1.valuation t' := ht'.2 t ht.1
  have ht0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  have h9 : V.1.valuation t ^ (2 : ℤ) < V.1.valuation t := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, pow_two]
    exact mul_lt_of_lt_one_left ht0 ht.1
  exact absurd (h8.trans h6) (not_le.2 h9)

end

end V
end PadicSections
