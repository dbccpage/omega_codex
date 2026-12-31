import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.SeparatingJets
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.SecondUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisDifferentials
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PolynomialVanishing

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem uniformizer_ne_zero₃ {k F : Type} [Field k] [Field F] [Algebra k F] (z : HPlace k F) {τ : F}
    (hu : IsUnif z τ) : τ ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ z.1 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact z.2.2 (eq_top_iff.2 fun x _ => h x)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ z.1.zero_mem)
  have h1 : z.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]
    have : 1 < z.1.valuation a := by
      rw [← not_le, z.1.valuation_le_one_iff]; exact ha
    exact inv_lt_one_of_one_lt₀ this
  have h2 := hu.2 _ h1
  rw [map_zero, le_zero_iff, map_eq_zero] at h2
  exact ha0 (inv_eq_zero.1 h2)

theorem place_valuation_algebraMap_eq_one₈ {k F : Type} [Field k] [Field F] [Algebra k F] (z : HPlace k F) (c : k)
    (hc : c ≠ 0) : z.1.valuation (algebraMap k F c) = 1 := by
  have h1 := (z.1.valuation_le_one_iff _).2 (z.2.1 c)
  have h2 := (z.1.valuation_le_one_iff _).2 (z.2.1 c⁻¹)
  have h3 : z.1.valuation (algebraMap k F c) * z.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = _ := h3.symm
    _ ≤ z.1.valuation (algebraMap k F c) * 1 := by gcongr
    _ = _ := mul_one _

theorem separatingJetCriterion_holds : SeparatingJetCriterion := by
  intro hpb k F _ _ _ _ p _ _ hp2 hF t z c hz1 hdt hunif f u hu hreg
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  set v := z.1.valuation with hv
  set τ := t - algebraMap k F c with hτdef
  have hτ1 : v τ < 1 := hunif.1
  have hτ : ∀ a : F, v a < 1 → v a ≤ v τ := hunif.2
  have hτ0 : τ ≠ 0 := uniformizer_ne_zero₃ z hunif
  have hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1 := fun c hc => place_valuation_algebraMap_eq_one₈ z c hc
  have hk1 : ∀ c : k, v (algebraMap k F c) ≤ 1 := fun c =>
    (z.1.valuation_le_one_iff _).2 (z.2.1 c)
  have ht : t = τ + algebraMap k F c := by rw [hτdef, sub_add_cancel]
  have hvt : v t ≤ 1 := by
    rw [ht]; exact (v.map_add _ _).trans (max_le hτ1.le (hk1 c))
  have hdτ : dd (k := k) τ = dd (k := k) t := kaehlerD_sub_algebraMap t c
  set g := ∑ s : Fin p, ((s : ℕ) : F) * u s ^ p * t ^ ((s : ℕ) - 1) with hg
  have hdf : dd (k := k) f = g • dd (k := k) t := by
    rw [hu]; exact kaehlerD_pBasis_sum p t u
  constructor
  · intro hord
    obtain ⟨h, hh, hvh⟩ := hord τ hunif
    rw [hdf, hdτ] at hh
    have hgh : g = h := smul_left_injective F hdt hh
    rw [← hgh, zpow_natCast] at hvh
    choose a ha using fun s => exists_valuation_sub_const_lt_one z hz1 (u s) (hreg s)
    set S0 := ∑ s : Fin p, algebraMap k F ((s : ℕ) * a s ^ p) *
      (τ + algebraMap k F c) ^ ((s : ℕ) - 1) with hS0
    have hdiff : g - S0 =
        ∑ s : Fin p, ((s : ℕ) : F) * (u s - algebraMap k F (a s)) ^ p * t ^ ((s : ℕ) - 1) := by
      rw [hg, hS0, ← ht, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sub_pow_char, map_mul, map_pow, map_natCast]
      ring
    have hb : v (g - S0) ≤ v τ ^ p := by
      rw [hdiff]
      refine v.map_sum_le fun s _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow]
      calc v ((s : ℕ) : F) * v (u s - algebraMap k F (a s)) ^ p * v t ^ ((s : ℕ) - 1)
          ≤ 1 * v τ ^ p * 1 := by
            gcongr
            · exact valuation_natCast_le_one₃ v _
            · exact hτ _ (ha s)
            · exact pow_le_one₀ zero_le hvt
        _ = v τ ^ p := by rw [one_mul, mul_one]
    have hg0 : v S0 ≤ v τ ^ p := by
      have h5 := v.map_sub g (g - S0)
      rw [sub_sub_cancel] at h5
      exact h5.trans (max_le hvh hb)
    have hzero := coeff_eq_zero_of_valuation_le_uniformizer_pow v hτ1 hτ0 hk p hp c a hg0
    intro s hs
    have h6 := ha s
    rw [hzero s hs, map_zero, sub_zero] at h6
    exact h6
  · intro hzero π hπ
    have hvg : v g ≤ v τ ^ p := by
      refine v.map_sum_le fun s _ => ?_
      by_cases hs : (s : ℕ) = 0
      · simp [hs]
      rw [map_mul, map_mul, map_pow, map_pow]
      calc v ((s : ℕ) : F) * v (u s) ^ p * v t ^ ((s : ℕ) - 1) ≤ 1 * v τ ^ p * 1 := by
            gcongr
            · exact valuation_natCast_le_one₃ v _
            · exact hτ _ (hzero s hs)
            · exact pow_le_one₀ zero_le hvt
        _ = v τ ^ p := by rw [one_mul, mul_one]
    have hvπ : v π = v τ := le_antisymm (hτ _ hπ.1) (hπ.2 _ hτ1)
    have hdτ0 : dd (k := k) τ ≠ 0 := hdτ ▸ hdt
    obtain ⟨b, hb, -⟩ := hpb k F p hF τ hdτ0 π
    have hb' : v (∑ s, b s ^ p * τ ^ (s : ℕ)) = v τ := by rw [← hb]; exact hvπ
    obtain ⟨hbr, hb1⟩ := pBasis_coords_uniformizer_regular_and_unit v hτ1 hτ0 hτ p hp b hb'
    set w := ∑ s : Fin p, ((s : ℕ) : F) * b s ^ p * τ ^ ((s : ℕ) - 1) with hw
    have hvw : v w = 1 := valuation_derivative_uniformizer_eq_one v hτ1 hτ0 p hp b hbr hb1
    have hw0 : w ≠ 0 := by
      intro h0; rw [h0, map_zero] at hvw; exact zero_ne_one hvw
    have hdπ : dd (k := k) π = w • dd (k := k) τ := by
      rw [hb]; exact kaehlerD_pBasis_sum p τ b
    refine ⟨g * w⁻¹, ?_, ?_⟩
    · rw [hdπ, smul_smul, inv_mul_cancel_right₀ hw0, hdf, hdτ]
    · rw [map_mul, map_inv₀, hvw, inv_one, mul_one, zpow_natCast, hvπ]; exact hvg

end G
end PadicSections
