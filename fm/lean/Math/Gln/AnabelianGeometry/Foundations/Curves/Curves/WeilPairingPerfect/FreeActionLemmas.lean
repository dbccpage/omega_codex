import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.PlaceRestriction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace K

open B V

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] {l : ℕ} {f : F}

theorem constantPreservingAut_on_constants (e : F' ≃ₐ[F] F') : ActsOnConstantsBy (ConstantPreservingAut₄ (k := k) e) (RingEquiv.refl k) :=
  fun a => ClPerf_keep e a

theorem ClPerfFree_y0 (c : ClPerf_Cov k F F' l f) (hl : l.Prime) (hf : f ≠ 0) : c.y ≠ 0 := by
  intro h
  have h1 := c.hy
  rw [h, zero_pow hl.ne_zero] at h1
  exact hf ((algebraMap F F').injective (by rw [← h1, map_zero]))

theorem ClPerfFree_root (c : ClPerf_Cov k F F' l f) (hl : l.Prime) (hf : f ≠ 0)
    (σ : F' ≃ₐ[F] F') : ∃ z : k, z ≠ 0 ∧ σ c.y = algebraMap k F' z * c.y := by
  have hy0 := ClPerfFree_y0 c hl hf
  have : NeZero l := ⟨hl.ne_zero⟩
  have hprim : IsPrimitiveRoot (algebraMap k F' c.ζ) l :=
    c.hζ.map_of_injective (algebraMap k F').injective
  have hρ : (σ c.y / c.y) ^ l = 1 := by
    rw [div_pow, ← map_pow, c.hy, AlgEquiv.commutes, div_self]
    rw [← c.hy]; exact pow_ne_zero _ hy0
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hρ
  refine ⟨c.ζ ^ i, pow_ne_zero _ (c.hζ.ne_zero hl.ne_zero), ?_⟩
  rw [map_pow, hi, div_mul_cancel₀ _ hy0]

theorem ClPerfFree_one (c : ClPerf_Cov k F F' l f) (P' : HPlace k F') (a : F)
    (ha : (c.res P').1.valuation a = 1) : P'.1.valuation (algebraMap F F' a) = 1 := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  rcases lt_trichotomy (P'.1.valuation (algebraMap F F' a)) 1 with h | h | h
  · rw [ClPerfRes_lt c] at h; rw [ha] at h; exact absurd h (lt_irrefl _)
  · exact h
  · have h2 : P'.1.valuation (algebraMap F F' a⁻¹) < 1 := by
      rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    rw [ClPerfRes_lt c, map_inv₀, ha, inv_one] at h2
    exact absurd h2 (lt_irrefl _)

theorem value_eq_one_of_pow_eq_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (x : Γ) (n : ℕ) (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with h1 | h1 | h1
  · have := pow_lt_one₀ zero_le h1 hn; rw [h] at this; exact absurd this (lt_irrefl _)
  · exact h1
  · have := one_lt_pow₀ h1 hn; rw [h] at this; exact absurd this (lt_irrefl _)

theorem ClPerfFree_unit (c : ClPerf_Cov k F F' l f) (D : HDiv k F) (hl : l.Prime)
    (hfD : IsDivOf k F f (l • D)) (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (W : HPlace k F') :
    ∃ g : F, g ≠ 0 ∧ W.1.valuation (c.y / algebraMap F F' g) = 1 := by
  obtain ⟨t, ht⟩ := hU (c.res W)
  have ht0 := Voc_unif_ne_zero _ ht
  have htne : t ≠ 0 := by rintro rfl; simp at ht0
  refine ⟨t ^ D (c.res W), zpow_ne_zero _ htne, ?_⟩
  have hu : (c.res W).1.valuation (f / (t ^ D (c.res W)) ^ l) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, hfD _ t ht, Finsupp.smul_apply, nsmul_eq_mul,
      ← zpow_natCast, ← zpow_mul, mul_comm, div_self (zpow_ne_zero _ ht0)]
  have h1 := ClPerfFree_one c W _ hu
  rw [map_div₀, map_pow, ← c.hy, ← div_pow, map_pow] at h1
  exact value_eq_one_of_pow_eq_one _ l hl.ne_zero h1

end K
end PadicSections
