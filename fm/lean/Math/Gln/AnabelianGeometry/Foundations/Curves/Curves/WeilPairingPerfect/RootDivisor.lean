import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.FreeActionLemmas

namespace PadicSections
namespace K

open B V

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] {l : ℕ} {f : F}

theorem ClPerfDivY_ord (c : ClPerf_Cov k F F' l f) (P' : HPlace k F') (a : F) (t : F) (m : ℤ)
    (ht : IsUnif (c.res P') t) (ha : (c.res P').1.valuation a = (c.res P').1.valuation t ^ m) :
    P'.1.valuation (algebraMap F F' a) = P'.1.valuation (algebraMap F F' t) ^ m := by
  have ht0 := Voc_unif_ne_zero _ ht
  have htne : t ≠ 0 := by rintro rfl; simp at ht0
  have hu : (c.res P').1.valuation (a / t ^ m) = 1 := by
    rw [map_div₀, map_zpow₀, ha, div_self (zpow_ne_zero _ ht0)]
  have h1 := ClPerfFree_one c P' _ hu
  have ht0' : P'.1.valuation (algebraMap F F' t) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]; exact htne
  simp only [map_div₀, map_zpow₀] at h1
  rw [div_eq_one_iff_eq (zpow_ne_zero _ ht0')] at h1
  exact h1

theorem kummerRootDivisorEqPullback_holds : KummerRootDivisorEqPullback := by
  intro k F F' _ _ _ _ _ _ _ _ l f D c hstd
  obtain ⟨hF, hF', hl, -, hf0, hfD⟩ := hstd
  have hB := CBaseT_base k F hF
  have hB' := CBaseT_base k F' hF'
  obtain ⟨E, hE⟩ := hB'.2.2.1 c.y (ClPerfFree_y0 c hl hf0)
  refine ⟨E, hE, fun P' => ?_⟩
  obtain ⟨t, ht⟩ := hB.2.1 (c.res P')
  obtain ⟨t', ht'⟩ := hB'.2.1 P'
  have hram := (c.hres P').2 t t' ht ht'
  rw [pow_one] at hram
  have h2 := ClPerfDivY_ord c P' f t ((l : ℤ) * D (c.res P')) ht (by
    rw [hfD _ t ht, Finsupp.smul_apply, nsmul_eq_mul])
  have h1 : P'.1.valuation c.y ^ l = P'.1.valuation (algebraMap F F' f) := by
    rw [← map_pow, c.hy]
  rw [h2, hram, hE P' t' ht', ← zpow_natCast, ← zpow_mul] at h1
  have hv0 := Voc_unif_ne_zero _ ht'
  have hv1 : P'.1.valuation t' ≠ 1 := ne_of_lt ht'.1
  have h3 : P'.1.valuation t' ^ (E P' * l - l * D (c.res P')) = 1 := by
    rw [zpow_sub₀ hv0, h1, div_self (zpow_ne_zero _ hv0)]
  rw [zpow_eq_one_iff_right₀ zero_le hv1] at h3
  have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have h4 : (E P' - D (c.res P')) * l = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · linarith
  · exact absurd h5 hl0

end K
end PadicSections
