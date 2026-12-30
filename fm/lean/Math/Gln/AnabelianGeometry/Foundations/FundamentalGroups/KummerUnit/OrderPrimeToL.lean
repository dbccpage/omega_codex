import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.LocalDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.TrivialResidueAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.KummerReduction

noncomputable section

namespace PadicSections
namespace G

open B

theorem orderCoprimeOfStabilizerMovesRoot_val_one {F : Type} [Field F] (U : ValuationSubring F) {x : F} (hx0 : x ≠ 0)
    (hx : x ∈ U) (hx' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  have h1 := (U.valuation_le_one_iff x).2 hx
  have h2 := (U.valuation_le_one_iff _).2 hx'
  rw [map_inv₀] at h2
  have h0 : U.valuation x ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hx0
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have : 1 < (U.valuation x)⁻¹ := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h0, hlt⟩
  exact absurd h2 (not_le.2 this)

theorem orderCoprimeOfStabilizerMovesRoot_core {F : Type} [Field F] (U : ValuationSubring F) {l : ℕ} (hl0 : l ≠ 0)
    (hlu : U.valuation (l : F) = 1) {y s gy : F} (hs0 : s ≠ 0) (hy0 : y ≠ 0)
    (hu : U.valuation ((y / s) ^ l) = 1) (hζl : (gy / y) ^ l = 1)
    (hres : U.valuation (gy / s - y / s) < 1) : gy = y := by
  have hvy : U.valuation (y / s) = 1 := by
    apply glGeoA6_pow_eq_one hl0
    rw [← map_pow, hu]
  have he : gy / s - y / s = (gy / y - 1) * (y / s) := by
    field_simp
  rw [he, map_mul, hvy, mul_one] at hres
  have hz := glGeoA4_root U hl0 hlu hζl hres
  rw [div_eq_one_iff_eq hy0] at hz
  exact hz

theorem orderCoprimeOfStabilizerMovesRoot_l {p l : ℕ} {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (hch : CharP k p)
    (W : fullTowerPlace k L A l) : W.1.valuation ((l : ℕ) : maximalProLExtension k L A l) = 1 := by
  have hc0 : ((l : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    intro hdv
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 hdv).symm
  have he : ((l : ℕ) : maximalProLExtension k L A l) = proLTowerConstant k L A l ((l : ℕ) : k) := by simp [proLTowerConstant]
  have hinv : (proLTowerConstant k L A l ((l : ℕ) : k))⁻¹ = proLTowerConstant k L A l (((l : ℕ) : k))⁻¹ := by
    show (algebraMap L _ (algebraMap k L _))⁻¹ = algebraMap L _ (algebraMap k L _⁻¹)
    rw [map_inv₀, map_inv₀]
  rw [he]
  apply orderCoprimeOfStabilizerMovesRoot_val_one W.1 ((map_ne_zero _).2 ((map_ne_zero _).2 hc0)) (W.2.2 ((l : ℕ) : k))
  rw [hinv]; exact W.2.2 _

theorem orderCoprimeOfStabilizerMovesRoot_holds : OrderCoprimeOfStabilizerMovesRoot := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs H _hH W V t f y m hV _ht hf0 hy hfm g hgH hgW hgy
  rintro ⟨n, rfl⟩
  have hfM : (f : maximalProLExtension k L A l) ≠ 0 := fun h => hf0 (by simpa using h)
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hfM; rw [← hy, zero_pow hl.ne_zero]
  have hgf : g (f : maximalProLExtension k L A l) = f := (IntermediateField.mem_fixedField_iff _ _).1 f.2 g hgH
  have hgt : g (t : maximalProLExtension k L A l) = t := (IntermediateField.mem_fixedField_iff _ _).1 t.2 g hgH
  have hvf0 : V.1.valuation f ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact hf0
  have htm0 : t ^ ((l : ℤ) * n) ≠ 0 := by
    intro h0
    apply hvf0
    rw [hfm, ← map_zpow₀, h0, map_zero]
  have hsl : ((t : maximalProLExtension k L A l) ^ n) ^ l = ((t ^ ((l : ℤ) * n) : fixedLayer H) : maximalProLExtension k L A l) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]; rfl
  have hs0 : (t : maximalProLExtension k L A l) ^ n ≠ 0 := by
    intro h0; apply htm0
    have : ((t ^ ((l : ℤ) * n) : fixedLayer H) : maximalProLExtension k L A l) = 0 := by
      rw [← hsl, h0, zero_pow hl.ne_zero]
    exact_mod_cast this
  have hvu : V.1.valuation (f * (t ^ ((l : ℤ) * n))⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, ← hfm, mul_inv_cancel₀ hvf0]
  have huV : f * (t ^ ((l : ℤ) * n))⁻¹ ∈ V.1 := (V.1.valuation_le_one_iff _).1 (le_of_eq hvu)
  have huV' : (f * (t ^ ((l : ℤ) * n))⁻¹)⁻¹ ∈ V.1 :=
    (V.1.valuation_le_one_iff _).1 (le_of_eq (by rw [map_inv₀, hvu, inv_one]))
  have hu0 : f * (t ^ ((l : ℤ) * n))⁻¹ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvu; exact zero_ne_one hvu
  rw [← hV, ValuationSubring.mem_comap] at huV huV'
  have hWu := orderCoprimeOfStabilizerMovesRoot_val_one W.1 ((map_ne_zero _).2 hu0) huV (by rw [← map_inv₀]; exact huV')
  have hyl : (y / (t : maximalProLExtension k L A l) ^ n) ^ l =
      (fixedLayer H).val.toRingHom (f * (t ^ ((l : ℤ) * n))⁻¹) := by
    rw [div_pow, hy, hsl, map_mul, map_inv₀, div_eq_mul_inv]; rfl
  have hζl : (g y / y) ^ l = 1 := by
    rw [div_pow, ← map_pow, hy, hgf, div_self hfM]
  have hgs : g ((t : maximalProLExtension k L A l) ^ n) = (t : maximalProLExtension k L A l) ^ n := by rw [map_zpow₀, hgt]
  have hy_mem : y / (t : maximalProLExtension k L A l) ^ n ∈ W.1 := by
    refine (W.1.valuation_le_one_iff _).1 (le_of_eq ?_)
    apply glGeoA6_pow_eq_one hl.ne_zero
    rw [← map_pow, hyl, hWu]
  have hr := stabilizerTrivialOnResidue_holds p l k L A hp hl hlp hs g W hgW _ hy_mem
  rw [map_div₀, hgs] at hr
  exact hgy (orderCoprimeOfStabilizerMovesRoot_core W.1 hl.ne_zero (orderCoprimeOfStabilizerMovesRoot_l hp hl hlp hs.2.1 W) hs0 hy0
    (by rw [hyl, hWu]) hζl hr)

end G
end PadicSections

end
