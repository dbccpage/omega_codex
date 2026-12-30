import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.TameInertiaElement
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Defs

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem prime_pow_dvd_order_of_inertia_fixes_root₂ (p : ℕ) (hp : p.Prime) [CharP (Cl K) p] (L : Subfield (Cl K))
    (hL : ClosureConstantField (K := K) p ≤ L) [Algebra.IsAlgebraic L (Cl K)]
    (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L)
    (hF : letI := SubfieldInclusionAlgebra hL; B.IsFunField (ClosureConstantField (K := K) p) L)
    (V : letI := SubfieldInclusionAlgebra hL; B.HPlace (ClosureConstantField (K := K) p) L) {t : L}
    (ht : letI := SubfieldInclusionAlgebra hL; B.IsUnif V t) {l c : ℕ} (hl : l.Prime)
    (hl0 : ((l ^ c : ℕ) : ClosureConstantField (K := K) p) ≠ 0) (f : L) (hf : f ≠ 0) (m : ℤ)
    (hm : V.1.valuation f = V.1.valuation t ^ m) (β : Cl K)
    (hβ : β ^ (l ^ c) = algebraMap L (Cl K) f)
    (H : ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → w.comap (algebraMap L (Cl K)) = V.1 →
      ∀ g ∈ GeometricGroupOfSubfield L, InertAt g w → g β = β) :
    ((l ^ c : ℕ) : ℤ) ∣ m := by
  letI := SubfieldInclusionAlgebra hL
  have : IsAlgClosed (ClosureConstantField (K := K) p) := isAlgClosed_closureConstantField hp
  have hN : 0 < l ^ c := pow_pos hl.pos c
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (Cl K) t) hN
  obtain ⟨O, g, ζ, hP, hOt, hgeo, hin, hζ, hgy, hfix⟩ :=
    exists_tame_inertia_element_over_place p hp L hL hK hF V ht hl hl0 hy
  have hgβ := H O hOt hP g hgeo hin
  have ht0 : t ≠ 0 := isUnif_ne_zero₃ V ht
  have htm : t ^ m ≠ 0 := zpow_ne_zero _ ht0
  have hu : V.1.valuation (f / t ^ m) = 1 := by
    rw [map_div₀, hm, map_zpow₀, div_self]
    exact zpow_ne_zero _ ((Valuation.ne_zero_iff V.1.valuation).2 ht0)
  have hdeg : V.deg = 1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V
  obtain ⟨b, hb⟩ := exists_const_valuation_sub_lt_one₂ V hdeg (f / t ^ m) hu.le
  have hb0 : b ≠ 0 := by
    rintro rfl; rw [map_zero, sub_zero, hu] at hb; exact lt_irrefl _ hb
  obtain ⟨βb, hβb⟩ := IsAlgClosed.exists_pow_nat_eq b hN
  have hβb0 : βb ≠ 0 := by
    rintro rfl; rw [zero_pow hN.ne'] at hβb; exact hb0 hβb.symm
  have hb0' : algebraMap (ClosureConstantField (K := K) p) L b ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (ClosureConstantField (K := K) p) L).injective).2 hb0
  have hbV := hPlace_valuation_constant_eq_one V hb0
  have hu'V : V.1.valuation (f / t ^ m / algebraMap (ClosureConstantField (K := K) p) L b - 1) < 1 := by
    have e : f / t ^ m / algebraMap (ClosureConstantField (K := K) p) L b - 1 =
        (f / t ^ m - algebraMap (ClosureConstantField (K := K) p) L b) *
          (algebraMap (ClosureConstantField (K := K) p) L b)⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ hb0', div_eq_mul_inv (f / t ^ m)]
    rw [e, map_mul, map_inv₀, hbV, inv_one, mul_one]; exact hb
  have hu'O : O.valuation (algebraMap L (Cl K)
      (f / t ^ m / algebraMap (ClosureConstantField (K := K) p) L b) - 1) < 1 := by
    rw [← map_one (algebraMap L (Cl K)), ← map_sub]; exact (valuation_algebraMap_lt_one_iff_of_comap_eq₃ hP _).2 hu'V
  have hT0 : algebraMap L (Cl K) t ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap L (Cl K)).injective).2 ht0
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow hN.ne'] at hy; exact hT0 hy.symm
  set Bb : Cl K := algebraMap L (Cl K) (algebraMap (ClosureConstantField (K := K) p) L βb) with hBb
  have hB0 : Bb ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap L (Cl K)).injective).2
      ((map_ne_zero_iff _ (algebraMap (ClosureConstantField (K := K) p) L).injective).2 hβb0)
  have hY0 : y ^ m * Bb ≠ 0 := mul_ne_zero (zpow_ne_zero _ hy0) hB0
  have hym : (y ^ m) ^ (l ^ c) = algebraMap L (Cl K) t ^ m := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy]
  have hr : (β / (y ^ m * Bb)) ^ (l ^ c) =
      algebraMap L (Cl K) (f / t ^ m / algebraMap (ClosureConstantField (K := K) p) L b) := by
    rw [div_pow, mul_pow, hβ, hym, hBb, ← map_pow, ← map_pow, hβb, map_div₀, map_div₀,
      map_zpow₀, div_div]
  have hgr := hfix _ _ hr hu'O
  have hgB : g Bb = Bb := hgeo _ (Subtype.property _)
  have hβe : β = (β / (y ^ m * Bb)) * (y ^ m * Bb) := (div_mul_cancel₀ β hY0).symm
  have hgβ' : g β = (ζ : Cl K) ^ m * β := by
    conv_lhs => rw [hβe]
    rw [map_mul, hgr, map_mul, map_zpow₀, hgy, hgB, mul_zpow]
    conv_rhs => rw [hβe]
    ring
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hβ
    exact (map_ne_zero_iff _ (algebraMap L (Cl K)).injective).2 hf hβ.symm
  have hz : (ζ : Cl K) ^ m = 1 := by
    have h2 : (ζ : Cl K) ^ m * β = 1 * β := by rw [← hgβ', hgβ, one_mul]
    exact mul_right_cancel₀ hβ0 h2
  have hζA : IsPrimitiveRoot (ζ : Cl K) (l ^ c) :=
    hζ.map_of_injective (algebraMap (ClosureConstantField (K := K) p) (Cl K)).injective
  exact (hζA.zpow_eq_one_iff_dvd m).1 hz

end G
end PadicSections
