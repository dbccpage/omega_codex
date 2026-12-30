import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.ValueComparison
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem mem_closureConstantField_of_pow_eq_one {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] {n : ℕ} (hn : 1 ≤ n)
    {ζ : Cl K} (h : ζ ^ n = 1) : ζ ∈ ClosureConstantField (K := K) p := by
  have := Fact.mk hp
  letI := ZMod.algebra (Cl K) p
  have hi : IsIntegral (ZMod p) ζ :=
    IsIntegral.of_pow (n := n) (by omega) (by rw [h]; exact isIntegral_one)
  exact Subfield.subset_closure ((mem_kSet_iff_isAlgebraic hp ζ).2 hi.isAlgebraic)

theorem inertia_fixes_root_of_divisor_divisible (p : ℕ) (hp : p.Prime) [CharP (Cl K) p] (L : Subfield (Cl K))
    (hL : ClosureConstantField (K := K) p ≤ L) [Algebra.IsAlgebraic L (Cl K)]
    (hF : letI := SubfieldInclusionAlgebra hL; B.IsFunField (ClosureConstantField (K := K) p) L)
    {n : ℕ} (hn : 1 ≤ n) (f : L) (hf : f ≠ 0) (α : Cl K) (hα : α ^ n = (f : Cl K))
    (D : letI := SubfieldInclusionAlgebra hL; B.HDiv (ClosureConstantField (K := K) p) L)
    (hD : letI := SubfieldInclusionAlgebra hL; B.IsDivOf (ClosureConstantField (K := K) p) L f (n • D))
    (w : ValuationSubring (Cl K)) (hw : w ≠ ⊤) (g : GK K) (hg : g ∈ GeometricGroupOfSubfield L)
    (hi : InertAt g w) : g α = α := by
  letI := SubfieldInclusionAlgebra hL
  set V := PlaceBelowValuation p hp L hL w hw with hVdef
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
  have ht0 : t ≠ 0 := isUnif_ne_zero₃ V ht
  have hO : w.comap (algebraMap L (Cl K)) = V.1 := rfl
  have htz : t ^ ((n : ℤ) * D V) ≠ 0 := zpow_ne_zero _ ht0
  have hfv : V.1.valuation f = V.1.valuation (t ^ ((n : ℤ) * D V)) := by
    rw [hD V t ht, Finsupp.smul_apply, nsmul_eq_mul, map_zpow₀]
  have hu : V.1.valuation (f / t ^ ((n : ℤ) * D V)) = 1 := by
    rw [map_div₀, hfv, div_self]; exact (Valuation.ne_zero_iff _).2 htz
  have huw : w.valuation (algebraMap L (Cl K) (f / t ^ ((n : ℤ) * D V))) = 1 :=
    (valuation_algebraMap_eq_one_iff_of_comap_eq hO _).2 hu
  have hα' : α ^ n = algebraMap L (Cl K) f := hα
  have hfA : algebraMap L (Cl K) f ≠ 0 := (map_ne_zero_iff _ (algebraMap L (Cl K)).injective).2 hf
  have hα0 : α ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hα'; exact hfA hα'.symm
  have hT0 : algebraMap L (Cl K) t ≠ 0 := (map_ne_zero_iff _ (algebraMap L (Cl K)).injective).2 ht0
  have hgT : g (algebraMap L (Cl K) t) = algebraMap L (Cl K) t := hg _ t.2
  have hgf : g (algebraMap L (Cl K) f) = algebraMap L (Cl K) f := hg _ f.2
  set γ : Cl K := α / algebraMap L (Cl K) t ^ D V with hγ
  have hγn : γ ^ n = algebraMap L (Cl K) (f / t ^ ((n : ℤ) * D V)) := by
    rw [hγ, div_pow, map_div₀, map_zpow₀, hα', ← zpow_natCast, ← zpow_mul, mul_comm]
  have hγ0 : γ ≠ 0 := div_ne_zero hα0 (zpow_ne_zero _ hT0)
  have hγv : w.valuation γ = 1 := by
    apply valuation_eq_one_of_pow_eq_one₆ γ hγ0 n hn
    rw [← map_pow, hγn, huw]
  have hγm : γ ∈ w := (w.valuation_le_one_iff γ).1 hγv.le
  have hgα : (g α) ^ n = α ^ n := by rw [← map_pow, hα', hgf]
  have hζn : (g α / α) ^ n = 1 := by rw [div_pow, hgα, div_self (pow_ne_zero _ hα0)]
  have hgγ : g γ = (g α / α) * γ := by
    rw [hγ, map_div₀, map_zpow₀, hgT]
    field_simp
  have hlt := hi.2 γ hγm
  rw [hgγ, ← sub_one_mul, map_mul, hγv, mul_one] at hlt
  by_contra hne
  have hz1 : g α / α - 1 ≠ 0 := by
    intro h
    apply hne
    have := sub_eq_zero.1 h
    rw [div_eq_one_iff_eq hα0] at this
    exact this
  have hmem : g α / α - 1 ∈ ClosureConstantField (K := K) p :=
    sub_mem (mem_closureConstantField_of_pow_eq_one hp hn hζn) (one_mem _)
  rw [valuation_eq_one_of_mem_closureConstantField hp w hmem hz1] at hlt
  exact lt_irrefl _ hlt

end G
end PadicSections

end
