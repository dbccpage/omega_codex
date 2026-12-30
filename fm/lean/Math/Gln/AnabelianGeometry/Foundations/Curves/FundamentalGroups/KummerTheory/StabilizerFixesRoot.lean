import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.UnitModuloMaximalIdeal

noncomputable section

namespace PadicSections
namespace K
namespace StabilizerFixesKummerRoot

open ConstantRootsOfUnity PrincipalUnitRootFixed

theorem stab_fix {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    [IsAlgClosed Om] [CharZero Om] (W : ValuationSubring E) (hW : W ∈ S3Over Om F E)
    (σ : E ≃ₐ[F] E) (hσ : σ ∈ S3Stab F E W) (n : ℕ) (hn : 0 < n) (h : F) (hh : h ≠ 0) (w : E)
    (hw : w ^ n = algebraMap F E h) (b : F) (c : Om) (hb : b ≠ 0) (hc : c ≠ 0)
    (hloc : W.valuation (algebraMap F E (h / b ^ n - algebraMap Om F c)) < 1) : σ w = w := by
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  have hγ0 : γ ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne'] at hγ; exact hc hγ.symm
  set g' : F := algebraMap Om F γ with hg'
  have hg0 : g' ≠ 0 := (map_ne_zero _).2 hγ0
  set B : E := algebraMap F E (b * g') with hB
  have hB0 : B ≠ 0 := (map_ne_zero _).2 (mul_ne_zero hb hg0)
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne', eq_comm, map_eq_zero] at hw; exact hh hw
  set u : E := w / B with hu
  have hσB : σ B = B := σ.commutes _
  set ζ : E := σ w / w with hζ
  have hζn : ζ ^ n = 1 := by
    rw [hζ, div_pow, ← map_pow, hw, σ.commutes, div_self ((map_ne_zero _).2 hh)]
  have hσu : σ u = ζ * u := by
    rw [hu, map_div₀, hσB, hζ]; field_simp
  have hc' : algebraMap Om F c = g' ^ n := by rw [hg', ← map_pow, hγ]
  have hun : u ^ n - 1 = algebraMap F E ((h / b ^ n - algebraMap Om F c) * algebraMap Om F c⁻¹) := by
    have hc0 : algebraMap Om F c ≠ 0 := (map_ne_zero _).2 hc
    rw [hu, div_pow, hw, hB, ← map_pow, ← map_div₀, ← map_one (algebraMap F E), ← map_sub]
    congr 1
    rw [map_inv₀, hc']
    rw [hc'] at hc0
    field_simp
    ring
  have hlt : W.valuation (u ^ n - 1) < 1 := by
    rw [hun, map_mul, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) hloc
    exact (W.valuation_le_one_iff _).2 (hW.1 _)
  have hζ1 : ζ = 1 := core W hW.1 σ hσ n hn u ζ hlt hζn hσu
  rw [hζ, div_eq_one_iff_eq hw0] at hζ1
  exact hζ1

end StabilizerFixesKummerRoot
end K
end PadicSections

end
