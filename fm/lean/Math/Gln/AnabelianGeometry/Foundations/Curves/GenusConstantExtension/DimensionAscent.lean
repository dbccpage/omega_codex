import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.RiemannRochSpaceIntegral
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.IntegralAscent

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem finrank_riemannRochSpace_ascent {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L]
    [Algebra k L] [Field F] [Algebra Om F] [Algebra L F]
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i)))
    (hunifL : ∀ V : HPlace k L, ∃ t : L, IsUnif V t)
    (hunifF : ∀ V : HPlace Om F, ∃ t : F, IsUnif V t) {x : L} (hx0 : x ≠ 0)
    {DL : HDiv k L} (hDL : IsDivOf k L x DL) {DF : HDiv Om F}
    (hDF : IsDivOf Om F (algebraMap L F x) DF) (m : ℕ)
    [FiniteDimensional k (LSp ((m : ℤ) • PoleDivisorPart DL))]
    [FiniteDimensional Om (LSp ((m : ℤ) • PoleDivisorPart DF))] :
    Module.finrank k (LSp ((m : ℤ) • PoleDivisorPart DL)) ≤
      Module.finrank Om (LSp ((m : ℤ) • PoleDivisorPart DF)) := by
  classical
  set SL := LSp ((m : ℤ) • PoleDivisorPart DL)
  set SF := LSp ((m : ℤ) • PoleDivisorPart DF)
  have hxF : algebraMap L F x ≠ 0 := (map_ne_zero _).2 hx0
  have hmem : ∀ z ∈ SL, algebraMap L F z ∈ SF := by
    intro z hz
    rw [mem_riemannRochSpace_poleDivisor_iff_isIntegral hunifL hx0 hDL] at hz
    rw [mem_riemannRochSpace_poleDivisor_iff_isIntegral hunifF hxF hDF]
    refine ⟨isIntegral_adjoin_map_of_isIntegral_adjoin (algebraMap L F) hc x z hz.1, ?_⟩
    have h2 := isIntegral_adjoin_map_of_isIntegral_adjoin (algebraMap L F) hc x⁻¹ (z * x⁻¹ ^ m) hz.2
    rw [map_mul, map_pow, map_inv₀] at h2
    exact h2
  let b := Module.finBasis k SL
  let v : Fin (Module.finrank k SL) → SF := fun i => ⟨algebraMap L F (b i), hmem _ (b i).2⟩
  have hb : LinearIndependent k (fun i => ((b i : SL) : L)) :=
    b.linearIndependent.map' SL.subtype (Submodule.ker_subtype SL)
  have hv : LinearIndependent Om v := by
    apply LinearIndependent.of_comp SF.subtype
    exact hli _ _ hb
  have := hv.fintype_card_le_finrank
  simpa using this

end G
end PadicSections
