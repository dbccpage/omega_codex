import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.Representations

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingResidueMap

open Polynomial

variable {F : Type} [Field F] (u : ValuationSubring F)

theorem lift_norm (P : Polynomial F) (hP : P ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ P0 : Polynomial u, phi u P0 ≠ 0 ∧ P0.map u.subtype = C c * P := by
  obtain ⟨c, i0, hc, hcO, hc1⟩ := GaussRingNormalisation.normalize u P hP
  have hlift : C c * P ∈ Polynomial.lifts u.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_C_mul]
    exact ⟨⟨_, hcO i⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := hlift
  rw [Polynomial.coe_mapRingHom] at hQ
  have hQi0 : Q.coeff i0 = 1 := by
    apply Subtype.ext
    have := congrArg (fun p => Polynomial.coeff p i0) hQ
    simp only [coeff_map, coeff_C_mul] at this
    exact this.trans hc1
  refine ⟨c, hc, Q, ?_, hQ⟩
  intro h0
  have := congrArg (fun p => Polynomial.coeff p i0) h0
  simp only [phi, coe_mapRingHom, coeff_map, hQi0, map_one, coeff_zero] at this
  exact one_ne_zero this

theorem iA_eq_algebraMap_map_subtype (P0 : Polynomial u) : iA u P0 = algebraMap (Polynomial F) (RatFunc F) (P0.map u.subtype) := rfl

theorem iA_C_eq_algebraMap (s : u) : iA u (C s) = algebraMap F (RatFunc F) s := by
  rw [iA_eq_algebraMap_map_subtype, map_C, RatFunc.algebraMap_C]; rfl

theorem iA_eq_mul_of_map_eq_C_mul {P0 : Polynomial u} {c : F} {P : Polynomial F} (h : P0.map u.subtype = C c * P) :
    iA u P0 = algebraMap F (RatFunc F) c * algebraMap (Polynomial F) (RatFunc F) P := by
  rw [iA_eq_algebraMap_map_subtype, h, map_mul, RatFunc.algebraMap_C]; rfl

end GaussRingResidueMap
end G
end PadicSections
