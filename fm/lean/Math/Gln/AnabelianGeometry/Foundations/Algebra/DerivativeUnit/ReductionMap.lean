import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace DerUnitB

open Polynomial

variable {R k L : Type} [CommRing R] [Field k] [Field L] [Algebra k L]

def reduceAevalHom (πk : R →+* k) (yL : L) : R[X] →+* L := (aeval yL).toRingHom.comp (mapRingHom πk)

theorem reduceAevalHom_apply (πk : R →+* k) (yL : L) (g : R[X]) : reduceAevalHom πk yL g = aeval yL (g.map πk) := rfl

theorem isUnit_reduceAevalHom_of_monic (πk : R →+* k) (yL : L) (hy : Transcendental k yL) (E : R[X]) (hE : E.Monic) :
    IsUnit (reduceAevalHom πk yL E) := by
  refine isUnit_iff_ne_zero.mpr fun h => ?_
  rw [reduceAevalHom_apply] at h
  exact (hE.map πk).ne_zero ((transcendental_iff.mp hy) _ h)

def awayReduceAevalHom (πk : R →+* k) (yL : L) (hy : Transcendental k yL) (E : R[X]) (hE : E.Monic) :
    Localization.Away E →+* L :=
  IsLocalization.Away.lift E (isUnit_reduceAevalHom_of_monic πk yL hy E hE)

theorem awayReduceAevalHom_algebraMap (πk : R →+* k) (yL : L) (hy : Transcendental k yL) (E : R[X]) (hE : E.Monic)
    (g : R[X]) : awayReduceAevalHom πk yL hy E hE (algebraMap R[X] _ g) = reduceAevalHom πk yL g :=
  IsLocalization.Away.lift_eq _ _ _

theorem exists_eq_mul_of_awayReduceAevalHom_eq_zero (πk : R →+* k) (yL : L) (hy : Transcendental k yL) (E : R[X]) (hE : E.Monic)
    (p : R) (hker : ∀ c, πk c = 0 → ∃ w, c = p * w) (z : Localization.Away E)
    (hz : awayReduceAevalHom πk yL hy E hE z = 0) : ∃ w, z = algebraMap R[X] _ (C p) * w := by
  obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers E) z
  have hs := IsLocalization.mk'_spec (Localization.Away E) g s
  have h2 := congrArg (awayReduceAevalHom πk yL hy E hE) hs
  simp only at hz
  rw [map_mul, hz, zero_mul, awayReduceAevalHom_algebraMap, reduceAevalHom_apply] at h2
  have hg0 := ((transcendental_iff.mp hy) _ h2.symm)
  have hc : ∀ n, g.coeff n ∈ Ideal.span {p} := by
    intro n
    have : πk (g.coeff n) = 0 := by rw [← coeff_map, hg0, coeff_zero]
    obtain ⟨w, hw⟩ := hker _ this
    rw [hw]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self p)
  have hmem : g ∈ Ideal.span {C p} := by
    have := (Ideal.mem_map_C_iff (I := Ideal.span {p}) (f := g)).mpr hc
    rwa [Ideal.map_span, Set.image_singleton] at this
  obtain ⟨G, hG⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨IsLocalization.mk' (Localization.Away E) G s, ?_⟩
  simp only
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, ← hG, mul_comm]

end DerUnitB
end G
end PadicSections
