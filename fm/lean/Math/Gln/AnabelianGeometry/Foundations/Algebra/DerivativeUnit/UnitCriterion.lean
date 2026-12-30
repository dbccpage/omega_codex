import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace DerUnitA

open Polynomial

theorem ker_sub {A0 L K : Type} [CommRing A0] [Field L] [Field K] [Algebra L K] (p : A0)
    (ρ0 : A0 →+* L) (hker : ∀ z, ρ0 z = 0 → ∃ w, z = p * w) (F : A0[X]) (hF : F.Monic)
    (th : K) (h0 : F.eval₂ ((algebraMap L K).comp ρ0) th = 0)
    (hind : ∀ g : L[X], g.natDegree < F.natDegree → aeval th g = 0 → g = 0)
    (z : AdjoinRoot F) (hz : AdjoinRoot.lift ((algebraMap L K).comp ρ0) th h0 z = 0) :
    ∃ w, z = AdjoinRoot.of F p * w := by
  by_cases h1 : F = 1
  · subst h1
    refine ⟨0, ?_⟩
    have : (1 : AdjoinRoot (1 : A0[X])) = 0 := by
      rw [← map_one (AdjoinRoot.mk (1 : A0[X])), AdjoinRoot.mk_self]
    rw [mul_zero]
    calc z = 1 * z := (one_mul z).symm
      _ = 0 := by rw [this, zero_mul]
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  set g' := g %ₘ F with hg'
  have hmk : AdjoinRoot.mk F g = AdjoinRoot.mk F g' := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨g /ₘ F, ?_⟩
    have := modByMonic_add_div g F
    rw [hg']
    linear_combination this.symm
  rw [hmk] at hz ⊢
  rw [AdjoinRoot.lift_mk] at hz
  have hdeg : (g'.map ρ0).natDegree < F.natDegree :=
    lt_of_le_of_lt (natDegree_map_le) (natDegree_modByMonic_lt g hF h1)
  have hev : aeval th (g'.map ρ0) = 0 := by
    rw [aeval_def, eval₂_map]; exact hz
  have hz0 := hind _ hdeg hev
  have hc : ∀ n, g'.coeff n ∈ Ideal.span {p} := by
    intro n
    have : ρ0 (g'.coeff n) = 0 := by rw [← coeff_map, hz0, coeff_zero]
    obtain ⟨w, hw⟩ := hker _ this
    rw [hw]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self p)
  have hmem : g' ∈ Ideal.span {C p} := by
    have := (Ideal.mem_map_C_iff (I := Ideal.span {p}) (f := g')).mpr hc
    rwa [Ideal.map_span, Set.image_singleton] at this
  obtain ⟨G, hG⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨AdjoinRoot.mk F G, ?_⟩
  rw [← hG, map_mul, AdjoinRoot.mk_C, mul_comm]

theorem unit_of {A0 L K : Type} [CommRing A0] [Field L] [Field K] [Algebra L K] (p : A0)
    (hp : IsNilpotent p) (ρ0 : A0 →+* L) (hker : ∀ z, ρ0 z = 0 → ∃ w, z = p * w)
    (F : A0[X]) (hF : F.Monic) (th : K) (h0 : F.eval₂ ((algebraMap L K).comp ρ0) th = 0)
    (hind : ∀ g : L[X], g.natDegree < F.natDegree → aeval th g = 0 → g = 0) (u : K)
    (hu : u ∈ (AdjoinRoot.lift ((algebraMap L K).comp ρ0) th h0).range)
    (hu1 : u * (derivative F).eval₂ ((algebraMap L K).comp ρ0) th = 1) :
    IsUnit (aeval (AdjoinRoot.root F) (derivative F)) := by
  set ρ := AdjoinRoot.lift ((algebraMap L K).comp ρ0) th h0 with hρ
  obtain ⟨v, hv⟩ := hu
  rw [AdjoinRoot.aeval_eq]
  have hx : ρ (v * AdjoinRoot.mk F (derivative F) - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hv, hρ, AdjoinRoot.lift_mk, hu1, sub_self]
  obtain ⟨w, hw⟩ := ker_sub p ρ0 hker F hF th h0 hind _ hx
  have hn : IsNilpotent (AdjoinRoot.of F p * w) :=
    (Commute.all _ _).isNilpotent_mul_right (hp.map (AdjoinRoot.of F))
  have hu2 : IsUnit (v * AdjoinRoot.mk F (derivative F)) := by
    have := hn.isUnit_one_add
    rwa [← hw, add_sub_cancel] at this
  exact isUnit_of_mul_isUnit_right hu2

end DerUnitA
end G
end PadicSections
