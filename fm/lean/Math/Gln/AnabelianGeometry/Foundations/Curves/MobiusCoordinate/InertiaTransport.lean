import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.CoordinateStatements

noncomputable section

namespace PadicSections
namespace G

theorem map_pow_apply_of_intertwining₂ {C K : Type} [Field C] [Field K] (φ : HE.Cl C ≃+* HE.Cl K) (g' : HE.GK C)
    (g : HE.GK K) (h : ∀ x, φ (g' x) = g (φ x)) (d : ℕ) (x : HE.Cl C) :
    φ ((g' ^ d) x) = (g ^ d) (φ x) := by
  induction d generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, h]

theorem inertiaAndPositiveDegreeTransport_holds : InertiaAndPositiveDegreeTransport := by
  intro p _ C _ φ g' g hc W
  constructor
  · rintro ⟨hk, hv⟩
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · simp only [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, hc, hk]
    · rw [comap_valuation_lt_one_iff₁₂, RingEquiv.coe_toRingHom, map_sub, hc]
      exact hv _ (ValuationSubring.mem_comap.1 ha)
  · rintro ⟨hk, d, m, hd, hm, hv⟩
    refine ⟨fun a => ?_, d, m, hd, hm, fun a ha => ?_⟩
    · simp only [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, hc, hk]
    · rw [comap_valuation_lt_one_iff₁₂, RingEquiv.coe_toRingHom, map_sub, map_pow, map_pow_apply_of_intertwining₂ φ g' g hc]
      exact hv _ (ValuationSubring.mem_comap.1 ha)

end G
end PadicSections
