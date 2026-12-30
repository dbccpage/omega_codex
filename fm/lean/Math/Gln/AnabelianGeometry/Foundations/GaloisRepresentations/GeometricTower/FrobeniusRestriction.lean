import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.StablePlaces

noncomputable section

namespace PadicSections
namespace G

open B GeometricTowerFields

theorem iterate_restrict_eq_pow_apply {K : Type} [Field K] {L' : IntermediateField K (HE.Cl K)}
    (T : IntermediateField L' (HE.Cl K)) (σ : HE.GK K) (ph : RingAut T)
    (h : ∀ x : T, ((ph x : T) : HE.Cl K) = σ (x : HE.Cl K)) (m : ℕ) (z : T) :
    (((⇑ph)^[m] z : T) : HE.Cl K) = (σ ^ m) (z : HE.Cl K) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', h, ih, pow_succ', AlgEquiv.mul_apply]

theorem restrictsToFrobenius_holds : RestrictsToFrobenius := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK f L' _ hc hFun hL act hact σ d hd hσ
  let T := twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')
  have hCl : CharP (HE.Cl K) p :=
    charP_of_injective_algebraMap (algebraMap ka (AlgebraicClosure K)).injective p
  have hkk : CharP (kk p K) p :=
    ⟨fun n => by
      rw [← (kk p K).subtype.injective.eq_iff, map_natCast, map_zero]
      exact CharP.cast_eq_zero_iff (HE.Cl K) p n⟩
  refine ⟨⟨d, hd, by rw [ringChar.eq (kk p K) p]⟩, fun x => ⟨⟨σ x, hL σ x⟩, ?_⟩,
    fun x => ⟨⟨σ.symm x, by simpa using hL σ⁻¹ x⟩, ?_⟩, fun c => ?_, fun x => ?_, fun W => ?_⟩
  · apply Subtype.ext
    rw [hact]
    rfl
  · apply (act σ).injective
    rw [RingEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [hact]
    show (x : HE.Cl K) = σ (σ.symm x)
    simp
  · apply Subtype.ext
    rw [hact]
    show σ ((algebraMap (kk p K) L' c : L') : HE.Cl K) = ((algebraMap (kk p K) L' c : L') : HE.Cl K) ^ (p ^ d)
    rw [hc, hσ c]
  · have hx : IsIntegral K (x : HE.Cl K) := Algebra.IsIntegral.isIntegral _
    refine ((Polynomial.rootSet_finite (minpoly K (x : HE.Cl K)) (HE.Cl K)).preimage
      (Subtype.coe_injective.injOn (s := _))).subset ?_
    rintro _ ⟨m, rfl⟩
    rw [Set.mem_preimage, iterate_restrict_eq_pow_apply T σ (act σ) (hact σ) m, Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hx, ?_⟩
    have := Polynomial.aeval_algHom_apply ((σ ^ m : HE.GK K) : HE.Cl K →ₐ[K] HE.Cl K)
      (x : HE.Cl K) (minpoly K (x : HE.Cl K))
    rw [minpoly.aeval, map_zero] at this
    exact this
  · rw [overSet_placesOverConductor_iff, overSet_placesOverConductor_iff]
    have e : (W.comap (act σ).toRingHom).comap (algebraMap L' T) =
        (W.comap (algebraMap L' T)).comap (StableFieldRestrictAut hL σ).toRingHom := by
      rw [ValuationSubring.comap_comap, ValuationSubring.comap_comap]
      congr 1
      exact RingHom.ext fun y => Subtype.ext (hact σ _)
    rw [e]
    exact isPlaceOverFinsetOfPlaces_iff f hc hL σ _

end G
end PadicSections
