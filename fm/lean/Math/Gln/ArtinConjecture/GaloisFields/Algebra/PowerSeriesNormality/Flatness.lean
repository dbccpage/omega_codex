import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.DiscreteValuationFlatness
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.Statements

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.PowerSeriesExtensionFlat
open IsLocalRing

theorem good_mv {O W : Type} [CommRing O] [CommRing W] [IsLocalRing O] [IsLocalRing W]
    [IsNoetherianRing O] [IsNoetherianRing W]
    (f : O →+* W) (h1 : IsLocalHom f) (h2 : f.Flat) (h3 : (maximalIdeal O).map f = maximalIdeal W) :
    ∀ d : ℕ, IsLocalHom (MvPowerSeries.map (σ := Fin d) f) ∧ (MvPowerSeries.map (σ := Fin d) f).Flat ∧
      (maximalIdeal (MvPowerSeries (Fin d) O)).map (MvPowerSeries.map (σ := Fin d) f) =
        maximalIdeal (MvPowerSeries (Fin d) W) := by
  intro d
  induction d with
  | zero =>
    refine good_transport f (MvPowerSeries.isEmptyEquiv (Fin 0) O).toRingEquiv
      (MvPowerSeries.isEmptyEquiv (Fin 0) W).symm.toRingEquiv _ ?_ h1 h2 h3
    ext p x
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have hfl := ps_flat (MvPowerSeries.map (σ := Fin n) f) i2 i3
    refine good_transport (PowerSeries.map (MvPowerSeries.map (σ := Fin n) f))
      (MvPowerSeries.finSuccEquiv O n).toRingEquiv (MvPowerSeries.finSuccEquiv W n).symm.toRingEquiv _ ?_
      (ps_local _) hfl (map_maximalIdeal_powerSeries _ i3)
    ext p : 1
    apply (MvPowerSeries.finSuccEquiv W n).injective
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv,
      AlgEquiv.toRingEquiv_symm, AlgEquiv.apply_symm_apply]
    ext k x
    simp [MvPowerSeries.coeff_coeff_finSuccEquiv, PowerSeries.coeff_map, MvPowerSeries.coeff_map]

theorem flat_main : ArtinGalois.FA.PowerSeriesExtensionFlat := by
  intro O W _ _ _ _ _ _ _ _ _ _ f hf d
  obtain ⟨hl, hi⟩ := isLocalHom_and_injective_of_map_maximalIdeal_eq f hf
  exact (good_mv f hl (flat_of_injective_of_isDiscreteValuationRing f hi) hf d).2.1

end ArtinGaloisProofs.PowerSeriesExtensionFlat
