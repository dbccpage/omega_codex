import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.Flatness
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.TraceFormData
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.DiscriminantConductor
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section

namespace ArtinGaloisProofs.PowerSeriesExtensionFlat

theorem cond_main : ArtinGalois.FA.TensorPowerSeriesConductor := by
  intro O W _ _ _ _ _ _ _ _ _ _ f hf d T _ _ _ _ _ _
  letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
  obtain ⟨-, hfi⟩ := isLocalHom_and_injective_of_map_maximalIdeal_eq f hf
  haveI : Module.Flat (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := flat_main O W f hf d
  have hinj : Function.Injective (algebraMap (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W)) := by
    intro p q h
    ext x
    have := congrArg (MvPowerSeries.coeff x) h
    simp only [RingHom.algebraMap_toAlgebra, MvPowerSeries.coeff_map] at this
    exact hfi this
  haveI : CharZero (MvPowerSeries (Fin d) O) :=
    charZero_of_injective_ringHom (f := MvPowerSeries.C (σ := Fin d) (R := O)) (fun a b h => by
      simpa using congrArg MvPowerSeries.constantCoeff h)
  haveI : CharZero (FractionRing (MvPowerSeries (Fin d) O)) :=
    charZero_of_injective_algebraMap
      (IsFractionRing.injective (MvPowerSeries (Fin d) O) (FractionRing (MvPowerSeries (Fin d) O)))
  obtain ⟨n, e, s0, C, m, hs0, hC, hli, hdet, hm⟩ := exists_basis_trace_form_data (S := MvPowerSeries (Fin d) O) (T := T)
  have htf : ∀ t : T, s0 • t = 0 → t = 0 := by
    intro t ht
    rw [Algebra.smul_def] at ht
    have h0 : algebraMap (MvPowerSeries (Fin d) O) T s0 ≠ 0 := fun h0 =>
      hs0 ((FaithfulSMul.algebraMap_injective _ T) (by rw [h0, map_zero]))
    exact (mul_eq_zero.1 ht).resolve_left h0
  exact ⟨m.det, hdet, fun y hy => exists_algebraMap_eq_det_mul hinj e s0 C m hs0 htf hC hli hm y hy⟩

end ArtinGaloisProofs.PowerSeriesExtensionFlat

namespace ArtinGalois.FA

theorem powerSeriesExtensionFlat_holds : ArtinGalois.FA.PowerSeriesExtensionFlat := ArtinGaloisProofs.PowerSeriesExtensionFlat.flat_main

theorem conductorOfFlat_holds : ArtinGalois.FA.ConductorOfFlat := fun _ => ArtinGaloisProofs.PowerSeriesExtensionFlat.cond_main

end ArtinGalois.FA
