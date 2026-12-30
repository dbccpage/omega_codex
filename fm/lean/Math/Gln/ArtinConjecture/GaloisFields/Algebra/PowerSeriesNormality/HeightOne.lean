import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.FibreCondition
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.ReducednessStatements
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.FA
open scoped TensorProduct

theorem valuativeOfFlatHeightOneReduced_holds : ValuativeOfFlatHeightOneReduced := by
  intro hflat hred O W _ _ _ _ _ _ _ _ _ _ f hf d T _ _ _ _ _ _ δ hδ x hx
  letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
  have : Module.Flat (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := hflat O W f hf d
  have : IsNoetherianRing T := isNoetherian_of_tower (MvPowerSeries (Fin d) O) inferInstance
  have hinj : Function.Injective (algebraMap (MvPowerSeries (Fin d) O) T) := FaithfulSMul.algebraMap_injective _ T
  have hδT : algebraMap (MvPowerSeries (Fin d) O) T δ ≠ 0 := (map_ne_zero_iff _ hinj).2 hδ
  have exists_place_above₆ : ∀ P : Ideal T, P.IsPrime → P.height = 1 →
      ∀ (y : T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) (s : T) (m : ℕ), s ∉ P →
      algebraMap T _ s * y ^ (m + 1) ∈ P.map (algebraMap T (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)) →
      y ∈ P.map (algebraMap T (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)) := by
    intro P hP h1 y s m hs hm
    have hker : RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) (T ⧸ P)) =
        P.comap (algebraMap (MvPowerSeries (Fin d) O) T) := by
      ext a
      rw [RingHom.mem_ker, Ideal.mem_comap, IsScalarTower.algebraMap_apply (MvPowerSeries (Fin d) O) T (T ⧸ P),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    have hht : (RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) (T ⧸ P))).height ≤ 1 := by
      rw [hker, ArtinSoluble.CA.height_comap_of_isIntegral (algebraMap (MvPowerSeries (Fin d) O) T)
        (fun t => Algebra.IsIntegral.isIntegral t) hinj P, h1]
    exact ArtinGaloisProofs.HeightOneValuativeCriterion.red_of P (hred O W f hf d (T ⧸ P) hht) y s m hs hm
  have hx' : ∀ j : ℕ, algebraMap T (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)
      (algebraMap (MvPowerSeries (Fin d) O) T δ) ^ j ∣ x ^ (j + 1) := fun j => by
    have := hx j
    rwa [Ideal.mem_span_singleton, IsScalarTower.algebraMap_apply (MvPowerSeries (Fin d) O) T] at this
  have key := ArtinGaloisProofs.HeightOneValuativeCriterion.core exists_place_above₆ hδT x hx'
  rw [Ideal.mem_span_singleton, IsScalarTower.algebraMap_apply (MvPowerSeries (Fin d) O) T]
  exact key

end ArtinGalois.FA
