import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.ReducednessStatements
import Gln.ArtinConjecture.GaloisFields.Algebra.FiniteExtensions.NormalTensorProduct
set_option autoImplicit false
open scoped TensorProduct
noncomputable section

namespace ArtinGalois.FA

theorem normalityOfFaithfulReduced_holds : NormalityOfFaithfulReduced := by
  intro hflat hred hcond hheight O W _ _ _ _ _ _ _ _ _ _ f hm d T _ _ _ _ _ _
  let _ : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
  have := hflat O W f hm d
  have hker : RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective _ _)
  refine ⟨hred O W f hm d T hker, ?_⟩
  set R := T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W
  set K := FractionRing R
  obtain ⟨δ, hδ0, hδ⟩ := hcond O W f hm d T
  have hnz := ArtinGaloisProofs.F8A_normal.algebraMap_tensor_mem_nonZeroDivisors (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) T δ hδ0
  set δ' := algebraMap (MvPowerSeries (Fin d) O) R δ
  have hu : IsUnit (algebraMap R K δ') := IsLocalization.map_units K (⟨δ', hnz⟩ : nonZeroDivisors R)
  have hinj := IsFractionRing.injective R K
  refine (isIntegrallyClosed_iff K).mpr fun {y} hy => ?_
  choose r hr using fun j : ℕ => hδ (y ^ (j + 1)) (hy.pow _)
  have hx : ∀ j : ℕ, r 0 ^ (j + 1) ∈ Ideal.span {δ' ^ j} := by
    intro j
    refine Ideal.mem_span_singleton'.mpr ⟨r j, hinj ?_⟩
    rw [map_mul, hr j, map_pow, map_pow, hr 0]
    ring
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hheight O W f hm d T δ hδ0 (r 0) hx)
  refine ⟨s, hu.mul_left_cancel ?_⟩
  rw [← map_mul, mul_comm, hs, hr 0, pow_one]

end ArtinGalois.FA
