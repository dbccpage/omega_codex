import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.Statements
import Gln.ArtinConjecture.GaloisFields.Algebra.FiniteExtensions.LocalNormalDomain
import Gln.ArtinConjecture.GaloisFields.Algebra.FiniteExtensions.LocalTensorProduct
set_option autoImplicit false
open scoped TensorProduct
noncomputable section

namespace ArtinGaloisProofs.F8A_normal

theorem algebraMap_tensor_mem_nonZeroDivisors (A A' T : Type) [CommRing A] [CommRing A'] [CommRing T] [IsDomain T]
    [Algebra A A'] [Algebra A T] [FaithfulSMul A T] [Module.Flat A A'] (δ : A) (hδ : δ ≠ 0) :
    algebraMap A (T ⊗[A] A') δ ∈ nonZeroDivisors (T ⊗[A] A') := by
  have ht : algebraMap A T δ ≠ 0 := fun h =>
    hδ (FaithfulSMul.algebraMap_injective A T (by rw [h, map_zero]))
  have hinj : Function.Injective (LinearMap.mulLeft A (algebraMap A T δ)) := fun a b hab =>
    mul_left_cancel₀ ht hab
  have hinj' := Module.Flat.rTensor_preserves_injective_linearMap (M := A')
    (LinearMap.mulLeft A (algebraMap A T δ)) hinj
  have heq : ∀ z : T ⊗[A] A', (LinearMap.mulLeft A (algebraMap A T δ)).rTensor A' z =
      algebraMap A (T ⊗[A] A') δ * z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul t a => simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
  refine mem_nonZeroDivisors_iff_right.mpr fun z hz => ?_
  refine hinj' ?_
  rw [heq, heq, mul_comm, hz, mul_zero]

theorem f_injective (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (f : O →+* W)
    (hm : (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
  by_contra hx0
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
  rw [map_mul, map_pow] at hx
  have hf : f ϖ = 0 := by
    have := (mul_eq_zero.mp hx).resolve_left ((u.isUnit.map f).ne_zero)
    exact pow_eq_zero_iff'.mp this |>.1
  apply IsDiscreteValuationRing.not_a_field W
  rw [← hm, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, hf, Ideal.span_singleton_eq_bot]

theorem f_local (O W : Type) [CommRing O] [IsLocalRing O] [CommRing W] [IsLocalRing W] (f : O →+* W)
    (hm : (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W) : IsLocalHom f := by
  refine ⟨fun a ha => ?_⟩
  by_contra h
  have : f a ∈ IsLocalRing.maximalIdeal W := by
    rw [← hm]; exact Ideal.mem_map_of_mem f ((IsLocalRing.mem_maximalIdeal a).mpr h)
  exact (IsLocalRing.mem_maximalIdeal _).mp this ha

end ArtinGaloisProofs.F8A_normal

namespace ArtinGalois.FA

theorem normal_tensorProduct_variant_holds : NormalityOfReducedConductor := by
  intro hflat hred hcond hheight O W _ _ _ _ _ _ _ _ _ _ f hm d T _ _ _ _ _ _
  let _ : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
  have := hflat O W f hm d
  refine ⟨hred O W f hm d T, ?_⟩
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

theorem normal_tensorProduct_holds : UnramifiedNormalityOfTensorNormal := by
  intro h2 O W _ _ _ _ _ _ _ _ _ _ f hm d T _ _ _ _ _ _ _ hres
  let _ : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
  obtain ⟨hred, hic⟩ := h2 O W f hm d T
  have hfl : IsLocalHom f := ArtinGaloisProofs.F8A_normal.f_local O W f hm
  have hfi : Function.Injective f := ArtinGaloisProofs.F8A_normal.f_injective O W f hm
  have hloc : IsLocalHom (algebraMap (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W)) := by
    refine ⟨fun φ hφ => ?_⟩
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at hφ ⊢
    have : IsUnit (f (MvPowerSeries.constantCoeff φ)) := by
      simpa [RingHom.algebraMap_toAlgebra, MvPowerSeries.constantCoeff_map] using hφ
    exact hfl.map_nonunit _ this
  have hinjA : Function.Injective (algebraMap (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W)) := by
    intro φ ψ h
    ext n
    apply hfi
    have := congrArg (MvPowerSeries.coeff n) h
    simpa [RingHom.algebraMap_toAlgebra, MvPowerSeries.coeff_map] using this
  have hres' : ∀ t : T, ∃ c : MvPowerSeries (Fin d) O,
      t - algebraMap (MvPowerSeries (Fin d) O) T c ∈ IsLocalRing.maximalIdeal T := by
    intro t
    obtain ⟨o, ho⟩ := hres t
    exact ⟨MvPowerSeries.C o, (IsLocalRing.mem_maximalIdeal _).mpr ho⟩
  have : IsDomain (MvPowerSeries (Fin d) W) := NoZeroDivisors.to_isDomain _
  have hS := ArtinGaloisProofs.F8A_normal.local_tensor (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) T hinjA hres'
  let e := (Algebra.TensorProduct.comm (MvPowerSeries (Fin d) O) T (MvPowerSeries (Fin d) W)).toRingEquiv
  have hN : IsNoetherianRing (MvPowerSeries (Fin d) W ⊗[MvPowerSeries (Fin d) O] T) :=
    IsNoetherianRing.of_finite (MvPowerSeries (Fin d) W) _
  have : IsNoetherianRing (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) :=
    isNoetherianRing_of_ringEquiv _ e.symm
  have : Nontrivial (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) := e.symm.injective.nontrivial
  have : IsLocalRing (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) :=
    IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
  exact ⟨ArtinGaloisProofs.F8A_normal.isDomain_of_local _, hic, this⟩

end ArtinGalois.FA
