import Gln.ArtinConjecture.GaloisFields.Algebra.RegularPowerSeries.DiagonalQuotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.RegularFlatLocalAscent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.AdicCompletion.Noetherian
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Completion.AdicCompletionFaithfullyFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.IsDomain
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open IsLocalRing TensorProduct
namespace ArtinGaloisProofs.F8A_setup

section Compl
variable (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

abbrev MaximalAdicCompletion₂ := AdicCompletion (maximalIdeal R) R

instance cm_noeth : IsNoetherianRing (MaximalAdicCompletion₂ R) := AdicCompletion.isNoetherianRing_of_isNoetherianRing _

instance cm_flat : Module.Flat R (MaximalAdicCompletion₂ R) := by
  haveI := IsLocalRing.faithfullyFlat_adicCompletion_maximalIdeal R
  infer_instance

lemma isRegularLocalRing_quotient_maximalIdeal (T : Type) [CommRing T] [IsLocalRing T] :
    IsRegularLocalRing (T ⧸ maximalIdeal T) := by
  letI := Ideal.Quotient.field (maximalIdeal T)
  infer_instance

theorem compl_regular [IsRegularLocalRing R] : IsRegularLocalRing (MaximalAdicCompletion₂ R) := by
  apply RegularFlatLocalAscent.isRegularLocalRing_of_flat_of_isRegularLocalRing_quotient R (MaximalAdicCompletion₂ R)
  rw [← AdicCompletion.maximalIdeal_eq_map]
  exact isRegularLocalRing_quotient_maximalIdeal _

variable (J : Ideal R)

abbrev CompletionQuotientRing := MaximalAdicCompletion₂ R ⧸ J.map (algebraMap R (MaximalAdicCompletion₂ R))

instance sq_alg : Algebra (R ⧸ J) (CompletionQuotientRing R J) :=
  (Ideal.quotientMap _ (algebraMap R (MaximalAdicCompletion₂ R)) Ideal.le_comap_map).toAlgebra

lemma sq_alg_mk (r : R) : algebraMap (R ⧸ J) (CompletionQuotientRing R J) (Ideal.Quotient.mk J r) =
    Ideal.Quotient.mk _ (algebraMap R (MaximalAdicCompletion₂ R) r) := Ideal.quotientMap_mk

instance sq_tower : IsScalarTower R (R ⧸ J) (CompletionQuotientRing R J) :=
  IsScalarTower.of_algebraMap_eq (fun r => by
    show _ = algebraMap (R ⧸ J) (CompletionQuotientRing R J) (Ideal.Quotient.mk J r)
    rw [sq_alg_mk]
    rfl)

instance sq_flat : Module.Flat (R ⧸ J) (CompletionQuotientRing R J) := by
  let e1 : (R ⧸ J) ⊗[R] MaximalAdicCompletion₂ R ≃ₗ[R] MaximalAdicCompletion₂ R ⊗[R] (R ⧸ J) := TensorProduct.comm R _ _
  let e2 : MaximalAdicCompletion₂ R ⊗[R] (R ⧸ J) ≃ₗ[R] CompletionQuotientRing R J :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (MaximalAdicCompletion₂ R) J).symm.toLinearEquiv.restrictScalars R
  let e : (R ⧸ J) ⊗[R] MaximalAdicCompletion₂ R ≃ₗ[R ⧸ J] CompletionQuotientRing R J :=
    (e1.trans e2).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  exact Module.Flat.of_linearEquiv e.symm

variable [hJ : Fact (J ≤ maximalIdeal R)]

lemma sq_ne_top : J.map (algebraMap R (MaximalAdicCompletion₂ R)) ≠ ⊤ := by
  intro h
  have : J.map (algebraMap R (MaximalAdicCompletion₂ R)) ≤ maximalIdeal (MaximalAdicCompletion₂ R) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.map_mono hJ.out
  rw [h] at this
  exact (maximalIdeal.isMaximal (MaximalAdicCompletion₂ R)).ne_top (top_le_iff.1 this)

instance sq_nontriv : Nontrivial (CompletionQuotientRing R J) := Ideal.Quotient.nontrivial_iff.2 (sq_ne_top R J)

instance sq_local : IsLocalRing (CompletionQuotientRing R J) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

instance quotient_nontrivial : Nontrivial (R ⧸ J) :=
  Ideal.Quotient.nontrivial_iff.2 (fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hJ.out)))

instance quotient_isLocalRing : IsLocalRing (R ⧸ J) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

instance mkS_local : IsLocalHom (Ideal.Quotient.mk (J.map (algebraMap R (MaximalAdicCompletion₂ R)))) :=
  IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective

instance mkR_local : IsLocalHom (Ideal.Quotient.mk J) :=
  IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective

instance sq_localHom : IsLocalHom (algebraMap (R ⧸ J) (CompletionQuotientRing R J)) := by
  constructor
  intro a ha
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [sq_alg_mk] at ha
  exact (isUnit_of_map_unit _ _ (isUnit_of_map_unit _ _ ha)).map _
end Compl

section Compl2
variable (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (J : Ideal R) [hJ : Fact (J ≤ maximalIdeal R)]

lemma sq_fiber : (maximalIdeal (R ⧸ J)).map (algebraMap (R ⧸ J) (CompletionQuotientRing R J)) = maximalIdeal (CompletionQuotientRing R J) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact map_nonunit _ x hx
  · intro x hx
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hs : s ∈ maximalIdeal (MaximalAdicCompletion₂ R) := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (mem_maximalIdeal _).1 hx (hu.map _)
    rw [AdicCompletion.maximalIdeal_eq_map] at hs
    have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (J.map (algebraMap R (MaximalAdicCompletion₂ R)))) hs
    rw [Ideal.map_map] at h1
    have h2 : (Ideal.Quotient.mk (J.map (algebraMap R (MaximalAdicCompletion₂ R)))).comp (algebraMap R (MaximalAdicCompletion₂ R)) =
        (algebraMap (R ⧸ J) (CompletionQuotientRing R J)).comp (Ideal.Quotient.mk J) :=
      RingHom.ext fun r => (sq_alg_mk R J r).symm
    rw [h2, ← Ideal.map_map] at h1
    refine Ideal.map_mono ?_ h1
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    exact map_nonunit _ r hr

instance sq_noeth : IsNoetherianRing (CompletionQuotientRing R J) := Ideal.Quotient.isNoetherianRing _

theorem sq_regular [IsRegularLocalRing (R ⧸ J)] : IsRegularLocalRing (CompletionQuotientRing R J) := by
  apply RegularFlatLocalAscent.isRegularLocalRing_of_flat_of_isRegularLocalRing_quotient (R ⧸ J) (CompletionQuotientRing R J)
  rw [sq_fiber]
  exact isRegularLocalRing_quotient_maximalIdeal _

theorem sq_injective : Function.Injective (algebraMap (R ⧸ J) (CompletionQuotientRing R J)) := by
  haveI := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := R ⧸ J) (B := CompletionQuotientRing R J)
  exact FaithfulSMul.algebraMap_injective _ _

theorem sq_charZero [CharZero (R ⧸ J)] : CharZero (CompletionQuotientRing R J) := by
  refine ⟨fun a b h => Nat.cast_injective (R := R ⧸ J) (sq_injective R J ?_)⟩
  simpa using h
end Compl2
end ArtinGaloisProofs.F8A_setup
