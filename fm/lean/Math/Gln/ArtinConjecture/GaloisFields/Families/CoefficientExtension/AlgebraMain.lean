import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.Normality
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
noncomputable section
open Polynomial IsLocalRing
open scoped TensorProduct
open DworkFamily.St (Ql)

open ArtinGalois.Fam ArtinGaloisProofs.NormalisationBaseChange in
theorem ArtinGalois.Fam.UnramifiedIwasawaPoints.derivativeClearsDenominators_holds : ArtinGalois.Fam.UnramifiedIwasawaPoints.DerivativeClearsDenominatorsForall := by
  unfold ArtinGalois.Fam.UnramifiedIwasawaPoints.DerivativeClearsDenominatorsForall ArtinGalois.Fam.UnramifiedIwasawaPoints.DerivativeClearsDenominators
  intro _ hO hS B D c b
  have h0 := (hO B b.c').1
  haveI := h0.fst
  haveI := h0.snd.fst
  have h1 := h0.snd.snd
  have hBr := h1.2.2.2.1
  haveI := hBr.fst
  haveI := hBr.snd.fst
  have hmB := hBr.snd.snd.2.1
  have : IsAdicComplete (maximalIdeal b.c'.O) b.c'.O := h1.1
  have : IsAdicComplete (maximalIdeal b.c'.Br) b.c'.Br := hBr.snd.snd.1
  have : Finite (ResidueField b.c'.O) := h1.2.1
  have : CharZero b.c'.O := ⟨fun x y h => by simpa using congrArg Subtype.val h⟩
  have hp : ¬ IsUnit (B.p : b.c'.O) := fun hu => (norm_p_lt b.c').ne ((h1.2.2.1 _).1 hu)
  have hpB : (B.p : b.c'.Br) ∈ maximalIdeal b.c'.Br := by
    rw [← hmB, show (B.p : b.c'.Br) = integersToCompletedUnramified b.c' (B.p : b.c'.O) from (map_natCast _ _).symm]
    exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 hp)
  have hN := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete b.c'
  haveI := hN.1
  haveI := hN.2.1
  haveI := hN.2.2
  have : ArtinSoluble.PComplete B.p b.c'.Br := ArtinSoluble.PComplete.of_mem (maximalIdeal b.c'.Br) hpB
  have hZ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D
  haveI := hZ.1
  haveI := hZ.2
  have hSW := ArtinGaloisProofs.f6_65.weightAlgebra_isDomain_isIntegrallyClosed (D := D) b.c'
  haveI := hSW.1
  haveI := hSW.2
  refine (hS B D b.c').1.elim fun m hm => hm.elim fun eW => ?_
  have : CharZero (WeightIwasawaAlgebra D b.c') := charZero_SW b.c' eW
  have hfl := flat_mapCoeff (integersToCompletedUnramified b.c') hmB eW
  intro T _ W t ht
  haveI := W.fin
  haveI : FaithfulSMul (WeightIwasawaAlgebra D b.c') W.Z := (faithfulSMul_iff_algebraMap_injective _ _).2 W.inj
  intro f
  exact ⟨part_one (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c')) t ht f,
    part_two _ (ArtinSoluble.Iwasawa.mapCoeff_injective (oBr_inj b.c')) hfl t ht f⟩

open ArtinGalois.Fam ArtinGaloisProofs.NormalisationBaseChange in
theorem ArtinGalois.Fam.UnramifiedIwasawaPoints.tensorIntegrallyClosed_holds : ArtinGalois.Fam.UnramifiedIwasawaPoints.TensorIntegrallyClosedForall := by
  unfold ArtinGalois.Fam.UnramifiedIwasawaPoints.TensorIntegrallyClosedForall ArtinGalois.Fam.UnramifiedIwasawaPoints.TensorIntegrallyClosed
  intro _ hO hS hN8 B D c b
  have h0 := (hO B b.c').1
  haveI := h0.fst
  haveI := h0.snd.fst
  have h1 := h0.snd.snd
  have hWW := h1.2.2.2.2
  haveI := hWW.fst
  haveI := hWW.snd.fst
  have hmW := hWW.snd.snd.2.1
  have : IsAdicComplete (maximalIdeal b.c'.O) b.c'.O := h1.1
  have : IsAdicComplete (maximalIdeal b.c'.WW) b.c'.WW := hWW.snd.snd.1
  have : Finite (ResidueField b.c'.O) := h1.2.1
  have : CharZero b.c'.O := ⟨fun x y h => by simpa using congrArg Subtype.val h⟩
  have hp : ¬ IsUnit (B.p : b.c'.O) := fun hu => (norm_p_lt b.c').ne ((h1.2.2.1 _).1 hu)
  have hpW : (B.p : b.c'.WW) ∈ maximalIdeal b.c'.WW := by
    rw [← hmW, show (B.p : b.c'.WW) = oW b.c' (B.p : b.c'.O) from (map_natCast _ _).symm]
    exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 hp)
  have hN := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete b.c'
  haveI := hN.1
  haveI := hN.2.1
  haveI := hN.2.2
  have : ArtinSoluble.PComplete B.p b.c'.WW := ArtinSoluble.PComplete.of_mem (maximalIdeal b.c'.WW) hpW
  have hZ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D
  haveI := hZ.1
  haveI := hZ.2
  have hSW := ArtinGaloisProofs.f6_65.weightAlgebra_isDomain_isIntegrallyClosed (D := D) b.c'
  haveI := hSW.1
  haveI := hSW.2
  refine (hS B D b.c').1.elim fun m hm => hm.elim fun eW => ?_
  have : CharZero (WeightIwasawaAlgebra D b.c') := charZero_SW b.c' eW
  have hfl := flat_mapCoeff (oW b.c') hmW eW
  intro T _ W
  haveI := W.fin
  haveI : FaithfulSMul (WeightIwasawaAlgebra D b.c') W.Z := (faithfulSMul_iff_algebraMap_injective _ _).2 W.inj
  haveI : IsDomain (Via W.bB) := show IsDomain W.bar from inferInstance
  refine ⟨?_, fun a ha => ?_⟩
  · haveI : IsIntegrallyClosed (Via W.bB) := show IsIntegrallyClosed W.bar from
      integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing W.Z)
    haveI : Module.Finite (WeightIwasawaAlgebra D b.c') (Via W.bB) := bar_finite (B := WeightIwasawaAlgebra D b.c') (Z := W.Z)
    have hinjT : Function.Injective (algebraMap (WeightIwasawaAlgebra D b.c') (Via W.bB)) := fun x y h =>
      W.inj (IsFractionRing.injective W.Z (FractionRing W.Z) (congrArg Subtype.val h))
    exact norm_core (oW b.c') hmW eW hN8 (Via W.bB) hinjT
  · haveI : Module.Flat (WeightIwasawaAlgebra D b.c') (Via (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) (oW b.c'))) := hfl
    exact includeLeft_mem_nonZeroDivisors (B := WeightIwasawaAlgebra D b.c') (T := Via W.bB) (S := Via (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) (oW b.c'))) a ha
