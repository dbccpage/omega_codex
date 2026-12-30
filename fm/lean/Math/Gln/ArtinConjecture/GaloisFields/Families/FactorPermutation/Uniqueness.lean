import Gln.ArtinConjecture.GaloisFields.Families.FactorPermutation.ActionOnPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LatticePermutationAction
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

variable {B : Base} {D : Datum B}

lemma gRes_bij (γ : AbsGaloisRat) (hγ : GalK D γ) : Function.Bijective (gRes D γ hγ) :=
  Algebra.IsAlgebraic.algHom_bijective (gRes D γ hγ).toRatAlgHom

def gE (γ : AbsGaloisRat) (hγ : GalK D γ) : D.K ≃+* D.K := RingEquiv.ofBijective (gRes D γ hγ) (gRes_bij γ hγ)

def pe (γ : AbsGaloisRat) (hγ : GalK D γ) (i : Fac D) : Fac D := (exists_fac (gE γ hγ) i).choose

lemma factorPerm_res_eq_comp (γ : AbsGaloisRat) (hγ : GalK D γ) (i : Fac D) : (pe γ hγ i).res = i.res.comp (gRes D γ hγ) :=
  (exists_fac (gE γ hγ) i).choose_spec

lemma eq_factorPerm_of_res_eq_comp (γ : AbsGaloisRat) (hγ : GalK D γ) (i j : Fac D) (h : j.res = i.res.comp (gRes D γ hγ)) :
    j = pe γ hγ i :=
  ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.res_injective (h.trans (factorPerm_res_eq_comp γ hγ i).symm)

lemma factorPerm_injective (γ : AbsGaloisRat) (hγ : GalK D γ) : Function.Injective (pe γ hγ) := by
  intro i i' h
  apply ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.res_injective
  have h2 := congrArg Fac.res h
  rw [factorPerm_res_eq_comp, factorPerm_res_eq_comp] at h2
  ext x
  obtain ⟨y, rfl⟩ := (gRes_bij γ hγ).2 x
  exact RingHom.congr_fun h2 y

def factorPermutation (γ : AbsGaloisRat) (hγ : GalK D γ) : Fac D ≃ Fac D :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (factorPerm_injective γ hγ))

def PP (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ) : AmbientWeightTensorSpace (WFb W0) ≃ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0) :=
  PiTensorProduct.reindex (Ql B.p) (fun _ : Fac D => TensorPowerDetModel (Ql B.p) D.N W0.m) (factorPermutation γ hγ).symm

lemma PP_tprod_eq_tprod_perm (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ) (m : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m) :
    PP W0 γ hγ (PiTensorProduct.tprod (Ql B.p) m) = PiTensorProduct.tprod (Ql B.p) (fun i => m (pe γ hγ i)) := by
  unfold PP
  exact PiTensorProduct.reindex_tprod (R := Ql B.p) (s := fun _ : Fac D => TensorPowerDetModel (Ql B.p) D.N W0.m) _ m

lemma isPermV_factorPermutationEquiv (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ) : IsPermV D W0 γ hγ (PP W0 γ hγ).toLinearMap := by
  intro m m' h
  rw [LinearEquiv.coe_coe, PP_tprod_eq_tprod_perm]
  congr 1
  funext i
  exact (h i (pe γ hγ i) (factorPerm_res_eq_comp γ hγ i)).symm

lemma perm_uniq (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ) (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0))
    (hP : IsPermV D W0 γ hγ P) : P = (PP W0 γ hγ).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro m
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe]
  refine (hP m (fun i => m (pe γ hγ i)) ?_).trans (PP_tprod_eq_tprod_perm W0 γ hγ m).symm
  intro i j hj
  rw [eq_factorPerm_of_res_eq_comp γ hγ i j hj]

end ArtinGaloisProofs.LatticePermutationAction
