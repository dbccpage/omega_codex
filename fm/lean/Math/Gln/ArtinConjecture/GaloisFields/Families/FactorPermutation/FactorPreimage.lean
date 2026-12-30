import Gln.ArtinConjecture.GaloisFields.Families.FactorPermutation.Uniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LatticePermutationAction
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

variable {B : Base} {D : Datum B}

def cv (W0 : BasicWeightData D) (t : Ql B.p) : ∀ k, TensorModelFactor (Ql B.p) D.N W0.m k := fun k =>
  match k with
  | .inl _ => (fun _ => (1 : Ql B.p) : Fin D.N → Ql B.p)
  | .inr _ => t

lemma semilinearTwist_factorVector_one (W0 : BasicWeightData D) (s : Ql B.p →+* Ql B.p) : sT s (cv W0 1) = cv W0 1 := by
  funext k
  rcases k with q | u
  · funext r
    simp [sT, cv]
  · simp [sT, cv]

lemma tprod_cv0 (W0 : BasicWeightData D) : PiTensorProduct.tprod (Ql B.p) (cv W0 0) = 0 :=
  MultilinearMap.map_coord_zero _ (Sum.inr ()) rfl

lemma N_pos : 0 < D.N := by
  have := B.h7
  simp only [Datum.N]
  omega

def tensorFactorFunctional (W0 : BasicWeightData D) : ∀ k, TensorModelFactor (Ql B.p) D.N W0.m k →ₗ[Ql B.p] Ql B.p := fun k =>
  match k with
  | .inl _ => LinearMap.proj (R := Ql B.p) (φ := fun _ : Fin D.N => Ql B.p) ⟨0, N_pos⟩
  | .inr _ => LinearMap.id

def Phi (W0 : BasicWeightData D) : TensorPowerDetModel (Ql B.p) D.N W0.m →ₗ[Ql B.p] Ql B.p :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra (Ql B.p) (Fin W0.m ⊕ Unit) (Ql B.p)).compLinearMap (tensorFactorFunctional W0))

lemma tensorFunctional_factorVector_one (W0 : BasicWeightData D) : Phi W0 (PiTensorProduct.tprod (Ql B.p) (cv W0 1)) = 1 := by
  rw [Phi, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  apply Finset.prod_eq_one
  intro k _
  rcases k with q | u <;> rfl

lemma tprod_ne (W0 : BasicWeightData D) :
    (PiTensorProduct.tprod (Ql B.p) fun _ : Fac D => PiTensorProduct.tprod (Ql B.p) (cv W0 1) :
      PiTensorProduct (Ql B.p) (fun _ : Fac D => TensorPowerDetModel (Ql B.p) D.N W0.m)) ≠ 0 := by
  have := Fintype.ofFinite (Fac D)
  intro h
  have h2 := congrArg (PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra (Ql B.p) (Fac D) (Ql B.p)).compLinearMap (fun _ => Phi W0))) h
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    map_zero] at h2
  simp [tensorFunctional_factorVector_one] at h2

lemma exists_factor_preimage_of_galoisMap {c : Coef B} {W0 : BasicWeightData D} {s : Ql B.p ≃ₐ[c.Ep] Ql B.p} {f : AmbientWeightTensorSpace (WFb W0) →+ AmbientWeightTensorSpace (WFb W0)}
    (hf : IsGalV c W0 s f) (j : Fac D) :
    ∃ σ : {σ : j.1.1.adicCompletion D.K →+* Ql B.p // Continuous σ}, (s : Ql B.p →+* Ql B.p).comp σ.1 = j.2.1 := by
  by_contra hne
  push Not at hne
  have h1 := hf.2 (fun _ => cv W0 1) (fun _ => cv W0 1) (fun w σ σ' _ => (semilinearTwist_factorVector_one W0 _).symm)
  have h2 := hf.2 (fun _ => cv W0 1) (fun i => if i = j then cv W0 0 else cv W0 1) (fun w σ σ' hs => by
    by_cases h : (⟨w, σ⟩ : Fac D) = j
    · subst h
      exact absurd hs (hne σ')
    · simp only [if_neg h]
      exact (semilinearTwist_factorVector_one W0 _).symm)
  rw [h1] at h2
  exact tprod_ne W0 (h2.trans (MultilinearMap.map_coord_zero
    (PiTensorProduct.tprod (Ql B.p) (s := fun _ : Fac D => TensorPowerDetModel (Ql B.p) D.N W0.m)) j (by simp [tprod_cv0])))

end ArtinGaloisProofs.LatticePermutationAction
