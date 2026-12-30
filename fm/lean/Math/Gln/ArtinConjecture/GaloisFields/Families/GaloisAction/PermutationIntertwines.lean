import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperators
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.FactorIdentities
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FactorPermutationIntertwines
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}

lemma Phi_alg (i : Fac D) (x : D.K) : Phi i (algebraMap D.K (FiniteAdeleRing (𝓞 D.K) D.K) x) = i.res x := rfl

lemma Phi_cont (i : Fac D) : Continuous (Phi i) := i.2.2.comp (RestrictedProduct.continuous_eval _)

lemma factorRingHom_adeleSingle (i : Fac D) (w : RamanujanSelberg.Pl D.K) (y : w.adicCompletion D.K) :
    Phi i (singleTerm₂ w y) = i.2.1 (Pi.single (M := fun v : RamanujanSelberg.Pl D.K => v.adicCompletion D.K) w y i.1.1) := rfl

lemma res_inj (j j' : Fac D) (h : j.res = j'.res) : j = j' := by
  have hP : Phi j = Phi j' := ringHom_eq _ _ (Phi_cont j) (Phi_cont j') (fun x => by rw [Phi_alg, Phi_alg, h])
  obtain ⟨⟨w, hw⟩, σ, hσ⟩ := j
  obtain ⟨⟨w', hw'⟩, σ', hσ'⟩ := j'
  have hww : w = w' := by
    by_contra hne
    have h1 := DFunLike.congr_fun hP (singleTerm₂ w 1)
    rw [factorRingHom_adeleSingle, factorRingHom_adeleSingle] at h1
    simp [Pi.single_eq_of_ne (Ne.symm hne)] at h1
  subst hww
  have hσσ : σ = σ' := by
    ext y
    have h1 := DFunLike.congr_fun hP (singleTerm₂ w y)
    rw [factorRingHom_adeleSingle, factorRingHom_adeleSingle] at h1
    simpa using h1
  subst hσσ
  rfl

lemma coefficient_rep_tprod (W0 : BasicWeightData D) (g : PadicGeneralLinearProduct D) (m : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m) :
    WeylModulePadicRepresentation (WFb W0) g (PiTensorProduct.tprod (Ql B.p) m) =
      PiTensorProduct.tprod (Ql B.p) (fun i => W0.ξ (embeddingFactorHom D i g) (m i)) :=
  PiTensorProduct.map_tprod _ _

lemma P_tprod (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ) (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0))
    (hP : IsPermV D W0 γ hγ P) (m : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m) :
    P (PiTensorProduct.tprod (Ql B.p) m) = PiTensorProduct.tprod (Ql B.p)
      (fun i => if h : ∃ j : Fac D, j.res = i.res.comp (gRes D γ hγ) then m h.choose else 0) := by
  refine hP m _ (fun i j hj => ?_)
  have h : ∃ j : Fac D, j.res = i.res.comp (gRes D γ hγ) := ⟨j, hj⟩
  rw [dif_pos h]
  have := res_inj _ _ (h.choose_spec.trans hj.symm)
  rw [this]

lemma key (W0 : BasicWeightData D) (γ : AbsGaloisRat) (hγ : GalK D γ)
    (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0))
    (v : FiniteAdelicGL₁₁ D) (ha : AdExtP D γ hγ a) (hP : IsPermV D W0 γ hγ P) (m : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m) :
    P (WeylModulePadicRepresentation (WFb W0) (pPart D v) (PiTensorProduct.tprod (Ql B.p) m)) =
      WeylModulePadicRepresentation (WFb W0) (pPart D (gA D a γ v)) (P (PiTensorProduct.tprod (Ql B.p) m)) := by
  have e1 := coefficient_rep_tprod W0 (pPart D v) m
  have e2 := P_tprod W0 γ hγ P hP (fun i => W0.ξ (embeddingFactorHom D i (pPart D v)) (m i))
  have e3 := P_tprod W0 γ hγ P hP m
  have e4 := coefficient_rep_tprod W0 (pPart D (gA D a γ v))
    (fun i => if h : ∃ j : Fac D, j.res = i.res.comp (gRes D γ hγ) then m h.choose else 0)
  rw [e1]
  refine e2.trans ?_
  refine Eq.trans ?_ (congrArg (WeylModulePadicRepresentation (WFb W0) (pPart D (gA D a γ v))) e3).symm
  refine Eq.trans ?_ e4.symm
  congr 1
  funext i
  split_ifs with h
  · rw [fac_eq γ hγ a ha i h.choose h.choose_spec v]
  · simp

end ArtinGaloisProofs.FactorPermutationIntertwines

theorem ArtinGalois.Fam.galVRep_holds : ArtinGalois.Fam.GalVRep := by
  unfold ArtinGalois.Fam.GalVRep
  intro B D W0 γ hγ a P v ha hP x
  have hL : P ∘ₗ ArtinGalois.Fam.WeylModulePadicRepresentation (ArtinGalois.Fam.WFb W0) (ArtinGalois.Fam.pPart D v) =
      ArtinGalois.Fam.WeylModulePadicRepresentation (ArtinGalois.Fam.WFb W0) (ArtinGalois.Fam.pPart D (ArtinGalois.Fam.gA D a γ v)) ∘ₗ P := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro m
    exact ArtinGaloisProofs.FactorPermutationIntertwines.key W0 γ hγ a P v ha hP m
  exact LinearMap.congr_fun hL x
