import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterAboveP.Statement
import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.EtaSmallPlaces
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SmallPlaceUnits
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Fam ArtinGaloisProofs.ConjugateHodgeTateWeights

theorem eta_inv (ins : AutomorphicInputs) {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (hA : A.Ari η)
    (K1 : Fld) [NumberField K1] (hk : D.kF ≤ K1)
    (j0 : WeightGroup D →* A.Wax) (χ : Arith (D.noR K1 hk)) (hJ : A.IsWeightToAxisArtinMap j0) (hχ : χ.μ = η.comp j0) (v : (D.noR K1 hk).P)
    (P : Ideal Zb)
    (hP : P.IsMaximal) (hv : P.under (NumberField.RingOfIntegers D.F) = v.1.asIdeal) (hp : (B.p : Zb) ∈ P)
    (hS : ArtinGalois.Data.LieOverSamePlace A.Gv P A.Pv) (j : Qb →+* Ql B.p) (hj : DworkFamily.St.Ind j P) :
    ∃ (ρ2 : PadicHodge.LRep B.p 1) (r : PadicHodge.Γ B.p → Matrix (Fin 1) (Fin 1) (Ql B.p)),
      PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j D.F P) ρ2 r 0 ∧
      (∀ γ, (ρ2 γ).val 0 0 = ((η (A.xi (DworkFamily.St.res j γ)) : Ql B.p))⁻¹) ∧
      ∀ γ (hw : DworkFamily.St.res j γ ∈ (WeilDeligneTheory.Pt.mk D.F inferInstance v.1 P hP hv).W), DworkFamily.St.res j γ ∈ WeilDeligneTheory.LocalInertiaGroup D.F P →
        ∀ u : (v.1.adicCompletionIntegers D.F)ˣ,
          ((u : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) =
            (WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk D.F inferInstance v.1 P hP hv) ⟨DworkFamily.St.res j γ, hw⟩ : v.1.adicCompletion D.F) →
          r γ 0 0 = ((χ.χ v u : (Ql B.p)ˣ) : Ql B.p)⁻¹ := by
  let pt : WeilDeligneTheory.Pt := WeilDeligneTheory.Pt.mk D.F inferInstance v.1 P hP hv
  have hO : ArtinGalois.Data.Over B.p P := ⟨hP, hp⟩
  let ν : AbsGaloisRat → (AutomorphyLiftingStatement.Ol B.p)ˣ := fun g => normOneUnit (η (A.xi g)) (norm_eta η hA.1 _)
  have nv : ∀ g, ((ν g : AutomorphyLiftingStatement.Ol B.p) : Ql B.p) = (η (A.xi g) : Ql B.p) := fun g => normOneUnit_val _ _
  let ν' : AbsGaloisRat → (AutomorphyLiftingStatement.Ol B.p)ˣ := fun g => (ν g)⁻¹
  have nv' : ∀ g, ((ν' g : AutomorphyLiftingStatement.Ol B.p) : Ql B.p) = (η (A.xi g) : Ql B.p)⁻¹ := fun g => by
    rw [← nv]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Subring.coe_one]
  have sub : ∀ g ∈ pt.D, g ∈ Gal (D.kF ⊔ A.M) := fun g hg => dec_sub A hO hg.1 hg.2
  have hν : TensorProductLifting.IsCh pt.D ν := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · apply Units.ext; apply Subtype.ext
      show (η (A.xi (a * b)) : Ql B.p) = (η (A.xi a) : Ql B.p) * η (A.xi b)
      rw [← Units.val_mul, ← map_mul]
      congr 2
      show Multiplicative.ofAdd (A.a (a * b)) = Multiplicative.ofAdd (A.a a) * Multiplicative.ofAdd (A.a b)
      rw [A.isW.hom a (sub a ha) b (sub b hb)]; rfl
    · show ContinuousOn (fun g => (η (Multiplicative.ofAdd (A.a g)) : Ql B.p)) pt.D
      exact hA.1.comp_continuousOn (continuous_ofAdd.comp_continuousOn (A.isW.cont.mono sub))
  have hν' : TensorProductLifting.IsCh pt.D ν' := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · show (ν (a * b))⁻¹ = (ν a)⁻¹ * (ν b)⁻¹
      rw [hν.1 a ha b hb, mul_inv]
    · have e : (fun g => ((ν' g : AutomorphyLiftingStatement.Ol B.p) : Ql B.p)) = fun g => (((ν g : AutomorphyLiftingStatement.Ol B.p) : Ql B.p))⁻¹ :=
        funext fun g => by rw [nv', nv]
      rw [e]
      exact hν.2.inv₀ fun g _ => by rw [nv]; exact Units.ne_zero _
  have cU : Continuous fun u : (v.1.adicCompletionIntegers D.F)ˣ =>
      ((u : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) :=
    continuous_subtype_val.comp Units.continuous_val
  have hχc : Continuous fun u => (χ.χ v u : Ql B.p) := by
    haveI : Finite (ArtinGalois.Fam.Emb (D := D.noR K1 hk) v.1) := emb_finite pt
    letI := Fintype.ofFinite (ArtinGalois.Fam.Emb (D := D.noR K1 hk) v.1)
    have e : ∀ u, (χ.χ v u : Ql B.p) = (χ.μ (QuotientGroup.mk (atv v u)) : Ql B.p) *
        (∏ σ : ArtinGalois.Fam.Emb (D := D) v.1,
          σ.1 ((u : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) ^
            (-(χ.m σ.res : ℤ)))⁻¹ := fun u => by
      have e0 := χ.eq v u
      rw [finprod_eq_prod_of_fintype] at e0
      have n0 : (∏ σ : ArtinGalois.Fam.Emb (D := D) v.1,
          σ.1 ((u : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) ^
            (-(χ.m σ.res : ℤ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ (by
          have := u.ne_zero
          intro h0; apply this; apply Subtype.ext
          exact (map_eq_zero σ.1).1 h0)
      rw [e0]
      field_simp
      rfl
    simp_rw [e]
    refine Continuous.mul ?_ (Continuous.inv₀ ?_ ?_)
    · exact χ.cμ.comp (continuous_quot_mk.comp (continuous_mulSingle v |>.comp continuous_id))
    · exact continuous_finsetProd _ fun σ _ => (σ.2.comp cU).zpow₀ _ fun u => Or.inl (by
        intro h0; apply u.ne_zero; apply Subtype.ext; exact (map_eq_zero σ.1).1 h0)
    · intro u
      exact Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ (by
        intro h0; apply u.ne_zero; apply Subtype.ext; exact (map_eq_zero σ.1).1 h0)
  have hform : ∀ w : pt.W, (w : AbsGaloisRat) ∈ WeilDeligneTheory.LocalInertiaGroup pt.k pt.P → ∀ u : (pt.v.adicCompletionIntegers pt.k)ˣ,
      ((u : pt.v.adicCompletionIntegers pt.k) : pt.K) = (WeilDeligneTheory.weilReciprocityMap pt w : pt.K) →
        ((ν w : AutomorphyLiftingStatement.Ol B.p) : Ql B.p) = χ.χ v u * EmbeddingProductCharacter pt χ.m (WeilDeligneTheory.weilReciprocityMap pt w) := by
    intro w _ u hu
    have b := bridge ins.llc A j0 hJ v P hP hv hS j hj w u hu
    have e := χ.eq v u
    have e2 : (χ.μ (QuotientGroup.mk (atv v u)) : Ql B.p) = (η (A.xi w) : Ql B.p) := by
      have := congrArg (fun f => ((f (QuotientGroup.mk (atv v u)) : (Ql B.p)ˣ) : Ql B.p)) hχ
      simp only at this
      rw [this]; exact congrArg (fun z => ((η z : (Ql B.p)ˣ) : Ql B.p)) b
    rw [e2] at e
    rw [normOneUnit_val, e, embeddingProductCharacter_val, ← hu]
    rfl
  obtain ⟨μ, cμ, hμ⟩ := mu_ex B.iC pt ν hν (EmbeddingProductCharacter pt χ.m) (χ.χ v) hχc (χ.fχ v) hform
  have blk := (blk_prod (x := pt) hp hj χ.m).inv
  have cμ' : Continuous ⇑(μ⁻¹) := show Continuous fun y => (μ y)⁻¹ from cμ.inv
  have c := LocalCoefficients.Gal.core (x := pt) hp hj blk B.iC cμ' hν' (fun w => by
    rw [nv', ← nv, hμ w, mul_inv]
    congr 1
    show _ = B.iC.symm (((μ (WeilDeligneTheory.weilReciprocityMap pt w))⁻¹ : ℂˣ) : ℂ)
    rw [Units.val_inv_eq_inv_val, map_inv₀])
  refine ⟨PadicHodge.localPullbackRep j (WeilDeligneTheory.r1 ν'), _, c.1, fun γ => ?_, fun γ hw hI u hu => ?_⟩
  · rw [← nv']
    simp [PadicHodge.localPullbackRep, AutomorphyLiftingStatement.gen, TensorProductLifting.dg]
    rfl
  · show (WeilDeligneTheory.subgroupExtendByZero₃ (fun w => (LocalCoefficients.Gal.wdOf B.iC pt μ⁻¹ cμ').ρ w) (PadicHodge.res j γ)) 0 0 = _
    have hw' : (PadicHodge.res j) γ ∈ WeilDeligneTheory.WW pt.k pt.P := hw
    have ee : WeilDeligneTheory.subgroupExtendByZero₃ (fun w => (LocalCoefficients.Gal.wdOf B.iC pt μ⁻¹ cμ').ρ w) (PadicHodge.res j γ) =
        (LocalCoefficients.Gal.wdOf B.iC pt μ⁻¹ cμ').ρ ⟨_, hw'⟩ := dif_pos hw'
    rw [ee, LocalCoefficients.Gal.wdOf_val]
    have h1 := hμ ⟨_, hw⟩
    have h2 := hform ⟨_, hw⟩ hI u hu
    rw [h1] at h2
    have hA0 : ((EmbeddingProductCharacter pt χ.m (WeilDeligneTheory.weilReciprocityMap pt ⟨_, hw⟩) : (Ql B.p)ˣ) : Ql B.p) ≠ 0 := Units.ne_zero _
    have h3 : B.iC.symm ((μ (WeilDeligneTheory.weilReciprocityMap pt ⟨_, hw⟩) : ℂˣ) : ℂ) = χ.χ v u := mul_right_cancel₀ hA0 h2
    show B.iC.symm (((μ (WeilDeligneTheory.weilReciprocityMap pt ⟨_, hw⟩))⁻¹ : ℂˣ) : ℂ) = _
    rw [Units.val_inv_eq_inv_val, map_inv₀, h3]

end ArtinGaloisProofs.SmallPlaceUnits
