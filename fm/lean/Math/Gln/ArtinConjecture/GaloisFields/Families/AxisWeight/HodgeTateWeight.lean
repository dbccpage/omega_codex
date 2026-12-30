import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.NormOneUnits
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConjugateHodgeTateWeights
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Fam

theorem mem_P {B : Base} {D : Datum B} (A : F0 D) {P : Ideal Zb} (hO : ArtinGalois.Data.Over B.p P)
    (hS : ArtinGalois.Data.LieOverSamePlace A.Gv P A.Pv) :
    ∃ v : D.P, P.under (NumberField.RingOfIntegers D.F) = v.1.asIdeal := by
  haveI := hO.1
  haveI : FiniteDimensional ℚ D.kF := by unfold Datum.kF; infer_instance
  haveI : NumberField D.kF := NumberField.mk
  let pl : ∀ (K : Fld) [NumberField K], RamanujanSelberg.Pl K := fun K _ => ⟨P.under _, (CharactersWithLocalConditions.under_max K P).isPrime, CharactersWithLocalConditions.under_ne_bot K P⟩
  have hLv : P.under (NumberField.RingOfIntegers D.kk) = D.vv.asIdeal := by
    have e := same_mono A.hGv.1 hS
    unfold ArtinGalois.Data.LieOverSamePlace at e
    rw [e]; exact A.hPv.2
  obtain ⟨P0, -, -, h0⟩ := (PadicHodge.trans B.p).ind B.jp
  have hE : ArtinGalois.Data.LieOverSamePlace B.E P P0 := A.vp P P0 ⟨hO.1, hLv⟩ h0
  refine ⟨⟨pl D.F, ?_⟩, rfl⟩
  unfold Datum.P
  rw [if_pos A.usesPlaceSet]
  refine ⟨pl D.kF, ⟨P, hO.1, rfl, rfl⟩, ⟨pl B.E, ⟨P, hO.1, rfl, rfl⟩, fun x => ?_⟩, ⟨P, hO.1, rfl, hLv⟩⟩
  show x ∈ P.under _ ↔ _
  unfold ArtinGalois.Data.LieOverSamePlace at hE
  rw [hE]
  exact h0 _


theorem hodgeTate_weight_eX (ins : AutomorphicInputs) {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (hA : A.Ari η)
    (j0 : WeightGroup D →* A.Wax) (χ : Arith D) (hJ : A.IsWeightToAxisArtinMap j0) (hχ : χ.μ = η.comp j0) (P : Ideal Zb)
    (hO : ArtinGalois.Data.Over B.p P) (hS : ArtinGalois.Data.LieOverSamePlace A.Gv P A.Pv) (j : Qb →+* Ql B.p) (hj : DworkFamily.St.Ind j P) :
    DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j D.F P) (DworkFamily.St.pullbackToLocalGalois j (ArtinGalois.Fam.CharacterHodgeTateWeights.eX A η)) ∧
    DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j D.F P) (DworkFamily.St.pullbackToLocalGalois j (ArtinGalois.Fam.CharacterHodgeTateWeights.eX A η)) 1
      {(χ.m (j.comp (algebraMap D.F Qb)) : ℤ)} := by
  obtain ⟨v, hv⟩ := mem_P A hO hS
  let pt : WeilDeligneTheory.Pt := WeilDeligneTheory.Pt.mk D.F inferInstance v.1 P hO.1 hv
  let ν : AbsGaloisRat → (AutomorphyLiftingStatement.Ol B.p)ˣ := fun g => normOneUnit (η (A.xi g)) (norm_eta η hA.1 _)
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
  have cU : Continuous fun u : (v.1.adicCompletionIntegers D.F)ˣ =>
      ((u : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) :=
    continuous_subtype_val.comp Units.continuous_val
  have hχc : Continuous fun u => (χ.χ v u : Ql B.p) := by
    haveI : Finite (ArtinGalois.Fam.Emb (D := D) v.1) := emb_finite pt
    letI := Fintype.ofFinite (ArtinGalois.Fam.Emb (D := D) v.1)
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
    have b := bridge ins.llc A j0 hJ v P hO.1 hv hS j hj w u hu
    have e := χ.eq v u
    rw [hχ, MonoidHom.comp_apply, b] at e
    rw [normOneUnit_val, e, embeddingProductCharacter_val, ← hu]
    rfl
  obtain ⟨μ, cμ, hμ⟩ := mu_ex B.iC pt ν hν (EmbeddingProductCharacter pt χ.m) (χ.χ v) hχc (χ.fχ v) hform
  have blk := blk_prod (x := pt) hO.2 hj χ.m
  have c := LocalCoefficients.Gal.core (x := pt) hO.2 hj blk B.iC cμ hν hμ
  have eqρ : PadicHodge.localPullbackRep j (WeilDeligneTheory.r1 ν) = DworkFamily.St.pullbackToLocalGalois j (ArtinGalois.Fam.CharacterHodgeTateWeights.eX A η) := by
    funext γ
    apply Units.ext
    ext a b
    fin_cases a; fin_cases b
    simp [PadicHodge.localPullbackRep, DworkFamily.St.pullbackToLocalGalois, ArtinGalois.Fam.CharacterHodgeTateWeights.eX, AutomorphyLiftingStatement.gen, TensorProductLifting.dg, ν, normOneUnit_val]
    rfl
  rw [← eqρ]
  exact c.2

end ArtinGaloisProofs.ConjugateHodgeTateWeights
