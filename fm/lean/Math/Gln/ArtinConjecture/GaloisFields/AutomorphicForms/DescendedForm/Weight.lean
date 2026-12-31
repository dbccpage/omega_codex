import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.ParametersAtInfinity

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescendedFormWeight
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
open ArtinGalois.Fam.CuspidalInduction

theorem par_desc [CanP] (hI : AutomorphicInputs) (hT : BaseChangeTowerProperties) (hd : DescentsExistUnique) (h1 : CompositumCyclicOfDegreeP) (h2 : PHk) (h3 : NotInvariantOfWeights)
    (h4 : CuspidalInduction.InducedFormUnramifiedAwayFromP) {B : Base} {D : Datum B} (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ} (hη : A.Ari η)
    {k : (Qb →+* Ql B.p) → ℤ} (hk : WtK A η k)
    (hk3 : ∀ g ∈ Gal D.kF, A.ω g = 1 → A.cc g ≠ 0 → ∃ τ, k (τ.comp (g : Qb →+* Qb)) ≠ k τ)
    {K1 : Fld} [NumberField K1] (hK : A.Mid K1) {φ1 : RamanujanSelberg.G K1 B.p → ℂ} (hD : A.IsDescE η K1 φ1)
    (σ0 : Qb →+* Ql B.p) :
    HasEmbeddingParameter ((B.iC.toRingHom.comp σ0).comp (algebraMap K1 Qb)) φ1
      (Finset.univ.val.map fun a => ((2 * k (σ0.comp (A.t a : Qb →+* Qb)), 0) : ℤ × ℂ)) := by
  by_cases hω : ∀ g ∈ Gal K1, A.ω g = 1
  · obtain ⟨φ, hφ, hP⟩ := main A hI h1 h2 h3 h4 hη hk hk3 hK hω
    have hSp : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ1 := (hd B D A η hη K1 hK).2.1 φ φ1 hφ hD
    intro w hw
    have h5 := hP σ0 w hw
    simp only [ArtinGalois.Aut.HasComplexLocalParameter] at h5 ⊢
    rw [← hSp]
    exact h5
  · push Not at hω
    obtain ⟨s, hs, hs1⟩ := hω
    obtain ⟨K2, nf, hK2, hC, mem⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_quad A hK hs ((A.ωpm s).resolve_left hs1)
    have le : K1 ≤ K2 := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup K1]
      exact (IntermediateField.fixedField_le fun g hg => ((mem g).1 hg).1).trans
        (InfiniteGalois.fixedField_fixingSubgroup K2).le
    obtain ⟨φ, hφ, hP⟩ := main A hI h1 h2 h3 h4 hη hk hk3 hK2 fun g hg => ((mem g).1 hg).2
    have hbc := ArtinGaloisProofs.DescentsExistUnique.baseChange_of_omega_trivial A hη hK le mem hD hφ
    have := ArtinGaloisProofs.DescentsExistUnique.tc A hK
    exact ((hT B K1 K2 B.p B.fp.out.pos (.single ⟨2, hC⟩) φ1 φ hbc).2.1 le _ _).2 (hP σ0)

theorem descended_form_weight : ArtinGalois.Fam.DescentsToralLevelZero.DescentWeightReduction := by
  unfold ArtinGalois.Fam.DescentsToralLevelZero.DescentWeightReduction ArtinGalois.Fam.DescentsToralLevelZero.DescentWeightOfCharacterWeights ArtinGalois.Fam.DescentsToralLevelZero.PWt
  intro h1 h2 h3 h4 hWt _ hI hT _ hd B D A η hη _ _ K1 _ hK φ1 hD j χ hj hχ
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := hWt B D A η hη
  let χ' : Arith D :=
    { μ := χ.μ
      δ := 1
      cμ := χ.cμ
      cδ := continuous_const
      fδ := IsOfFinOrder.one
      χ := χ.χ
      fχ := χ.fχ
      m := χ.m
      m0 := χ.m0
      eq := χ.eq }
  have key : ∀ (e : K1 →+* ℂ) (τ : D.F →+* Ql B.p),
      (D.noR K1 hK.1.1).Above (pe (D := D.noR K1 hK.1.1) e) τ → HasEmbeddingParameter e φ1 (parOf (lamOf χ') τ) := by
    intro e τ hA
    obtain ⟨σ0, rfl⟩ := exists_lift (B := B) e
    have hEK : B.E ≤ K1 := le_trans le_sup_left hK.1.1
    have hFK : D.F ≤ K1 := le_trans le_sup_right hK.1.1
    have hE : ∀ x ∈ B.E, σ0 x = B.jp x := fun x hx => by
      have h5 : B.iC.symm (B.iC (σ0 x)) = B.jp x := RingHom.congr_fun hA.2 (⟨x, hx⟩ : B.E)
      rwa [RingEquiv.symm_apply_apply] at h5
    have hF : ∀ x : D.F, σ0 (x : Qb) = τ x := fun x => by
      have h5 : B.iC.symm (B.iC (σ0 (x : Qb))) = τ x := RingHom.congr_fun hA.1 x
      rwa [RingEquiv.symm_apply_apply] at h5
    rw [← wt_count A χ' (fun σ hσ => hk4 j χ' hj hχ σ hσ) hE hF]
    exact par_desc hI hT hd h1 h2 h3 h4 A hη ⟨hk1, hk2⟩ hk3 hK hD σ0
  intro w hw τ
  exact ⟨fun hA => (key _ τ hA w hw).1 rfl, fun hA => (key _ τ hA w hw).2 rfl⟩

end ArtinGaloisProofs.DescendedFormWeight

theorem ArtinGalois.Fam.DescentsToralLevelZero.descentWeightReduction_holds : ArtinGalois.Fam.DescentsToralLevelZero.DescentWeightReduction := ArtinGaloisProofs.DescendedFormWeight.descended_form_weight
