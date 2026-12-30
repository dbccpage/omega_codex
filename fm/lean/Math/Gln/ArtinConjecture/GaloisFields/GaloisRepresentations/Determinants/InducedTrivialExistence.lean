import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.ArtinFamily
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialFamilyDeterminant
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

def one (m : ℕ) : AbsGaloisRat → GL (Fin m) ℂ := fun _ => 1

theorem artinRep_one (F : Fld) (m : ℕ) : ArtinRep F (one m) :=
  ⟨fun _ _ _ _ => (mul_one 1).symm, continuousOn_const⟩

theorem ofArtin_one_trivialFamily (F : Fld) [NumberField F] (m : ℕ) : OfArtin F (one m) (trivialFamily F m) := by
  refine ⟨rfl, fun v i hi => ⟨rfl, fun w g hg => rfl⟩, fun w hw c j _ _ _ => ?_, fun w hw => rfl⟩
  have h1 : ((1 : ℂ) = -1) = False := by norm_num
  have hr : (Polynomial.X - 1 : Polynomial ℂ).roots = {1} := by
    rw [← Polynomial.C_1, Polynomial.roots_X_sub_C]
  show Multiset.replicate m _ = _
  simp [one, Matrix.charpoly_one, Polynomial.roots_pow, hr, Multiset.nsmul_singleton, Multiset.map_replicate, h1]

theorem core (hM : Main) (hE : OpsEx) (hP : OpsProj) (hArt : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (F0 K0 : Fld) [NumberField F0] [NumberField K0] (hle : F0 ≤ K0)
    [Algebra F F0] [Algebra F0 F] [Algebra K K0] [Algebra K0 K]
    (hF : ∀ x : F, algebraMap F0 F (algebraMap F F0 x) = x) (hF' : ∀ x : F0, algebraMap F F0 (algebraMap F0 F x) = x)
    (hK : ∀ x : K, algebraMap K0 K (algebraMap K K0 x) = x) (hK' : ∀ x : K0, algebraMap K K0 (algebraMap K0 K x) = x)
    (hc : ∀ x : F, algebraMap K0 K (IntermediateField.inclusion hle (algebraMap F F0 x)) = algebraMap F K x)
    (m : ℕ) : ∃ φ1 : Fam F, Ind (trivialFamily K m) φ1 ∧ HasAutomorphicDeterminant r φ1 := by
  have hsan : LocalCorrespondence.LocalDataNonempty := hM.llc.2.1
  letI : Algebra F0 K0 := ArtinGalois.Top.alg hle
  letI : Algebra F K0 := ((algebraMap F0 K0).comp (algebraMap F F0)).toAlgebra
  haveI : IsScalarTower F F0 K0 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower F K0 K := IsScalarTower.of_algebraMap_eq fun x => (hc x).symm
  have hres : Res (trivialFamily K0 m) (trivialFamily K m) := res_trivialFamily hK' hK m
  have hIK : Ind (trivialFamily K m) (trivialFamily K0 m) := ArtinGaloisProofs.DegreeOneInductionRestriction.res_ind hK' hK hsan hres
  obtain ⟨θ0, hθ0⟩ := (hE a ε r hL F0 K0).2.1 (trivialFamily K0 m)
  obtain ⟨ρ0, hρ0, hθA, -⟩ := hArt F0 K0 hle m (one m) (trivialFamily K0 m) θ0 (artinRep_one K0 m) (ofArtin_one_trivialFamily K0 m) hθ0
  obtain ⟨f, A, hf1, hfs, hAf, hd1, hd2, hd3⟩ := artin_det_family_heckeCharacter hM hL hρ0 hθA
  obtain ⟨ψ, hψ⟩ := ((hE a ε r hL F0 F).1 θ0 θ0).2.2.2.2
  have hfr : Module.finrank F0 F = 1 :=
    finrank_eq_one (1 : F) one_ne_zero fun w => ⟨algebraMap F F0 w, by rw [Algebra.smul_def, mul_one, hF]⟩
  obtain ⟨g, hwbc, hex⟩ := hM.one F0 F hfr f hfs
  obtain ⟨φf, θg, hφf, hres2, hθg⟩ := hex a ε r hL
  have e := (hE a ε r hL F0 F0).2.2.2.2.2 f
  have hfi : IsLocallyIsomorphicFamily φf A := ((hM.comp a ε r hL F0 (single f) fun _ => hfs).2 φf ((e φf).2 hφf)).2.2.2 A ((e A).2 hAf)
  obtain ⟨e1, e2, e3⟩ := det_eq_of_family_iso hfi
  have hdets := res_dets hF' hF hsan hψ hres2 (fun v w => (hd1 v w).trans (e1 v w).symm)
    (fun w hw => (hd2 w hw).trans (e2 w hw).symm) (fun w hw => (hd3 w hw).trans (e3 w hw).symm)
  have hψ' : Res ψ θ0 := ArtinGaloisProofs.DegreeOneInductionRestriction.res_symm hF' hF hsan hE hP hL hψ
  have hIθ : Ind θ0 ψ := ArtinGaloisProofs.DegreeOneInductionRestriction.res_ind hF hF' hsan hψ'
  have hT0 : Ind (trivialFamily K0 m) ψ := ((hP F F0).2.2.2.2 K0 ψ θ0 (trivialFamily K0 m)).2 hθ0 hIθ
  have hTK : Ind (trivialFamily K m) ψ := ((hP F K0).2.2.2.2 K ψ (trivialFamily K0 m) (trivialFamily K m)).2 hIK hT0
  refine ⟨ψ, hTK, single g, θg, ?_, hθg, hdets.1, hdets.2.1, hdets.2.2⟩
  rw [hwbc.2.2.1, hf1]

theorem main (hM : Main) (hE : OpsEx) (hP : OpsProj) (hArt : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (m : ℕ) :
    ∃ φ1 : Fam F, Ind (trivialFamily K m) φ1 ∧ HasAutomorphicDeterminant r φ1 := by
  let σ : K →ₐ[ℚ] DworkFamily.St.Qb := IsAlgClosed.lift
  let τ : F →ₐ[ℚ] DworkFamily.St.Qb := σ.comp (IsScalarTower.toAlgHom ℚ F K)
  let K0 : Fld := σ.fieldRange
  let F0 : Fld := τ.fieldRange
  have hle : F0 ≤ K0 := by
    rintro _ ⟨y, rfl⟩
    exact ⟨algebraMap F K y, rfl⟩
  let eK : K ≃ₐ[ℚ] K0 := AlgEquiv.ofInjectiveField σ
  let eF : F ≃ₐ[ℚ] F0 := AlgEquiv.ofInjectiveField τ
  have : FiniteDimensional ℚ K0 := LinearEquiv.finiteDimensional eK.toLinearEquiv
  have : FiniteDimensional ℚ F0 := LinearEquiv.finiteDimensional eF.toLinearEquiv
  have : CharZero K0 := charZero_of_injective_algebraMap (algebraMap ℚ K0).injective
  have : CharZero F0 := charZero_of_injective_algebraMap (algebraMap ℚ F0).injective
  have : NumberField K0 := {}
  have : NumberField F0 := {}
  letI : Algebra K K0 := eK.toRingHom.toAlgebra
  letI : Algebra K0 K := eK.symm.toRingHom.toAlgebra
  letI : Algebra F F0 := eF.toRingHom.toAlgebra
  letI : Algebra F0 F := eF.symm.toRingHom.toAlgebra
  refine core hM hE hP hArt hL F0 K0 hle (fun x => eF.symm_apply_apply x) (fun x => eF.apply_symm_apply x)
    (fun x => eK.symm_apply_apply x) (fun x => eK.apply_symm_apply x) (fun x => ?_) m
  show eK.symm (IntermediateField.inclusion hle (eF x)) = algebraMap F K x
  rw [AlgEquiv.symm_apply_eq]
  exact Subtype.ext rfl

end ArtinGaloisProofs.TrivialFamilyDeterminant
