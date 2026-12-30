import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.TransportSurjective
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralContraction.HorizontalForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralContraction.HarmonicContraction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.ClassMap
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (contr complexify₂)
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
namespace ArtinGaloisProofs.HarmonicClassKunneth
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)

abbrev centralDirectionContraction : Matrix (Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) (Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) ℂ :=
  contr (centralDirectionData M.u.lie).a ⊗ₖ (1 : Matrix (ArtinGalois.ArchimedeanStandardDatum.δN M.l) (ArtinGalois.ArchimedeanStandardDatum.δN M.l) ℂ)

theorem x3_spec {i : ℕ} {y : M.u.M.Y} (hy : y ∈ ArtinGalois.HarmonicCochainModel.X3 M i) :
    (∀ p, M.u.i y p ∈ M.Zs) ∧ (∀ p : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l, p.1.card ≠ i → M.u.i y p = 0) ∧
      LocallySymmetricDeRham.IsIsotypicVector (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) M.u.M y := by
  simp only [ArtinGalois.HarmonicCochainModel.X3, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Submodule.mem_comap,
    Submodule.mem_pi] at hy
  refine ⟨fun p => hy.1.1 p (Set.mem_univ _), fun p hp => hy.1.2 p hp, fun k => ?_⟩
  have e := hy.2 k
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at e
  exact e

theorem harmonic_representative_degree {i : ℕ} {y : M.u.M.Y} {hr : M.u.M.Y →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M}
    (hh : AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr) (hy : y ∈ ArtinGalois.HarmonicCochainModel.X3 M i) : AutomorphicCohomology.HasFormDegree i (hr y) := fun x p hp => by
  have e2 : M.u.i y p = 0 := (x3_spec M hy).2.1 p hp
  have r : LocallySymmetricDeRham.Repr M.u.d.g (M.u.i y p) fun _ => 0 := ⟨0, by rw [e2, map_zero], fun _ => rfl⟩
  exact congrFun (LocallySymmetricDeRham.ArchimedeanCentralAction.reprUniq (hh.rep y p) r) x

theorem mem_lev {y : M.u.M.Y} (hp : ∀ p, M.u.i y p ∈ M.Zs) (hk : LocallySymmetricDeRham.IsIsotypicVector (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) M.u.M y) :
    y ∈ (Submodule.pi Set.univ fun _ => M.Zs).comap M.u.i ⊓
      ⨅ k : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K, LinearMap.ker (M.u.M.π k.1 - ((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ k : ℂ) • LinearMap.id) := by
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_pi, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  exact ⟨fun p _ => hp p, hk⟩

theorem centralContraction_harmonic {i : ℕ} {y : M.u.M.Y} {hr : M.u.M.Y →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M}
    (hh : AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr) (hy : y ∈ ArtinGalois.HarmonicCochainModel.X3 M i) :
    ∃ y' : M.u.M.Y, (∀ p, M.u.i y' p ∈ M.Zs) ∧ LocallySymmetricDeRham.IsIsotypicVector (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) M.u.M y' ∧
      hr y' = fun x => centralDirectionContraction M *ᵥ hr y x := by
  obtain ⟨hZ, -, hiso⟩ := x3_spec M hy
  exact harmonic_contraction_centralDirection (zP_mem_center M.u.lie) M.u.w M.u.d.g M.u.harm hh (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) M.Zs (M.u.spectralCorrespondence₂.irr _ _ M.cor).1 hZ hiso

theorem centralContraction_mulVec_eq_zero (hIn : CuspidalCohomologyHypothesesFlath) (hHF : HarmonicRepIsForm) {i : ℕ} {y : M.u.M.Y} {hr : M.u.M.Y →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M}
    (hh : AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr) (hy : y ∈ ArtinGalois.HarmonicCochainModel.X3 M i) (τ : ArtinGalois.HarmonicCochainModel.Frm' M)
    (hτ : ∀ x, centralDirectionContraction M *ᵥ τ x = 0) (hex : AutomorphicCohomology.IsExactForm M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) ((-1 : ℂ) • τ + hr y)) :
    ∀ x, centralDirectionContraction M *ᵥ hr y x = 0 := by
  obtain ⟨⟨⟨-, -, -, -, -, hCohN, -⟩, -, hCusp, -⟩, -⟩ := hIn
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := id AutomorphicCohomology.deRhamInputs_holds
  obtain ⟨oL, cL, kL, -⟩ := hCohN AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds D.K M.n M.l M.u M.L M.S0 M.hLev
  obtain ⟨C, F, hCu⟩ := hCusp AutomorphicCohomology.graysonHeightProperties_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 D.K M.n M.u.d M.u.lie
  obtain ⟨y', hp', hk', he⟩ := centralContraction_harmonic M hh hy
  obtain ⟨β, hβ, hd⟩ := hex
  have hF := hHF M hr hh y' (mem_lev M hp' hk')
  have hE : AutomorphicCohomology.IsExactForm M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (hr y') :=
    exact_contraction_of_exact (zP_mem_center M.u.lie) hFlow hCalc M.u.w M.u.groupStructure₃ M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (Real.log 2)
      (Real.log_pos one_lt_two).ne' (exp_zP_log_two_mem_lattice M.l M.u) (W_exp_zP_log_two_eq_one M.l M.u M.Wl M.hWl) β (hr y') hβ hF (hh.cl y').1
      (fun x => by rw [he]; exact contr_kronecker_mulVec_twice_eq_zero _ _)
      (fun x => by
        rw [hd, he, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul, hτ x, smul_zero, zero_add])
  have h0 : y' = 0 :=
    (AutomorphicCohomology.harmonicCuspFormsInject_holds AutomorphicCohomology.deRhamInputs_holds _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) M.u.w M.u.groupStructure₃ M.u.d.g M.u.M M.u.i M.u.symmetricSpaceStructure
      M.u.harm hr hh (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (AutomorphicCohomology.KfN D.K M.n) M.n C hCu.dec oL kL _ hk').1 hE
  intro x
  have e := congrFun he x
  rw [h0, map_zero] at e
  exact e.symm

end ArtinGaloisProofs.HarmonicClassKunneth

theorem ArtinGalois.HarmonicFormComparison.classKunnethOfSurjective_holds : ArtinGalois.HarmonicFormComparison.ClassKunnethOfSurjective := by
  unfold ArtinGalois.HarmonicFormComparison.ClassKunnethOfSurjective
  intro hRep _ hCP hSurj hHF
  unfold ArtinGalois.HarmonicFormComparison.ClassTransportKunneth
  intro B D j wt V _ _ σ ρi U Uw S f A hn M ι ev Yf tw i clR hr d cl hP y hy hx
  obtain ⟨hP0, hcl, hd, hclF⟩ := hP
  obtain ⟨hH, -, hwt, hι, hev, hY, htw, hch, hhr⟩ := hP0
  obtain ⟨x, hx⟩ := hx
  obtain ⟨-, hd0, hhor, hform, -⟩ := Classical.epsilon_spec
    (hRep D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl
      ⟨⟨hH, hn, hwt, hι, hev, hY, htw, hch, hhr⟩, hcl, hd, hclF⟩ x)
  unfold ArtinGalois.HarmonicFormComparison.HarmonicComparisonMap at hx
  set ω := (Classical.epsilon (RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl x) : Om D j ρi U i)
  obtain ⟨hZ, -, hiso⟩ := ArtinGaloisProofs.HarmonicClassKunneth.x3_spec M hy
  have hFy := hHF M hr hhr y (ArtinGaloisProofs.HarmonicClassKunneth.mem_lev M hZ hiso)
  have hDy := ArtinGaloisProofs.HarmonicClassKunneth.harmonic_representative_degree M hhr hy
  have hDω : AutomorphicCohomology.HasFormDegree i (TfQ M ι ev Yf tw i (ω : Alt D V i)) := fun z p hp => by
    simp only [TfQ, LinearMap.coe_mk, AddHom.coe_mk]
    exact dif_neg hp
  have hcω : AutomorphicCohomology.dExt M.u.w (TfQ M ι ev Yf tw i (ω : Alt D V i)) = 0 := by
    rw [← hch d hd i ω, hd0, Submodule.coe_zero, map_zero]
  have hadd : AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) ((-1 : ℂ) • TfQ M ι ev Yf tw i (ω : Alt D V i) + hr y) ∧
      AutomorphicCohomology.dExt M.u.w ((-1 : ℂ) • TfQ M ι ev Yf tw i (ω : Alt D V i) + hr y) = 0 := by
    obtain ⟨hlin, -⟩ := AutomorphicCohomology.deRhamInputs_holds.2.2.1 _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) M.u.w M.u.groupStructure₃ M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L)
    obtain ⟨h1, h2, -⟩ := hlin _ _ (-1 : ℂ) hform hFy
    exact ⟨h1, by rw [h2, hcω, (hhr.cl y).1, smul_zero, add_zero]⟩
  have hDs : AutomorphicCohomology.HasFormDegree i ((-1 : ℂ) • TfQ M ι ev Yf tw i (ω : Alt D V i) + hr y) := fun z p hp => by
    rw [Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, hDω z p hp, hDy z p hp, smul_zero, add_zero]
  have hex : AutomorphicCohomology.IsExactForm M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) ((-1 : ℂ) • TfQ M ι ev Yf tw i (ω : Alt D V i) + hr y) := by
    refine (hcl.ker _ hadd.1 hDs hadd.2).1 ?_
    rw [hcl.lin _ _ (-1) hform hDω hcω hFy hDy (hhr.cl y).1, hx, map_neg, map_one, neg_one_smul, neg_add_cancel]
  have hz := ArtinGaloisProofs.HarmonicClassKunneth.centralContraction_mulVec_eq_zero M hH.1 hHF hhr hy _ (ArtinGaloisProofs.HarmonicClassKunneth.TfQ_horizontal_of_kills_centralDirection hY hι ω hhor) hex
  obtain ⟨η, hη⟩ := hSurj D j wt σ ρi U Uw S f A M ι ev Yf tw hr ⟨hH, hn, hwt, hι, hev, hY, htw, hch, hhr⟩ i (hr y)
    ⟨⟨hFy.1.eqK, fun γ hγ z => by rw [Subgroup.mem_bot.1 hγ, one_mul], hFy.1.lev⟩, hFy.2⟩ hDy
  refine ⟨η, Submodule.mem_inf.2 ⟨?_, fun X m c hX => ?_⟩, hη⟩
  · exact (hCP D j wt σ ρi U Uw S f A hn hH M hwt ι ev Yf tw hι hev hY htw hch i clR hr hcl hhr η).2 ⟨y, hy, hη⟩
  · exact ArtinGaloisProofs.HarmonicClassKunneth.form_eq_zero_of_smul_zV hY hι hev htw η (fun z => by rw [hη]; exact hz z) X m c hX
