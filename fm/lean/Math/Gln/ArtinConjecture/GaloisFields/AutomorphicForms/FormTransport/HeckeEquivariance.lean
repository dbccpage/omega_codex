import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.HeckeOperatorForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.CentralDirectionExponent
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.FrameCalculus
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.FormTransportHeckeEquivariance
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

section hk
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)} {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D}

theorem TfQ_mul_twist_comm (tw tw' : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ) (i : ℕ) (η : Alt D V i)
    (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (p : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) :
    TfQ M ι ev Yf tw i η x p * tw' x = TfQ M ι ev Yf tw' i η x p * tw x := by
  show (if h : p.1.card = i then _ else _) * _ = (if h : p.1.card = i then _ else _) * _
  split_ifs <;> ring

theorem TfQ_eq_zero_of_twist_ne_zero {tw tw' : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ} (hne : ∀ x, tw x ≠ 0) (i : ℕ) (η : Alt D V i)
    (h : TfQ M ι ev Yf tw i η = 0) : TfQ M ι ev Yf tw' i η = 0 := by
  funext x p
  have e := TfQ_mul_twist_comm (ι := ι) (ev := ev) (Yf := Yf) tw tw' i η x p
  rw [h] at e
  exact (mul_eq_zero.1 (e.symm.trans (zero_mul _))).resolve_right (hne x)

theorem tw_ne (s : ℝ) (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ)
    (htw : ∀ x, tw x = (((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm x))) ^ s : ℝ) : ℂ))
    (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) : tw x ≠ 0 := by
  rw [htw]
  exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _) s).ne'

theorem degr_TfQ (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ) (i : ℕ) (η : Alt D V i) :
    AutomorphicCohomology.HasFormDegree i (TfQ M ι ev Yf tw i η) := fun _ _ h => dif_neg h

end hk

theorem hecke_operator_on_form_representative {B : Base} {D : Datum B} {j : DworkFamily.St.Qb →+* ℂ} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
    {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}
    {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {wt : (D.K →+* ℂ) → Fin D.N → ℤ}
    {U : Subgroup (FiniteAdelicGL₁₁ D)} (hU : U = ArithmeticGroupCohomology.prodGL Uw)
    (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k))
    (hI : IsStandardIdentification j M ι) (ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)) (Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D)
    (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ) (htwok : IsRealPowerOfAbsDet M tw)
    {d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)} (hd : IsChevalleyEilenbergOnForms D j ρi U d) (i : ℕ)
    (p : {v // v ∉ M.S0} × Fin (M.n + 1)) (hw : Uw p.1.1 = SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin D.N))
    (ω : Om D j ρi U i) (h0 : d i ω = 0)
    (hh : ∀ (X : Fin i → ComplexLieAlgebraCoordinates D) m (c : ℂ), X m = c • zV D j → (ω : Alt D V i) X = 0)
    (hF : AutomorphicCohomology.IsEquivariantForm M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (TfQ M ι ev Yf tw i ω))
    (v : Alt D V i) (hv : IsHeckeImageCochain D U (ArithmeticGroupCohomology.localToAdelicGL p.1.1 (UnitaryTraceFormula.tk p.1.1 D.N (p.2.val + 1))) (ω : Alt D V i) v) :
    TfQ M ι ev Yf tw i v = AutomorphicCohomology.heckeActionForm (M.a'.op (MvPolynomial.X p)) (TfQ M ι ev Yf tw i ω) := by
  obtain ⟨s, htw⟩ := htwok
  by_cases hne : TfQ M ι ev Yf tw i (ω : Alt D V i) = 0
  · let tw' : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ :=
      fun x => (((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm x))) ^ (M.l.ex / 2) : ℝ) : ℂ)
    have z : TfQ M ι ev Yf tw' i (ω : Alt D V i) = 0 := TfQ_eq_zero_of_twist_ne_zero (tw_ne s tw htw) i _ hne
    have hF' : AutomorphicCohomology.IsEquivariantForm M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (TfQ M ι ev Yf tw' i ω) := by
      rw [z]; rw [hne] at hF; exact hF
    have h := TfQ_hecke_operator_eq_heck_TfQ hU hI ev Yf tw' (fun _ => rfl) p hw i ω hF' v hv
    rw [z] at h
    have z0 : AutomorphicCohomology.heckeActionForm (M.a'.op (MvPolynomial.X p)) (0 : ArtinGalois.HarmonicCochainModel.Frm' M) = 0 := by
      funext x
      exact congrFun (map_zero (ArithmeticGroupCohomology.transl _ (M.a'.op (MvPolynomial.X p)))) x.2
    rw [z0] at h
    rw [hne, z0]
    exact TfQ_eq_zero_of_twist_ne_zero (tw_ne _ tw' fun _ => rfl) i v h
  · have hs := pin hwt hE ha hI ev Yf tw s htw hd ω h0 hh hF hne
    subst hs
    exact TfQ_hecke_operator_eq_heck_TfQ hU hI ev Yf tw htw p hw i ω hF v hv

theorem _root_.ArtinGalois.HarmonicFormComparison.classGenEigenOfInjective_holds : ArtinGalois.HarmonicFormComparison.ClassGenEigenOfInjective := by
  unfold ArtinGalois.HarmonicFormComparison.ClassGenEigenOfInjective ArtinGalois.HarmonicFormComparison.ClassTransportGenEigenspace
  intro hRep hWd hInj hAdd B D j wt V _ _ σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP x
  have hInj' := hInj D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP
  have hAdd' := hAdd D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP
  have hRep' := hRep D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP
  have hWd' := hWd D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP
  obtain ⟨⟨⟨-, hwt, hext, hLev0, -, -, -, -⟩, -, ha, hI, -, -, htw, hch, -⟩, hCl, hd, -, -, -, hHk⟩ := hP
  have hLev := hLev0
  obtain ⟨⟨hmem, -⟩, -, hKO, -, -⟩ := hLev
  have hU : U = ArithmeticGroupCohomology.prodGL Uw := SetLike.ext fun g => by
    rw [hmem, ArtinGaloisProofs.l1a.mem_prod]
    refine forall_congr' fun w => ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨h, hh, e⟩
    rwa [show ArithmeticGroupCohomology.localComponentGL w g = h from Units.ext e.symm]
  let EE : HcV D U σ i → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i := HarmonicComparisonMap j σ ρi U M ι ev Yf tw d i cl clR
  have hadd1 : ∀ a b, EE (a + b) = EE a + EE b := fun a b => by
    have h := hAdd' 1 a b
    rw [one_smul, map_one, one_smul] at h
    exact h
  have hE0 : EE 0 = 0 := by
    have h := hadd1 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  let E : HcV D U σ i →+ AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i := AddMonoidHom.mk' EE hadd1
  have hsmul : ∀ (c : ℂ) y, E (c • y) = algebraMap ℂ M.T c • E y := fun c y => by
    have h := hAdd' c y 0
    rw [add_zero] at h
    exact h.trans ((congrArg (_ + ·) hE0).trans (add_zero _))
  have hS : ∀ v, v ∉ M.S0 ↔ v ∉ S := fun v => by rw [← Finset.mem_coe, M.hS0]
  let Op : {v // v ∉ M.S0} × Fin (M.n + 1) → (HcV D U σ i →ₗ[ℂ] HcV D U σ i) := fun p =>
    CohomologyEndomorphism₂ D U σ (ArtinGaloisProofs.c1.opF D U σ (ArtinGaloisProofs.c1.standardHeckeOperator D p.1.1 (p.2.val + 1))
      (hU ▸ ArtinGaloisProofs.c1.standardHeckeOperator_hecke D Uw p.1.1 (hKO _ ((hS _).1 p.1.2)) (p.2.val + 1))) i
  have hop : ∀ p y, E (Op p y) = (MvPolynomial.X p : M.T) • E y := by
    intro p y
    have hKw : Uw p.1.1 = RamanujanSelberg.KO p.1.1 D.N := hKO _ ((hS _).1 p.1.2)
    have hk := ArtinGaloisProofs.c1.isHk_standardHeckeOperator D U Uw hU p.1.1 hKw (p.2.val + 1) σ
    obtain ⟨F, hFr, hFo, hFd, -⟩ := ArtinGalois.HarmonicFormComparison.chainH_holds D j wt σ ρi hwt hext U Uw S hLev0 _ _ hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := Classical.epsilon_spec (hRep' y)
    let ω : Om D j ρi U i := Classical.epsilon (RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl y)
    have hT := ArtinGaloisProofs.FormTransportHeckeEquivariance.hecke_operator_on_form_representative hU hwt hext ha hI ev Yf tw htw hd i p (hKw.trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL) ω h2 h3 h4.1 _
      (hFr i ω)
    have hv : RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl (Op p y) (F i ω) := by
      refine ⟨fun γ => ?_, ?_, fun X m c e => ?_, ?_, ?_⟩
      · rw [← hFo, h1]
      · rw [← hFd d hd, h2, map_zero]
      · funext z
        rw [hFr i ω X z]
        rw [show (ω : Alt D V i) X = 0 from h3 X m c e]
        simp
      · rw [hT]
        exact AutomorphicCohomology.FormSmoothnessContinuity.form_heckeActionForm M.u.w (M.a'.mem _) h4
      · rw [hHk _ _ hk ω (F i ω) h1 h2 (hFr i ω), h5]
    show EE (Op p y) = _ • EE y
    show clR _ = _
    rw [hWd' _ _ _ (Classical.epsilon_spec (hRep' (Op p y))) hv, hT]
    refine hCl.hk _ _ h4 (ArtinGaloisProofs.FormTransportHeckeEquivariance.degr_TfQ tw i _) ?_
    rw [← hch d hd i ω, h2]
    exact map_zero _
  have gi := ArtinGaloisProofs.c1.gen_iff E hInj' hsmul Op (fun p => (MvPolynomial.X p : M.T))
    (fun p => ArtinGalois.CohomologicalHeckeSystems.ev D p.1.1 (p.2.val + 1) (A p.1.1)) hop x
  have hfun : M.x = fun p => (MvPolynomial.X p : M.T) - algebraMap ℂ M.T (ArtinGalois.CohomologicalHeckeSystems.ev D p.1.1 (p.2.val + 1) (A p.1.1)) :=
    funext fun p => by
      show MvPolynomial.X p - MvPolynomial.C (ArtinGalois.HarmonicCochainModel.thA D M.S0 (M.n + 1) A (MvPolynomial.X p)) = _
      rw [show ArtinGalois.HarmonicCochainModel.thA D M.S0 (M.n + 1) A (MvPolynomial.X p) = ArtinGalois.CohomologicalHeckeSystems.ev D p.1.1 (p.2.val + 1) (A p.1.1) from
        MvPolynomial.aeval_X _ _]
      rfl
  rw [ArtinGalois.HarmonicCochainModel.X2, hfun, ArtinGaloisProofs.c1.mem_GE_iff D U Uw hU S hKO σ A i x]
  refine Iff.trans ?_ gi
  constructor
  · intro h p
    exact h p.1.1 ((hS _).1 p.1.2) (Fin.cast M.hN.symm p.2)
  · intro h w hw a
    exact h (⟨w, (hS w).2 hw⟩, Fin.cast M.hN a)

end ArtinGaloisProofs.FormTransportHeckeEquivariance
