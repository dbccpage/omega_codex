import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.StandardIdentification
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.MaximalCompactAction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator Topology
noncomputable section
namespace ArtinGaloisProofs.CochainLevelInvariance
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}

theorem chi_triv (L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa D.K (M.n + 1))) (P : Subgroup (ArithmeticGroupCohomology.GLa D.K (M.n + 1)))
    (h : L = ArithmeticGroupCohomology.Level.triv ℂ P) (k : (AutomorphicCohomology.pulledBackGeneralLinearLevel (n := M.n) L).K) : ((AutomorphicCohomology.pulledBackGeneralLinearLevel (n := M.n) L).χ k : ℂ) = 1 := by
  subst h
  rfl

theorem lev_chi (k : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) : ((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ k : ℂ) = 1 := chi_triv M.L _ M.hL k

theorem lev_U {U : Subgroup (FiniteAdelicGL₁₁ D)} (hL : Lev D U Uw S) (hι : IsStandardIdentification j M ι) (u : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) :
    adelicFinitePart D (ι (1, u.1)) ∈ U := by
  have h0 : AutomorphicCohomology.eN D.K M.n u.1 ∈ ArithmeticGroupCohomology.prodGL fun w => (Uw w).map (ArtinGalois.HarmonicCochainModel.cG M.hN _) :=
    (congrArg ArithmeticGroupCohomology.Level.K M.hL).le u.2
  refine (hL.1.1 _).2 fun w => ?_
  have h1 : ArithmeticGroupCohomology.localComponentGL w (UnitaryTraceFormula.e0 D.K (M.n + 1) u.1) ∈ (Uw w).map (ArtinGalois.HarmonicCochainModel.cG M.hN _) :=
    Subgroup.mem_iInf.1 h0 w
  obtain ⟨h, hh, e⟩ := h1
  refine ⟨h, hh, ?_⟩
  have e' : h = Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) (adelicFinitePart D (ι (1, u.1))) := by
    refine (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_bij M.hN _).1 (e.trans ?_)
    rw [← fin_eq j M ι hι]
    exact (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_map M.hN (AutomorphicRepresentationsGL.ev w) (adelicFinitePart D (ι (1, u.1)))).symm
  rw [e']; rfl

theorem twistFactor_level (u : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) (s : ℝ) :
    ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s ((1, u.1) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) = 1 := by
  have hu := (ArtinGaloisProofs.cohn.lev_facts M.u M.L M.S0 M.hLev).2.2 u.2
  have e : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, UnitaryTraceFormula.e0 D.K (M.n + 1) u.1) : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1)))) = 1 := by
    have h1 : ∀ v, ‖AutomorphicRepresentationsGL.ev v (UnitaryTraceFormula.e0 D.K (M.n + 1) u.1).val.det‖ = 1 := fun v => by
      have m : ArithmeticGroupCohomology.localComponentGL v (UnitaryTraceFormula.e0 D.K (M.n + 1) u.1) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (M.n + 1)) := Subgroup.mem_iInf.1 hu v
      have := SymplecticTransfer.norm_det_integralGLSubgroup m
      rw [← this, (AutomorphicRepresentationsGL.ev v).map_det]; rfl
    simp [AutomorphicRepresentationsGL.abI, AutomorphicRepresentationsGL.adelicDet, h1]
  have e2 : (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm ((1, u.1) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) =
      (1, UnitaryTraceFormula.e0 D.K (M.n + 1) u.1) := Prod.ext (map_one _) rfl
  rw [ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃, e2, e, Real.one_rpow, Complex.ofReal_one]

theorem lev_inf (hι : IsStandardIdentification j M ι) (gf : AutomorphicCohomology.GfN D.K M.n) :
    IsFinPartA D (adelicFinitePart D (ι (1, gf))) (ι (1, gf)) := by
  intro a b
  refine ⟨funext fun w => ?_, rfl⟩
  have := ArtinGalois.HarmonicCochainModel.auxComplex D
  have hc : w.IsComplex := IsTotallyComplex.isComplex w
  let cw : AutomorphicRepresentationsGL.CP D.K := ⟨w, hc⟩
  have h1 := ((RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv (K := D.K) (n := M.n + 1)) (ArtinGaloisProofs.StandardAdelicIdentification.cE M.hN _ (ι (1, gf)))).2.1 cw
  have h2 : (ArtinGaloisProofs.StandardAdelicIdentification.toAdelicGroup M.hN (ι (1, gf))).1.2 cw = 1 := by
    rw [toGA_eq_eH_symm j M ι hι, ArtinGaloisProofs.StandardAdelicIdentification.eH_symm_archimedean_component]
    rfl
  have h3 : Matrix.GeneralLinearGroup.map (RamanujanSelberg.AdelicModelIsomorphism.co cw) (ArtinGaloisProofs.StandardAdelicIdentification.cE M.hN _ (ι (1, gf))) = 1 :=
    h1.symm.trans h2
  rw [ArtinGaloisProofs.StandardAdelicIdentification.generalLinearMap_apply] at h3
  have h4 : Matrix.GeneralLinearGroup.map (RamanujanSelberg.AdelicModelIsomorphism.co cw) (ι (1, gf)) = 1 :=
    (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_bij M.hN _).1 (((ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_map M.hN _ _)).trans (h3.trans (map_one _).symm))
  have h5 : (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc) ((((ι (1, gf)).val a b).1) w) =
      (1 : Matrix (Fin D.N) (Fin D.N) ℂ) a b := congrArg (fun g : GL (Fin D.N) ℂ => g.val a b) h4
  apply (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).injective
  rw [h5, Matrix.one_apply]
  split_ifs
  · exact (map_one _).symm
  · exact (map_zero _).symm

end ArtinGaloisProofs.CochainLevelInvariance
