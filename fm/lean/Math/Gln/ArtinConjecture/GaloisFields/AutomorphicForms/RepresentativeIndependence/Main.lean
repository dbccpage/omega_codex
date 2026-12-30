import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicForms.ComparisonAdditive
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RepresentativeIndependence.RetractionInvariance
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.WedgeCentralDirection
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

set_option maxHeartbeats 800000 in
theorem main {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K)) (f : RamanujanSelberg.Form D.K)
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)
    (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) (ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ))
    (Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D) (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ) (i : ℕ)
    (clR : ArtinGalois.HarmonicCochainModel.Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (hr : M.u.M.Y →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M)
    (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (cl : Om D j ρi U i → HcV D U σ i)
    (hP : HqP D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl) (x : HcV D U σ i) (ω ω' : Om D j ρi U i)
    (h : RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl x ω) (h' : RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl x ω') :
    clR (TfQ M ι ev Yf tw i ω) = clR (TfQ M ι ev Yf tw i ω') := by
  obtain ⟨⟨⟨-, -, hext, hL, -⟩, -, -, hI, hE, hY, hW, hchain, -⟩, hC, hd, hCl⟩ := hP
  obtain ⟨hinv, hdω, hhor, hF, hcl⟩ := h
  obtain ⟨hinv', hdω', hhor', hF', hcl'⟩ := h'
  obtain ⟨hev, χ, hχ⟩ := hE
  have deg : ∀ (k : ℕ) (v : Alt D V k), AutomorphicCohomology.HasFormDegree k (TfQ M ι ev Yf tw k v) := fun k v y p hp => dif_neg hp
  have cls : ∀ v : Om D j ρi U i, d i v = 0 → AutomorphicCohomology.dExt M.u.w (TfQ M ι ev Yf tw i v) = 0 := fun v hv => by
    rw [← hchain d hd i v, hv]
    exact map_zero _
  set η : Om D j ρi U i := (-1 : ℂ) • ω' + ω with hη
  have hη_inv : ∀ γ, DifferentialFormsRep D j ρi U i γ η = η := fun γ => by rw [hη, map_add, map_smul, hinv, hinv']
  set g := TfQ M ι ev Yf tw i (η : Alt D V i) with hg
  have hge : g = (-1 : ℂ) • TfQ M ι ev Yf tw i ω' + TfQ M ι ev Yf tw i ω := by
    rw [hg, ← map_smul, ← map_add]
    rfl
  have hgF : AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) g := by
    rw [hge]
    exact ArtinGaloisProofs.CochainTransferAdditive.form_lin M.u.w (-1 : ℂ) hF' hF
  have hd0 : d i η = 0 := ArtinGaloisProofs.CochainTransferAdditive.d_lin_zero D j hext hd (-1) ω' ω hdω' hdω
  have hgd : AutomorphicCohomology.dExt M.u.w g = 0 := cls η hd0
  have hclη : cl η = 0 := by
    rw [hη, hCl.2.1 ω' ω (-1) hinv' hdω' hinv hdω, hcl, hcl']
    simp
  by_cases h0 : g = 0
  · rw [hge, neg_one_smul, neg_add_eq_zero] at h0
    rw [h0]
  have key : AutomorphicCohomology.IsExactForm M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) g := by
    obtain ⟨k, u, rfl, hu, hdu⟩ := (hCl.2.2.1 η hη_inv hd0).1 hclη
    have hdu' : d k u = η := hdu
    set F := TfQ M ι ev Yf tw k (u : Alt D V k) with hFd
    have hdF : AutomorphicCohomology.dExt M.u.w F = g := by
      rw [hFd, ← hchain d hd k u, hdu']
    have hc : ∀ w, IsCompact (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) := fun w => (hL.2.2.2.1 w).2
    have hlev : ∀ (v : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) (y : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n),
        F (y.1, y.2 * v) = ((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ v : ℂ) • F y := fun v y => by
      obtain ⟨h1, h2⟩ := exists_local_and_character_eq_one_of_mem_level (M := M) v.2
      rw [h2, one_smul]
      exact transportedForm_mul_level hI hW hL.1 hc u h1 y
    obtain ⟨y1, hy1⟩ := Function.ne_iff.1 h0
    have hχ1 : ∀ a ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K, χ a = 1 := fun a ha => by
      have e1 := transportedForm_compact_equivariant (tw := tw) hI hW hY hχ η ha y1
      rw [← hg, hgF.1.eqK a ha y1] at e1
      have e2 : (χ a - 1) • g y1 = 0 := by rw [sub_smul, e1, one_smul, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 e2).resolve_right hy1)
    refine prim M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) F g (CentralElement₃ M) (logNormDerivative (M := M)) logIdeleNormDet _ (c_ne (M := M)) rfl ?_ exp_centralElement_comm dW_Zc_eq_zero
      (fun a ha => adp_mulVec_aV_of_mem_compact ha) logIdeleNormDet_mul_exp_basisVector logIdeleNormDet_mul_exp_centralElement ?_ ?_ smooth_logIdeleNormDet ?_ hlev (smooth_TfQ hI hW u) ?_ hdF hgF.2 hgd ?_
    · exact (AddSubmonoidClass.coe_finsetSum _ _).trans (Finset.sum_congr rfl fun _ _ => rfl)
    · intro a ha y
      rw [logIdeleNormDet_fst_mul, logIdeleNormDet_maximalCompact ha, add_zero]
    · intro v y
      obtain ⟨h1, -⟩ := exists_local_and_character_eq_one_of_mem_level (M := M) v.2
      rw [show ((y.1, y.2 * (v : AutomorphicCohomology.GfN D.K M.n)) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) = y * (1, (v : AutomorphicCohomology.GfN D.K M.n)) from
        Prod.ext (mul_one y.1).symm rfl, logIdeleNormDet_mul, logIdeleNormDet_level hc h1, add_zero]
    · intro a ha y
      have e1 := transportedForm_compact_equivariant (tw := tw) hI hW hY hχ u ha y
      rw [hχ1 a ha, one_smul] at e1
      exact e1
    · intro γ hγ y
      exact transportedForm_retraction_invariant hI hW hu hγ y
    · intro y
      refine TfQ_horizontal hI hY _ (fun X m c hX => ?_) y
      show ((-1 : ℂ) • (ω' : Alt D V (k + 1)) + (ω : Alt D V (k + 1))) X = 0
      rw [AlternatingMap.add_apply, AlternatingMap.smul_apply, hhor' X m c hX, hhor X m c hX]
      simp
  have h1 := (hC.ker g hgF (deg i _) hgd).2 key
  rw [hge, hC.lin _ _ (-1) hF' (deg i _) (cls ω' hdω') hF (deg i _) (cls ω hdω), map_neg, map_one] at h1
  rw [neg_one_smul, neg_add_eq_zero] at h1
  exact h1.symm

end ArtinGaloisProofs.WedgeCentralDirection

open ArtinGaloisProofs.WedgeCentralDirection in
theorem ArtinGalois.HarmonicFormComparison.classTransportWellDefined_holds : ArtinGalois.HarmonicFormComparison.ClassTransportWellDefined := by
  unfold ArtinGalois.HarmonicFormComparison.ClassTransportWellDefined
  intro B D j wt V _ _ σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP x ω ω' h h'
  exact main D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP x ω ω' h h'
