import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.TransportSurjective
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicForms.ComparisonAdditive
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.FrameCalculus
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.TwistedFormInjectivity
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N} {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)}
  {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D} {tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ}

theorem detA_mul (g h : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1))) : AutomorphicRepresentationsGL.adelicDet (g * h) = AutomorphicRepresentationsGL.adelicDet g * AutomorphicRepresentationsGL.adelicDet h := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_ <;>
    simp only [AutomorphicRepresentationsGL.adelicDet, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul]

theorem tw_mul (ht : IsRealPowerOfAbsDet M tw) (x y : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) : tw (x * y) = tw x * tw y := by
  obtain ⟨s, hs⟩ := ht
  rw [hs, hs, hs, map_mul, detA_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃, Real.mul_rpow (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le, Complex.ofReal_mul]

theorem rat_mem (hi : IsStandardIdentification j M ι) (γ : GL (Fin D.N) D.K) : ι.symm (rationalPointsToAdelic D γ) ∈ M.u.Γ := by
  obtain ⟨z, -, hz⟩ := hi.lat
  refine (hz _).2 ⟨γ, 0, ?_⟩
  rw [zpow_zero]
  exact (mul_one _).symm

theorem TfQ_rationalPoints_mul (ht : IsRealPowerOfAbsDet M tw) (k : ℕ) (a : Alt D V k) (γ : GL (Fin D.N) D.K)
    (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    TfQ M ι ev Yf tw k a (ι.symm (rationalPointsToAdelic D γ) * x) =
      tw (ι.symm (rationalPointsToAdelic D γ)) • TfQ M ι ev Yf tw k ((ArtinGalois.HarmonicFormComparison.RationalLeftTranslation D k γ⁻¹ : Alt D V k →ₗ[ℂ] Alt D V k) a) x := by
  funext p
  simp only [TfQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [tw_mul ht, map_mul, MulEquiv.apply_symm_apply, mul_assoc]
    congr 2
  · rw [mul_zero]

end ArtinGaloisProofs.TwistedFormInjectivity

open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

set_option maxHeartbeats 800000 in
theorem ArtinGalois.HarmonicFormComparison.classInjectiveOfSurjective_holds : ArtinGalois.HarmonicFormComparison.ClassInjectiveOfSurjective := by
  unfold ArtinGalois.HarmonicFormComparison.ClassInjectiveOfSurjective ArtinGalois.HarmonicFormComparison.ClassTransportInjective
  intro hR _ hI hS B D j wt V _ _ σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP x x' hx
  obtain ⟨a, ha⟩ := hR D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP x
  obtain ⟨b, hb⟩ := hR D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP x'
  obtain ⟨ha1, ha2, -, ha4, ha5⟩ := Classical.epsilon_spec ⟨a, ha⟩
  obtain ⟨hb1, hb2, -, hb4, hb5⟩ := Classical.epsilon_spec ⟨b, hb⟩
  unfold ArtinGalois.HarmonicFormComparison.HarmonicComparisonMap at hx
  set ω : ArtinGalois.HarmonicFormComparison.Om D j ρi U i := Classical.epsilon (ArtinGalois.HarmonicFormComparison.RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl x)
  set ω' : ArtinGalois.HarmonicFormComparison.Om D j ρi U i := Classical.epsilon (ArtinGalois.HarmonicFormComparison.RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl x')
  obtain ⟨hP0, hcl, hd, hClF⟩ := hP
  have hP0' := hP0
  obtain ⟨hH, hn, hwt, hι, hev, hYf, htw, hch, -⟩ := hP0'
  have inj : ∀ k (w : ArtinGalois.HarmonicFormComparison.Om D j ρi U k), ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw k w = 0 → w = 0 :=
    hI D j wt σ ρi U Uw S f A hn hH M hwt ι ev Yf tw hι hev hYf htw
  have hdeg : ∀ w : ArtinGalois.HarmonicFormComparison.Alt D V i, AutomorphicCohomology.HasFormDegree i (ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw i w) := by
    intro w y p hp
    simp [ArtinGalois.HarmonicFormComparison.TfQ, hp]
  have hclo : ∀ w : ArtinGalois.HarmonicFormComparison.Om D j ρi U i, d i w = 0 →
      AutomorphicCohomology.dExt M.u.w (ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw i w) = 0 := by
    intro w hw
    rw [← hch d hd i w, hw, ZeroMemClass.coe_zero, map_zero]
  set v : ArtinGalois.HarmonicFormComparison.Om D j ρi U i := (-1 : ℂ) • ω' + ω with hvd
  have hv1 : ∀ γ, ArtinGalois.HarmonicFormComparison.DifferentialFormsRep D j ρi U i γ v = v := fun γ => by
    rw [hvd, map_add, map_smul, ha1, hb1]
  have hv2 : d i v = 0 := ArtinGaloisProofs.CochainTransferAdditive.d_lin_zero D j hH.2.2.1 hd (-1) ω' ω hb2 ha2
  have hT : ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw i v =
      (-1 : ℂ) • ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw i ω' + ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw i ω := by
    rw [hvd, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul]
  have hvF : AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw i v) := by
    rw [hT]; exact ArtinGaloisProofs.CochainTransferAdditive.form_lin M.u.w (-1) hb4 ha4
  have hv0 : clR (ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw i v) = 0 := by
    rw [hT, hcl.lin _ _ (-1) hb4 (hdeg _) (hclo ω' hb2) ha4 (hdeg _) (hclo ω ha2), hx, map_neg, map_one]
    simp
  obtain ⟨β, hβ, hdβ⟩ := (hcl.ker _ hvF (hdeg _) (hclo v hv2)).1 hv0
  suffices h0 : cl v = 0 by
    have e := hClF.2.1 ω' ω (-1) hb1 hb2 ha1 ha2
    rw [← hvd, h0, ha5, hb5, neg_one_smul] at e
    exact (neg_add_eq_zero.1 e.symm).symm
  by_cases hv : v = 0
  · rw [hv] at hv1 hv2 ⊢
    have e := hClF.2.1 0 0 1 hv1 hv2 hv1 hv2
    simpa using e
  refine (hClF.2.2.1 v hv1 hv2).2 ?_
  cases i with
  | zero =>
    refine absurd (inj 0 v ?_) hv
    funext y p
    by_cases hp : p.1.card = 0
    · rw [← hdβ]
      simp only [AutomorphicCohomology.dExt, Finset.sum_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      have he : p.1 = ∅ := Finset.card_eq_zero.1 hp
      simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, UnitaryBaseChange.eps, he, Finset.insert_ne_empty, eq_comm (a := (∅ : Finset _))]
    · exact hdeg _ y p hp
  | succ k =>
    obtain ⟨hβk, hdk, -⟩ := ((AutomorphicCohomology.calc_holds _ _ _ _ _ _ _ M.u.w M.u.groupStructure₃ M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L)).2.1 β hβ).2.2.2.2.2.2.1 k
    have hdk' : AutomorphicCohomology.dExt M.u.w (AutomorphicCohomology.degreePart₂ k β) = ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw (k + 1) v := by
      rw [hdk, hdβ]
      funext y p
      by_cases hp : p.1.card = k + 1
      · simp [AutomorphicCohomology.degreePart₂, hp]
      · simp only [AutomorphicCohomology.degreePart₂, if_neg hp]
        exact (hdeg _ y p hp).symm
    have hβ0 : AutomorphicCohomology.Form M.u.w ⊥ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (AutomorphicCohomology.degreePart₂ k β) :=
      ⟨⟨hβk.1.eqK, fun γ hγ y => by rw [Subgroup.mem_bot.1 hγ, one_mul], hβk.1.lev⟩, hβk.2⟩
    obtain ⟨u, hu⟩ := hS D j wt σ ρi U Uw S f A M ι ev Yf tw hr hP0 k _ hβ0
      (fun y p hp => by simp [AutomorphicCohomology.degreePart₂, hp])
    have hdu : d k u = v := by
      rw [← sub_eq_zero]
      refine inj (k + 1) _ ?_
      rw [Submodule.coe_sub, map_sub, hch d hd k u, hu, hdk', sub_self]
    refine ⟨k, u, rfl, ?_, hdu⟩
    intro γ
    have hmem := ArtinGaloisProofs.TwistedFormInjectivity.rat_mem hι γ⁻¹
    have ht1 : tw (ι.symm (ArtinGalois.HarmonicFormComparison.rationalPointsToAdelic D γ⁻¹)) = 1 := by
      have hne : ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw (k + 1) v ≠ 0 := fun e => hv (inj _ v e)
      obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
      have e := hvF.1.inv _ hmem y
      rw [ArtinGaloisProofs.TwistedFormInjectivity.TfQ_rationalPoints_mul htw, inv_inv] at e
      have hLT : (ArtinGalois.HarmonicFormComparison.RationalLeftTranslation D (k + 1) γ : ArtinGalois.HarmonicFormComparison.Alt D V (k + 1) →ₗ[ℂ] ArtinGalois.HarmonicFormComparison.Alt D V (k + 1)) (v : ArtinGalois.HarmonicFormComparison.Alt D V (k + 1)) = v :=
        congrArg Subtype.val (hv1 γ)
      rw [hLT] at e
      exact smul_left_injective ℂ hy (e.trans (one_smul ℂ _).symm)
    rw [← sub_eq_zero]
    refine inj k _ (funext fun y => ?_)
    rw [Submodule.coe_sub, map_sub]
    show ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw k ((ArtinGalois.HarmonicFormComparison.RationalLeftTranslation D k γ : ArtinGalois.HarmonicFormComparison.Alt D V k →ₗ[ℂ] ArtinGalois.HarmonicFormComparison.Alt D V k) (u : ArtinGalois.HarmonicFormComparison.Alt D V k)) y - ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw k (u : ArtinGalois.HarmonicFormComparison.Alt D V k) y = 0
    have e := hβk.1.inv _ hmem y
    rw [← hu, ArtinGaloisProofs.TwistedFormInjectivity.TfQ_rationalPoints_mul htw, inv_inv, ht1, one_smul] at e
    rw [e, sub_self]
