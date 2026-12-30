import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.TwistExponent
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CentralOneFormRepresentative
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArtinGaloisProofs.StandardAdelicIdentification ArtinGaloisProofs.DeterminantTwistForms
open scoped ArtinGalois.ArchimedeanStandardDatum Matrix.Norms.Operator Kronecker
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ}
variable (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) {V : Type} [AddCommGroup V] [Module ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)}
  {wt : (D.K →+* ℂ) → Fin D.N → ℤ} {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)} {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D}

abbrev A0' : Type := (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ

theorem chart {g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} : ∃ Wn : Set (A0' M), IsOpen Wn ∧ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r g ∈ Wn ∧
    ∃ Z : A0' M → RealLieAlgebraCoordinates D j, (∀ a ∈ Wn, ContDiffAt ℝ ArtinGaloisProofs.drd.sm Z a) ∧
      ∀ y, (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r y ∈ Wn → iota M (g⁻¹ * y, 1) = ex D j (Z ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r y)) := by
  have : CompleteSpace (A0' M) := FiniteDimensional.complete ℝ _
  obtain ⟨T, hT, h1, L, hL, hexp⟩ := ArtinGaloisProofs.SmoothLocalLogarithm.loc_log (𝔸 := A0' M)
  let R : A0' M →L[ℝ] RealLieAlgebraCoordinates D j := LinearMap.toContinuousLinearMap
    { toFun := fun Z p => Matrix.of.symm (rd M p.1 Z)
      map_add' := fun a b => by funext p; simp only [map_add]; rfl
      map_smul' := fun c a => by funext p; simp only [map_smul]; rfl }
  set r := (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r
  have hm : ContDiff ℝ ArtinGaloisProofs.drd.sm fun a : A0' M => r g⁻¹ * a := contDiff_const.mul contDiff_id
  refine ⟨(fun a => r g⁻¹ * a) ⁻¹' T, hT.preimage hm.continuous, ?_, fun a => R (L (r g⁻¹ * a)),
    fun a ha => R.contDiff.contDiffAt.comp a ((hL _ ha).comp a hm.contDiffAt), fun y hy => ?_⟩
  · show r g⁻¹ * r g ∈ T
    rw [← map_mul, inv_mul_cancel, map_one]; exact h1
  · apply ArtinGaloisProofs.DeRhamAugmentation₂.eq_of_finitePart_twistedCoordHom D j
    · rw [fin1, ArtinGaloisProofs.DeRhamAugmentation₂.finitePart_archExp]
    · intro τ hP
      rw [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom_ex]
      refine Units.ext ?_
      rw [ArtinGaloisProofs.DeRhamAugmentation₂.coe_eU_eq_exp, ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_of_mem D j _ τ hP, ← ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, twc_iota_val_eq_rd M _ τ hP, map_mul]
      show rd M τ (r g⁻¹ * r y) = NormedSpace.exp (rd M τ (L (r g⁻¹ * r y)))
      conv_lhs => rw [← hexp (r g⁻¹ * r y) hy]
      exact NormedSpace.map_exp (rd M τ) (rd M τ).toLinearMap.continuous_of_finiteDimensional _

theorem smooth_twf_mul_comp_iota {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (s : ℝ) (y : AutomorphicCohomology.GfN D.K M.n) :
    UnitaryBaseChange.IsLocallySmoothRestriction (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG fun x => determinantNormTwist₃ s (x, y) * F (iota M (x, y)) := by
  intro g
  obtain ⟨Wn, hW, hg, Z, hZ, hz⟩ := chart (j := j) M (g := g)
  set c := iota M (g, y)
  have hA : ContDiff ℝ ArtinGaloisProofs.drd.sm fun Y : RealLieAlgebraCoordinates D j => (((DeterminantAbsoluteValue M c * DeterminantAbsoluteValue M (ex D j Y)) ^ s : ℝ) : ℂ) * F (c * ex D j Y) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_detNorm_exp M)).rpow_const_of_ne
      fun Y => (mul_pos (detNorm_pos₂ M _) (detNorm_pos₂ M _)).ne')).mul (hF c)
  obtain ⟨G, hG, hG'⟩ := ArtinGaloisProofs.SmoothLocalLogarithm.glue hW
    (fun a => (((DeterminantAbsoluteValue M c * DeterminantAbsoluteValue M (ex D j (Z a))) ^ s : ℝ) : ℂ) * F (c * ex D j (Z a)))
    (fun a ha => hA.contDiffAt.comp a (hZ a ha)) hg
  refine ⟨G, hG, ?_⟩
  filter_upwards [(ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.emb.continuous.continuousAt.eventually hG',
    (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.emb.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hg)] with x e1 e2
  refine Eq.trans ?_ e1.symm
  have e : iota M (x, y) = c * ex D j (Z ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r x)) := by
    rw [← hz x e2, ← map_mul, Prod.mk_mul_mk, mul_inv_cancel_left, mul_one]
  rw [twf_eq_detNorm_iota_rpow, e, detNorm_mul]

variable {i : ℕ} {ω : Om D j ρi U i}

theorem smooth_c (s : ℝ) : AutomorphicCohomology.IsSmoothForm (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) (TfQ M (iota M) ev Yf (determinantNormTwist₃ s) i (ω : Alt D V i)) := by
  intro y
  refine UnitaryBaseChange.IsLocallySmoothRestriction.pi fun ⟨P, b⟩ => ?_
  by_cases hP : P.card = i
  · simp only [TfQ_iota_apply M _ _ _ _ _ hP]
    exact smooth_twf_mul_comp_iota M (ω.2.2.1 _ ((LinearMap.proj b).comp ev)) s y
  · have e : ∀ x, TfQ M (iota M) ev Yf (determinantNormTwist₃ s) i (ω : Alt D V i) (x, y) (P, b) = 0 := fun x => dif_neg hP
    simp only [e]
    exact UnitaryBaseChange.smooth_const_lieGroup 0

theorem inv_c (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k))
    (hinv : ∀ γ, DifferentialFormsRep D j ρi U i γ ω = ω)
    (hcent : ∀ X x t, ρi (cK D j t) ((ω : Alt D V i) X (x * cA D j t)) = (ω : Alt D V i) X x)
    (γ : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (hγ : γ ∈ M.u.Γ) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    TfQ M (iota M) ev Yf (determinantNormTwist₃ (M.l.ex / 2)) i (ω : Alt D V i) (γ * x) =
      TfQ M (iota M) ev Yf (determinantNormTwist₃ (M.l.ex / 2)) i (ω : Alt D V i) x := by
  obtain ⟨δ, t, hδ⟩ := lattice_exists_iota_eq_rationalPoints_mul_cA (j := j) M γ hγ
  funext ⟨P, b⟩
  by_cases hP : P.card = i
  swap
  · show dite _ _ _ = dite _ _ _
    rw [dif_neg hP, dif_neg hP]
  rw [TfQ_iota_apply M _ _ _ _ _ hP, TfQ_iota_apply M _ _ _ _ _ hP, twf_eq_detNorm_iota_rpow, twf_eq_detNorm_iota_rpow, map_mul, hδ, mul_assoc, cA_mul_comm]
  set X := fun m => Yf (P.orderEmbOfFin hP m)
  set z := iota M x
  have h1 : (ω : Alt D V i) X (rationalPointsToAdelic D δ * (z * cA D j t)) = (ω : Alt D V i) X (z * cA D j t) := by
    have h := congrFun (congrArg (fun a : Om D j ρi U i => (a : Alt D V i) X) (hinv δ)) (rationalPointsToAdelic D δ * (z * cA D j t))
    have e : (ω : Alt D V i) X ((rationalPointsToAdelic D δ)⁻¹ * (rationalPointsToAdelic D δ * (z * cA D j t))) = (ω : Alt D V i) X (rationalPointsToAdelic D δ * (z * cA D j t)) := h
    rw [inv_mul_cancel_left] at e
    exact e.symm
  have h2 := hcent X z t
  rw [rho_cK_eq_determinantAbsoluteValue_smul M hwt hE ha t] at h2
  rw [h1, ← h2, map_smul, Pi.smul_apply, smul_eq_mul, detNorm_mul, detNorm_mul, detNorm_rational_eq_one, one_mul, Real.mul_rpow (detNorm_pos₂ M _).le (detNorm_pos₂ M _).le, Complex.ofReal_mul, mul_assoc]

end ArtinGaloisProofs.CentralOneFormRepresentative
