import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransportSurjective.FrameCoordinates
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisChainMap.CoordinatePermutation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.IntertwiningDerivative
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator ContDiff
noncomputable section
namespace ArtinGaloisProofs.CochainSurjectivityFrame
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
variable {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}
  {tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ}

def Gex (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) (Y : RealLieAlgebraCoordinates D j) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n :=
  (ι.symm (ex D j Y)).1

theorem symm_ex (hi : IsStandardIdentification j M ι) (Y : RealLieAlgebraCoordinates D j) : ι.symm (ex D j Y) = (Gex ι Y, 1) :=
  fst_mk _ (snd_one hi (ArtinGaloisProofs.DeRhamAugmentation₂.finitePart_archExp D j Y))

theorem twc_ex_eq_exp (Y : RealLieAlgebraCoordinates D j) (κ : D.K →+* ℂ) (h : Phi D j κ) :
    (twistedInfiniteCoordinate D j κ (ex D j Y) : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp (Matrix.of (Y ⟨κ, h⟩)) := by
  rw [(ArtinGaloisProofs.GaloisConjugateCochains.ex_spec D j Y).2 κ]
  show NormedSpace.exp (rl D j Y κ) = _
  rw [ArtinGaloisProofs.GaloisConjugateCochains.realToLie_eq_of_cmType D j Y κ h]

theorem contDiff_matrix_exp {N : ℕ} :
    ContDiff ℝ ∞ (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) :=
  contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

theorem contDiff_G (hi : IsStandardIdentification j M ι) :
    ContDiff ℝ ∞ (fun Y : RealLieAlgebraCoordinates D j => fun l => ((Gex ι Y l : GL (Fin (M.n + 1)) ℂ) : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ)) := by
  obtain ⟨sg, hsg⟩ := inf_R hi
  refine contDiff_pi.2 fun l => ?_
  obtain ⟨ι0, hp, hl⟩ := phi_surj (D := D) j l
  obtain ⟨Li, hLi⟩ := (CoordinateRealAlgHom M (sg ι0)).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2
    (by
      haveI : Nonempty (Fin D.N) := ⟨⟨0, by have := M.hN; omega⟩⟩
      exact (CoordinateRealAlgHom M (sg ι0)).toRingHom.injective))
  have e : (fun Y : RealLieAlgebraCoordinates D j => ((Gex ι Y l : GL (Fin (M.n + 1)) ℂ) : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ)) =
      fun Y => Li.toContinuousLinearMap (NormedSpace.exp (Matrix.of (Y ⟨ι0, hp⟩))) := by
    funext Y
    rw [← twc_ex_eq_exp Y ι0 hp]
    have h1 : ex D j Y = ι (Gex ι Y, 1) := by rw [← symm_ex hi, MulEquiv.apply_symm_apply]
    rw [h1, hsg _ ι0 hp, hl]
    exact (LinearMap.congr_fun hLi _).symm
  rw [e]
  let pY : RealLieAlgebraCoordinates D j →ₗ[ℝ] Matrix (Fin D.N) (Fin D.N) ℂ :=
    { toFun := fun Y => Matrix.of (Y ⟨ι0, hp⟩), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Li.toContinuousLinearMap.contDiff.comp (contDiff_matrix_exp.comp pY.toContinuousLinearMap.contDiff)

theorem cont_G (hi : IsStandardIdentification j M ι) : Continuous (Gex (j := j) ι) :=
  (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.emb.isInducing.continuous_iff.2 (contDiff_G hi).continuous

theorem contDiff_tw (ht : IsRealPowerOfAbsDet M tw) (hi : IsStandardIdentification j M ι) (x : RamanujanSelberg.G D.K D.N) :
    ContDiff ℝ ∞ (fun Y : RealLieAlgebraCoordinates D j => (tw (ι.symm (x * ex D j Y)))⁻¹) := by
  obtain ⟨s, hs⟩ := tw_inf ht
  have hd : ∀ l : AutomorphicRepresentationsGL.CP D.K, ContDiff ℝ ∞ (fun Y : RealLieAlgebraCoordinates D j =>
      ((Gex ι Y l : GL (Fin (M.n + 1)) ℂ) : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ).det) := by
    intro l
    have hG := contDiff_pi.1 (contDiff_G (j := j) hi) l
    have he : ∀ a b, ContDiff ℝ ∞ (fun Y : RealLieAlgebraCoordinates D j =>
        ((Gex ι Y l : GL (Fin (M.n + 1)) ℂ) : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) a b) := fun a b =>
      ((Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap).contDiff.comp hG
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => he _ _)
  have hne : ∀ Y : RealLieAlgebraCoordinates D j, (∏ l : AutomorphicRepresentationsGL.CP D.K, ‖((Gex ι Y l).val.det)‖ ^ 2) ≠ 0 := fun Y =>
    Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero 2
      (norm_ne_zero_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 (Gex ι Y l).isUnit).ne_zero)
  have hP : ContDiff ℝ ∞ (fun Y : RealLieAlgebraCoordinates D j => ∏ l : AutomorphicRepresentationsGL.CP D.K, ‖((Gex ι Y l).val.det)‖ ^ 2) :=
    contDiff_prod fun l _ => (hd l).norm_sq ℝ
  have e : (fun Y : RealLieAlgebraCoordinates D j => (tw (ι.symm (x * ex D j Y)))⁻¹) = fun Y =>
      (tw (ι.symm x))⁻¹ * Complex.ofRealCLM ((∏ l : AutomorphicRepresentationsGL.CP D.K, ‖((Gex ι Y l).val.det)‖ ^ 2) ^ s)⁻¹ := by
    funext Y
    rw [map_mul, symm_ex hi, tw_mul ht, mul_inv, hs, Complex.ofRealCLM_apply, Complex.ofReal_inv]
  rw [e]
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((hP.rpow_const_of_ne hne).inv fun Y => (Real.rpow_pos_of_pos (lt_of_le_of_ne
      (Finset.prod_nonneg fun l _ => sq_nonneg _) (hne Y).symm) s).ne'))

theorem contDiff_c (hi : IsStandardIdentification j M ι) (c : ArtinGalois.HarmonicCochainModel.Frm' M)
    (hsm : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG fun x => c (x, y)) (x : RamanujanSelberg.G D.K D.N) :
    ContDiff ℝ ∞ (fun Y : RealLieAlgebraCoordinates D j => c (ι.symm (x * ex D j Y))) := by
  let x0 := ι.symm x
  have e : (fun Y : RealLieAlgebraCoordinates D j => c (ι.symm (x * ex D j Y))) = fun Y => c (x0.1 * Gex ι Y, x0.2) := by
    funext Y
    rw [map_mul, symm_ex hi]
    show c (x0.1 * Gex ι Y, x0.2 * 1) = _
    rw [mul_one]
  rw [e]
  refine contDiff_iff_contDiffAt.2 fun Y0 => ?_
  obtain ⟨F, hF, hev⟩ := hsm x0.2 (x0.1 * Gex ι Y0)
  have hc : Continuous fun Y : RealLieAlgebraCoordinates D j => x0.1 * Gex ι Y := continuous_const.mul (cont_G hi)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hc.continuousAt.eventually hev)
  refine (hF.comp ((contDiff_const (c := (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r x0.1)).mul (contDiff_G hi))).contDiffAt.congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun Y => ?_
  show F ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r (x0.1 * Gex ι Y)) = _
  rw [map_mul]
  rfl

theorem contDiff_main (ht : IsRealPowerOfAbsDet M tw) (hi : IsStandardIdentification j M ι) (c : ArtinGalois.HarmonicCochainModel.Frm' M)
    (hsm : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG fun x => c (x, y)) (x : RamanujanSelberg.G D.K D.N)
    (Lr : (Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ) →ₗ[ℂ] ℂ) :
    ContDiff ℝ ∞ (fun Y : RealLieAlgebraCoordinates D j => (tw (ι.symm (x * ex D j Y)))⁻¹ * Lr (c (ι.symm (x * ex D j Y)))) :=
  (contDiff_tw ht hi x).mul ((Lr.restrictScalars ℝ).toContinuousLinearMap.contDiff.comp (contDiff_c hi c hsm x))

theorem norm_det_one {F : Type} [NormedField F] {m : Type} [Fintype m] [DecidableEq m] (H : Subgroup (GL m F))
    (hH : IsCompact (H : Set (GL m F))) {g : GL m F} (hg : g ∈ H) : ‖g.val.det‖ = 1 := by
  have hc : Continuous fun g : GL m F => ‖g.val.det‖ := Units.continuous_val.matrix_det.norm
  obtain ⟨C, hC⟩ := hH.bddAbove_image hc.continuousOn
  have hle : ∀ h ∈ H, ‖h.val.det‖ ≤ 1 := fun h hh => le_of_not_gt fun hlt => by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hlt
    have : ‖(h ^ k).val.det‖ ≤ C := hC ⟨h ^ k, pow_mem hh k, rfl⟩
    rw [Units.val_pow_eq_pow_val, Matrix.det_pow, norm_pow] at this
    linarith
  have h1 : ‖g.val.det‖ * ‖(g⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, g.mul_inv, Matrix.det_one, norm_one]
  nlinarith [hle g hg, hle g⁻¹ (inv_mem hg), norm_nonneg g.val.det, norm_nonneg (g⁻¹).val.det]

theorem tw_lev (ht : IsRealPowerOfAbsDet M tw) (hc : ∀ w, IsCompact (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))))
    (v : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) : tw (1, (v : AutomorphicCohomology.GfN D.K M.n)) = 1 := by
  obtain ⟨s, hs⟩ := ht
  rw [hs]
  obtain ⟨v, hv0⟩ := v
  have hv : AutomorphicCohomology.eN D.K M.n v ∈ M.L.K := hv0
  rw [M.hL] at hv
  have he : ∀ w, ∃ h ∈ Uw w, ArtinGalois.HarmonicCochainModel.cG M.hN (w.adicCompletion D.K) h = ArithmeticGroupCohomology.localComponentGL w (AutomorphicCohomology.eN D.K M.n v) := fun w =>
    Subgroup.mem_map.1 (Subgroup.mem_iInf.1 hv w)
  have hd : ∀ w : RamanujanSelberg.Pl D.K, ‖AutomorphicRepresentationsGL.ev w (AutomorphicCohomology.eN D.K M.n v).val.det‖ = 1 := fun w => by
    obtain ⟨h, hh, e⟩ := he w
    have e1 : AutomorphicRepresentationsGL.ev w (AutomorphicCohomology.eN D.K M.n v).val.det = (ArithmeticGroupCohomology.localComponentGL w (AutomorphicCohomology.eN D.K M.n v)).val.det :=
      RingHom.map_det _ _
    have e2 : (ArtinGalois.HarmonicCochainModel.cG M.hN (w.adicCompletion D.K) h).val.det = h.val.det := Matrix.det_reindex_self _ _
    rw [e1, ← e, e2]
    exact norm_det_one _ (hc w) hh
  haveI : IsEmpty (AutomorphicRepresentationsGL.RP D.K) := ⟨fun w => InfinitePlace.not_isComplex_iff_isReal.2 w.2 (IsTotallyComplex.isComplex w.1)⟩
  have h2 : ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm (1, v)).2 = AutomorphicCohomology.eN D.K M.n v := rfl
  have h3 : ∀ l : AutomorphicRepresentationsGL.CP D.K, ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) l : GL (Fin (M.n + 1)) ℂ) = 1 := fun _ => rfl
  simp only [AutomorphicRepresentationsGL.abI, AutomorphicRepresentationsGL.adelicDet, Finset.univ_eq_empty, Finset.prod_empty, one_mul, h2, ArtinGaloisProofs.StandardAdelicIdentification.eH_symm_archimedean_component,
    Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, mul_one, h3, Matrix.det_one, norm_one, one_pow,
    Finset.prod_const_one, hd, finprod_one, Real.one_rpow, Complex.ofReal_one]

end ArtinGaloisProofs.CochainSurjectivityFrame
