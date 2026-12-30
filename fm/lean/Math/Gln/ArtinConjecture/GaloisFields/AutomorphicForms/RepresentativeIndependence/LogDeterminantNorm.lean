import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RepresentativeIndependence.FinitePart
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Twist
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

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}

def logIdeleNormDet (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) : ℝ :=
  Real.log (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm x)))

theorem logIdeleNormDet_mul (a b : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) : logIdeleNormDet (a * b) = logIdeleNormDet a + logIdeleNormDet b := by
  rw [logIdeleNormDet, map_mul, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃, Real.log_mul (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne' (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne']
  rfl

theorem ideleNorm_det_eq_prod_mul_finite (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (u : AutomorphicCohomology.GfN D.K M.n) :
    AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm (g, u))) =
      (∏ p : AutomorphicRepresentationsGL.CP D.K, ‖(g p).val.det‖ ^ 2) * AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv u)) := by
  rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod,
    Finset.prod_eq_one (fun w _ => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)),
    one_mul]
  congr 1
  let A0' := ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n
  let e : AutomorphicRepresentationsGL.CP D.K ≃ AutomorphicRepresentationsGL.CP D.K :=
    { toFun := ArtinGalois.ArchimedeanStandardDatum.ix A0', invFun := ArtinGalois.ArchimedeanStandardDatum.wI A0', left_inv := ArtinGalois.ArchimedeanStandardDatum.indexedPlace_placeIndex A0', right_inv := ArtinGalois.ArchimedeanStandardDatum.placeIndex_indexedPlace A0' }
  refine Fintype.prod_equiv e _ _ fun w => ?_
  show ‖(ArtinGalois.ArchimedeanStandardDatum.conjAtIndex A0' (ArtinGalois.ArchimedeanStandardDatum.ix A0' w) ((1 : GL (Fin (M.n + 1)) ℂ)⁻¹ * g (ArtinGalois.ArchimedeanStandardDatum.ix A0' w) * 1)).val.det‖ ^ 2 = _
  rw [ArtinGaloisProofs.DeterminantTwistForms.norm_det_sw, inv_one, one_mul, mul_one]
  rfl

theorem norm_det_cG (b : Bool) (G' : GL (Fin (M.n + 1)) ℂ) (g : GL (Fin D.N) ℂ)
    (h : ArtinGalois.HarmonicCochainModel.cG M.hN ℂ g = if b then G' else Matrix.GeneralLinearGroup.map (starRingEnd ℂ) G') :
    ‖g.val.det‖ = ‖G'.val.det‖ := by
  have e : (ArtinGalois.HarmonicCochainModel.cG M.hN ℂ g).val.det = g.val.det := by
    simp [ArtinGalois.HarmonicCochainModel.cG, Matrix.reindexAlgEquiv, Matrix.det_reindex_self]
  rw [← e, h]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    show ‖(G'.val.map (starRingEnd ℂ)).det‖ = _
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Complex.norm_conj]
  · rfl

theorem exists_phi (j : DworkFamily.St.Qb →+* ℂ) (p : AutomorphicRepresentationsGL.CP D.K) : ∃ τ, Phi D j τ ∧ plQ (D := D) τ = p := by
  by_cases h : Phi D j p.1.embedding
  · exact ⟨_, h, Subtype.ext (InfinitePlace.mk_embedding p.1)⟩
  · refine ⟨cj D p.1.embedding, ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j _ h, Subtype.ext ?_⟩
    show InfinitePlace.mk _ = p.1
    rw [← ArtinGaloisProofs.DeRhamAugmentation₂.conjugate_eq_conjEmbedding, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]

theorem infinitePart_mul_finitePart_rationalPoint (hI : IsStandardIdentification j M ι) (γ : GL (Fin D.N) D.K) :
    ι ((ι.symm (rationalPointsToAdelic D γ)).1, 1) * ι (1, (ι.symm (rationalPointsToAdelic D γ)).2) = rationalPointsToAdelic D γ := by
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  exact ι.apply_symm_apply _

theorem finitePart_snd_rationalPoint (hI : IsStandardIdentification j M ι) (γ : GL (Fin D.N) D.K) :
    adelicFinitePart D (ι (1, (ι.symm (rationalPointsToAdelic D γ)).2)) = adelicFinitePart D (rationalPointsToAdelic D γ) := by
  have h := congrArg (adelicFinitePart D) (infinitePart_mul_finitePart_rationalPoint hI γ)
  rwa [map_mul, hI.fin1, one_mul] at h

theorem embeddingComponent_fst_rationalPoint (hI : IsStandardIdentification j M ι) (γ : GL (Fin D.N) D.K) (τ : D.K →+* ℂ) (hp : Phi D j τ) :
    twistedInfiniteCoordinate D j τ (ι ((ι.symm (rationalPointsToAdelic D γ)).1, 1)) = Matrix.GeneralLinearGroup.map τ γ := by
  have h := congrArg (twistedInfiniteCoordinate D j τ) (infinitePart_mul_finitePart_rationalPoint hI γ)
  rw [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_mul, hI.inf1, mul_one] at h
  rw [h, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom]
  simp only [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, hp, if_true]
  exact ArtinGaloisProofs.CoefficientsAtInfinityIso.rawH_rationalPointsToAdelic τ γ

theorem logIdeleNormDet_rationalPoint (hI : IsStandardIdentification j M ι) (γ : GL (Fin D.N) D.K) : logIdeleNormDet (ι.symm (rationalPointsToAdelic D γ)) = 0 := by
  obtain ⟨sg, hsg⟩ := hI.inf
  set y := ι.symm (rationalPointsToAdelic D γ) with hy
  let γc : GL (Fin (M.n + 1)) D.K := ArtinGalois.HarmonicCochainModel.cG M.hN D.K γ
  have h2 : (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv y.2 = ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (M.n + 1) γc := by
    refine ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_inj fun w => ?_
    rw [← fin_comp hI, finitePart_snd_rationalPoint hI, ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_rat, ← ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_map]
    exact congrArg _ (Units.ext (ArtinGaloisProofs.CoefficientsAtInfinityIso.comp_rat γ w))
  have h1 : ∀ p : AutomorphicRepresentationsGL.CP D.K, ‖(y.1 p).val.det‖ = ‖AutomorphicRepresentationsGL.coE p γc.val.det‖ := by
    intro p
    obtain ⟨τ, hp, rfl⟩ := exists_phi j p
    rw [← norm_det_cG (sg τ) _ _ (hsg y.1 τ hp), embeddingComponent_fst_rationalPoint hI γ τ hp]
    show ‖(γ.val.map τ).det‖ = _
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, AutomorphicRepresentationsGL.norm_complexEmbedding_eq_place]
    have : γc.val.det = γ.val.det := by
      simp [γc, ArtinGalois.HarmonicCochainModel.cG, Matrix.reindexAlgEquiv, Matrix.det_reindex_self]
    rw [this]
    exact (InfinitePlace.apply _ _).symm.trans rfl
  rw [logIdeleNormDet, show y = (y.1, y.2) from rfl, ideleNorm_det_eq_prod_mul_finite, h2]
  have h := AutomorphicRepresentationsGL.ideleNorm_principal_eq_one (Matrix.GeneralLinearGroup.det γc)
  rw [← AutomorphicRepresentationsGL.adelicDet_rational, AutomorphicRepresentationsGL.ideleNorm_eq_prod,
    Finset.prod_eq_one (fun w _ => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)),
    one_mul] at h
  rw [show (∏ p : AutomorphicRepresentationsGL.CP D.K, ‖(y.1 p).val.det‖ ^ 2) = ∏ p : AutomorphicRepresentationsGL.CP D.K, ‖((AutomorphicRepresentationsGL.adelicDet (AutomorphicRepresentationsGL.rationalToAdelicGL₄ D.K _ γc)).1.2 p : ℂ)‖ ^ 2 from
    Finset.prod_congr rfl fun p _ => by
      rw [h1 p]
      show _ = ‖(γc.val.map (AutomorphicRepresentationsGL.coE p)).det‖ ^ 2
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]]
  refine (congrArg Real.log ?_).trans Real.log_one
  exact h

theorem logIdeleNormDet_maximalCompact {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) : logIdeleNormDet (k, (1 : AutomorphicCohomology.GfN D.K M.n)) = 0 := by
  let kq : AutomorphicRepresentationsGL.CP D.K → GL (Fin (M.n + 1)) ℂ := k
  have hkp : ∀ p : AutomorphicRepresentationsGL.CP D.K, kq p ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin (M.n + 1)) := fun p =>
    (UnitaryBaseChange.SP.mem_productMaximalCompact (fun _ : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I => complexGLSymmetricSpace (M.n + 1))).1 hk p
  have hd : ∀ p, ‖(kq p).val.det‖ ^ 2 = 1 := fun p => by
    have h := congrArg (fun X => ‖Matrix.det X‖) (kq p).mul_inv
    simp only [UnitaryBaseChange.Sy.inv_val_eq_conjTranspose_of_unitary (hkp p), Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, norm_mul,
      norm_star, norm_one] at h
    rw [sq]; exact h
  rw [logIdeleNormDet, ideleNorm_det_eq_prod_mul_finite, Finset.prod_eq_one (fun p _ => hd p), map_one, map_one, AutomorphicRepresentationsGL.finiteIdelicNorm_one, one_mul, Real.log_one]

theorem logIdeleNormDet_level {u : AutomorphicCohomology.GfN D.K M.n} (hc : ∀ w, IsCompact (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))))
    (hu : ∀ w, ∃ h ∈ Uw w, ArtinGalois.HarmonicCochainModel.cG M.hN _ h = ArithmeticGroupCohomology.localComponentGL w ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv u)) :
    logIdeleNormDet ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n), u) = 0 := by
  let H : Submonoid (GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) :=
    { carrier := {x | AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det x) = 1}
      mul_mem' := fun {a b} ha hb => by
        show AutomorphicRepresentationsGL.abF _ = 1
        rw [map_mul, AutomorphicRepresentationsGL.finiteIdelicNorm_mul, ha, hb, one_mul]
      one_mem' := by show AutomorphicRepresentationsGL.abF _ = 1; rw [map_one, AutomorphicRepresentationsGL.finiteIdelicNorm_one] }
  have hcl : IsClosed (H : Set (GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K))) :=
    isClosed_eq (AutomorphicRepresentationsGL.isLocallyConstant_finiteIdeleNorm.continuous.comp AutomorphicRepresentationsGL.det_cont) continuous_const
  have hmem := dens_gl ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv u) H hcl fun v => by
    obtain ⟨h, hh, e⟩ := hu v
    rw [← e]
    show AutomorphicRepresentationsGL.abF _ = 1
    have hb : AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det (ArithmeticGroupCohomology.localToAdelicGL v (ArtinGalois.HarmonicCochainModel.cG M.hN _ h))) = ‖h.val.det‖ := by
      show ∏ᶠ w, ‖AutomorphicRepresentationsGL.ev w (ArithmeticGroupCohomology.localToAdelicGL v (ArtinGalois.HarmonicCochainModel.cG M.hN _ h)).val.det‖ = _
      rw [finprod_eq_single _ v]
      · rw [RingHom.map_det]
        show ‖(ArithmeticGroupCohomology.localComponentGL v (ArithmeticGroupCohomology.localToAdelicGL v (ArtinGalois.HarmonicCochainModel.cG M.hN _ h))).val.det‖ = _
        rw [ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc]
        simp [ArtinGalois.HarmonicCochainModel.cG, Matrix.reindexAlgEquiv, Matrix.det_reindex_self]
      · intro w hw
        rw [RingHom.map_det]
        show ‖(ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL v (ArtinGalois.HarmonicCochainModel.cG M.hN _ h))).val.det‖ = _
        rw [ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc_ne hw]
        simp
    rw [hb]
    obtain ⟨C, hC⟩ := ((hc v).image (f := fun g => ‖g.val.det‖) (Units.continuous_val.matrix_det.norm)).bddAbove
    have le1 : ∀ g ∈ Uw v, ‖g.val.det‖ ≤ 1 := fun g hg => by
      by_contra hlt
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (not_le.1 hlt)
      have := hC ⟨g ^ k, pow_mem hg k, rfl⟩
      simp only [Units.val_pow_eq_pow_val, Matrix.det_pow, norm_pow] at this
      exact absurd this (not_le.2 hk)
    refine le_antisymm (le1 h hh) ?_
    have h2 := le1 _ (inv_mem hh)
    have h3 : ‖h.val.det‖ * ‖(h⁻¹).val.det‖ = 1 := by
      rw [← norm_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, norm_one]
    nlinarith [norm_nonneg h.val.det]
  rw [logIdeleNormDet, ideleNorm_det_eq_prod_mul_finite, Finset.prod_eq_one (fun p _ => by
    rw [show ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) p) = 1 from rfl]; simp), one_mul]
  exact (congrArg Real.log hmem).trans Real.log_one

end ArtinGaloisProofs.WedgeCentralDirection
