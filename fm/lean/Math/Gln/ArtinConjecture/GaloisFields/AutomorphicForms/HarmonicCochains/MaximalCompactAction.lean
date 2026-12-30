import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.StandardIdentification
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.CoefficientIsomorphism
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.LieAlgebraDecomposition
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CochainLevelInvariance
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}

theorem K_unit {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) (i : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I) :
    (k i).val ∈ Matrix.unitaryGroup (Fin (M.n + 1)) ℂ := by
  have h := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 (((Sym.pi_mem_K (fun _ => complexGLSymmetricSpace (M.n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (M.n + 1) _)).1 hk) i)
  rw [Matrix.mem_unitaryGroup_iff']; exact h

theorem K_det {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) (i : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I) :
    ‖(k i).val.det‖ = 1 := by
  have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.1 (K_unit hk i))
  rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at h
  have h2 := congrArg norm h
  rw [norm_mul, norm_star, norm_one] at h2
  nlinarith [norm_nonneg (k i).val.det]

theorem twistFactor_maximalCompact (s : ℝ) {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) :
    ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s ((k, 1) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) = 1 := by
  have key : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm ((k, 1) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n))) = 1 := by
    rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod]
    have e2 : (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm ((k, 1) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n))).2 = 1 := by
      show Matrix.GeneralLinearGroup.det (UnitaryTraceFormula.e0 D.K (M.n + 1) 1) = 1
      rw [map_one, map_one]
    rw [e2, AutomorphicRepresentationsGL.finiteIdelicNorm_one, mul_one,
      Finset.prod_eq_one (fun w _ => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)), one_mul]
    refine Finset.prod_eq_one fun w _ => ?_
    show ‖(ArtinGalois.ArchimedeanStandardDatum.conjAtIndex (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) (ArtinGalois.ArchimedeanStandardDatum.ix (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) w)
      ((1 : GL (Fin (M.n + 1)) ℂ)⁻¹ * k (ArtinGalois.ArchimedeanStandardDatum.ix (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) w) * 1)).val.det‖ ^ 2 = 1
    rw [ArtinGaloisProofs.DeterminantTwistForms.norm_det_sw, inv_one, one_mul, mul_one, K_det hk, one_pow]
  rw [ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃, key, Real.one_rpow, Complex.ofReal_one]

theorem twistFactor_mul₂ (s : ℝ) (x y : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s (x * y) = ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s x * ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s y := by
  simp only [ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃, map_mul]
  rw [AutomorphicRepresentationsGL.adelicDet_mul, ArtinGaloisProofs.DeterminantTwistForms.ideleNorm_mul₂, Real.mul_rpow (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le, Complex.ofReal_mul]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {wt : (D.K →+* ℂ) → Fin D.N → ℤ}
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)}

theorem ev0 (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (hι : IsStandardIdentification j M ι)
    (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) :
    ∃ (e0 : V ≃ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)) (c : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n → ℂ), (∀ k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K, c k = 1) ∧
      (∀ g g', c (g * g') = c g * c g') ∧ ∀ g v, e0 (ρi (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι g) v) = c g • (M.u.w.W g *ᵥ e0 v) := by
  obtain ⟨l, e, hla, he⟩ := hwt
  obtain ⟨T, T', hT, hT', hTx⟩ := ArtinGaloisProofs.CoefficientsAtInfinityIso.ent_iso M.hN l M.l (fun τ k => by rw [ha, hla])
  let L : (l.δ → ℂ) ≃ₗ[ℂ] (M.l.δ → ℂ) := LinearEquiv.ofLinearMap T.mulVecLin T'.mulVecLin
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, hT]) (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, hT'])
  refine ⟨e.trans L, fun g => ∏ i, ((‖(g i).val.det‖ ^ M.l.ex : ℝ) : ℂ), fun k hk => Finset.prod_eq_one fun i _ => ?_,
    fun g g' => ?_, fun g v => ?_⟩
  · rw [K_det hk, Real.one_rpow, Complex.ofReal_one]
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Complex.ofReal_mul]
  · let y : (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun ι' => ArtinGaloisProofs.DeRhamAugmentation₂.rawH D ι' (ι (g, 1))
    have hy : e (ρi (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι g) v) = ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l y *ᵥ e v := by
      rw [← ArtinGaloisProofs.CoefficientsAtInfinityIso.rho_twT_eq_Rl_mulVec D j σ ρi hE l e he]
      rfl
    have hR : ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l y = Matrix.of (l.ent fun i => y (AutomorphicRepresentationsGL.coE i)) := by
      rw [ArtinGaloisProofs.TotallyComplexHighestWeight.weightEntries_eq_tensor_kronecker]
      show AutomorphicCohomology.TensorUniformDenominator.tn _ = AutomorphicCohomology.TensorUniformDenominator.tn _
      congr 1
      funext i
      show _ ⊗ₖ l.ξ' i (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) _) = _
      rw [ArtinGaloisProofs.DeRhamAugmentation₂.rawH_cj_eq_map_conj D (AutomorphicRepresentationsGL.coE i) _ (ArtinGaloisProofs.DeRhamAugmentation₂.conjugate_eq_conjEmbedding D _).symm]
    have hgi : (fun i => ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (y (AutomorphicRepresentationsGL.coE i))) = g := funext fun i => inf_eq j M ι hι g i
    have hW : Matrix.of (M.l.ent g) = (∏ i, ((‖(g i).val.det‖ ^ M.l.ex : ℝ) : ℂ)) • M.u.w.W g := by
      refine Matrix.ext fun p q => ?_
      show M.l.ent g p q = _ * (∏ i, (M.u.c i).W (g i) (p i) (q i))
      simp only [M.u.cW]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (norm_pos_iff.2
        ((Matrix.isUnit_iff_isUnit_det _).1 (g i).isUnit).ne_zero), add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
      rfl
    show T *ᵥ e (ρi (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι g) v) = _ • (M.u.w.W g *ᵥ (T *ᵥ e v))
    rw [hy, hR, Matrix.mulVec_mulVec, hTx, hgi, ← Matrix.mulVec_mulVec]
    exact (congrArg (fun X : Matrix M.l.δ M.l.δ ℂ => X *ᵥ (T *ᵥ e v)) hW).trans (Matrix.smul_mulVec _ _ _)

theorem chi_K (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (hι : IsStandardIdentification j M ι)
    (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) (hEv : IsCoefficientIntertwiner j M ρi ι ev)
    {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) (v : V) :
    ev (ρi (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k) v) = M.u.w.W k *ᵥ ev v := by
  obtain ⟨hb, χ, hχ⟩ := hEv
  replace hχ : ∀ g v, ev (ρi (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι g) v) = χ g • (M.u.w.W g *ᵥ ev v) := hχ
  cases isEmpty_or_nonempty (ArtinGalois.ArchimedeanStandardDatum.δN M.l) with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
  obtain ⟨b⟩ := h
  obtain ⟨e0, c, hc, hcmul, h0⟩ := ev0 hwt hE hι ha
  let T : Matrix (ArtinGalois.ArchimedeanStandardDatum.δN M.l) (ArtinGalois.ArchimedeanStandardDatum.δN M.l) ℂ := LinearMap.toMatrix' (ev ∘ₗ e0.symm.toLinearMap)
  have hTv : ∀ u, T *ᵥ u = ev (e0.symm u) := fun u => by
    show LinearMap.toMatrix' _ *ᵥ u = _
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have hTu : IsUnit T := Matrix.mulVec_injective_iff_isUnit.1 (by
    rw [show T.mulVec = fun u => ev (e0.symm u) from funext hTv]; exact hb.1.comp e0.symm.injective)
  have hd : ∀ g, IsUnit (M.u.w.W g) := fun g => (Group.isUnit g).map M.u.w.W
  have h1 : ∀ g, c g • (T * M.u.w.W g) = χ g • (M.u.w.W g * T) := fun g => by
    refine Matrix.ext_of_mulVec_single fun q => ?_
    simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hTv]
    rw [← map_smul, ← map_smul, ← hχ, ← LinearEquiv.apply_symm_apply e0 (M.u.w.W g *ᵥ Pi.single q 1)]
    have := h0 g (e0.symm (Pi.single q 1))
    rw [LinearEquiv.apply_symm_apply] at this ⊢
    rw [← this, LinearEquiv.symm_apply_apply]
  have h2 : ∀ g, c g ^ Fintype.card (ArtinGalois.ArchimedeanStandardDatum.δN M.l) = χ g ^ Fintype.card (ArtinGalois.ArchimedeanStandardDatum.δN M.l) := fun g => by
    have := congrArg Matrix.det (h1 g)
    rw [Matrix.det_smul, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, mul_comm T.det] at this
    exact mul_right_cancel₀ (mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 (hd g)).ne_zero
      ((Matrix.isUnit_iff_isUnit_det _).1 hTu).ne_zero) this
  have hpos : Fintype.card (ArtinGalois.ArchimedeanStandardDatum.δN M.l) ≠ 0 := (Fintype.card_pos_iff.2 ⟨b⟩).ne'
  have hχ1 : χ 1 = 1 := ArtinGaloisProofs.DeterminantTwistForms.chi_one hb hχ b
  have hχm : ∀ g g', χ (g * g') = χ g * χ g' := ArtinGaloisProofs.DeterminantTwistForms.chi_mul hb hχ b
  have hX : ∀ g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n, χ g = c g := by
    intro g
    refine Subgroup.closure_induction (p := fun g _ => χ g = c g) ?_ ?_ ?_ ?_ ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).genG g)
    · rintro _ ⟨Z, t, rfl⟩
      have hp : ∀ (f : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n → ℂ), f 1 = 1 → (∀ g g', f (g * g') = f g * f g') → ∀ (m : ℕ) (u : ℝ),
          f ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex Z (m * u)) = f ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex Z u) ^ m := by
        intro f f1 fm m u
        induction m with
        | zero => rw [Nat.cast_zero, zero_mul, (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.ex_zero, f1, pow_zero]
        | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.ex_add, fm, ih, pow_succ]
      rw [← mul_div_cancel₀ t (Nat.cast_ne_zero.2 hpos : ((Fintype.card (ArtinGalois.ArchimedeanStandardDatum.δN M.l) : ℕ) : ℝ) ≠ 0),
        hp χ hχ1 hχm, hp c (hc 1 (one_mem _)) hcmul, h2]
    · rw [hχ1, hc 1 (one_mem _)]
    · intro g g' _ _ e e'; rw [hχm, hcmul, e, e']
    · intro g _ e
      have := hχm g g⁻¹
      rw [mul_inv_cancel, hχ1, e] at this
      have h' := hcmul g g⁻¹
      rw [mul_inv_cancel, hc 1 (one_mem _)] at h'
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h'.symm) (this.symm.trans h')
  exact (hχ k v).trans (by rw [hX, hc k hk, one_smul])

theorem Gc_inUnitaryCompactSubgroup (hι : IsStandardIdentification j M ι) {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) :
    InUnitaryCompactSubgroup D (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k) := by
  obtain ⟨sg, hsg⟩ := hι.inf
  have hu : ∀ ψ, Phi D j ψ → (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k ψ).val ∈ Matrix.unitaryGroup (Fin D.N) ℂ := by
    intro ψ hp
    have h1 := congrArg (fun u : GL (Fin (M.n + 1)) ℂ => u.val) (hsg k ψ hp)
    have hU := K_unit hk (plQ ψ)
    have hU' : (if sg ψ then k (plQ ψ) else Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (k (plQ ψ))).val ∈
        Matrix.unitaryGroup (Fin (M.n + 1)) ℂ := by
      split_ifs
      · exact hU
      · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        show ((k (plQ ψ)).val.map (starRingEnd ℂ))ᴴ * (k (plQ ψ)).val.map (starRingEnd ℂ) = 1
        have h := congrArg (fun X : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ => X.map (starRingEnd ℂ))
          (Matrix.mem_unitaryGroup_iff'.1 hU)
        simp only [Matrix.map_mul, Matrix.star_eq_conjTranspose, Matrix.map_one _ (map_zero _) (map_one _)] at h
        exact h
    rw [← h1] at hU'
    let r : Matrix (Fin D.N) (Fin D.N) ℂ ≃ₐ[ℂ] Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ :=
      Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN)
    rw [Matrix.mem_unitaryGroup_iff'] at hU' ⊢
    refine r.injective ?_
    rw [map_mul, map_one, show r (star (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k ψ).val) = star (r (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k ψ).val) from rfl]
    exact hU'
  have hkey : ∀ ψ, Phi D j ψ → ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k (cj D ψ) = ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k ψ := by
    intro ψ hp
    have hn : ¬ Phi D j (cj D ψ) := by
      rw [ArtinGaloisProofs.CochainHeckeDifferential.conjEmbedding_eq_conjugate]; exact (ArtinGaloisProofs.CochainHeckeDifferential.phi_xor D j ψ).1 hp
    have h := hu ψ hp
    unfold ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates at h ⊢
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_pos hp] at h
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_neg hn, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_pos hp]
    show inverseTransposeHom₄ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (cj D ψ) _) = _
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.rawH_cj_eq_map_conj D ψ (cj D ψ) rfl]
    set u := ArtinGaloisProofs.DeRhamAugmentation₂.rawH D ψ (ι (k, 1))
    have hs := Matrix.mem_unitaryGroup_iff'.1 h
    have hinv : ((u⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = star u.val :=
      Units.inv_eq_of_mul_eq_one_right (Matrix.mem_unitaryGroup_iff.1 h)
    refine Units.ext ?_
    show (((Matrix.GeneralLinearGroup.map (starRingEnd ℂ) u)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ)ᵀ = u.val
    rw [← map_inv]
    show (((u⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ).map (starRingEnd ℂ))ᵀ = u.val
    rw [hinv]
    ext a b
    simp
  intro ψ
  by_cases hp : Phi D j ψ
  · exact ⟨hkey ψ hp, hu ψ hp⟩
  · have hp' := ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j ψ hp
    have e := hkey _ hp'
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.conjEmbedding_involution] at e
    exact ⟨e.symm, e ▸ hu _ hp'⟩

theorem ad_Gc_frame_eq_sum_adp (hι : IsStandardIdentification j M ι) {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D} (hY : IsBasisVectorTransport j M ι Yf)
    {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) (q : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) :
    ad D (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k) (Yf q) =
      ∑ i, ((((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k i q : ℝ) : ℂ)) • Yf i := by
  have hK := Gc_inUnitaryCompactSubgroup hι hk
  obtain ⟨sg, hsg⟩ := hι.inf
  have hP : ∀ ψ, Phi D j ψ → (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k ψ).val * Yf q ψ =
      (∑ i, (((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k i q : ℝ) : ℂ) • Yf i ψ) * (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k ψ).val := by
    intro ψ hp
    let r : Matrix (Fin D.N) (Fin D.N) ℂ ≃ₐ[ℂ] Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ :=
      Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN)
    let F : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ := fun X =>
      if sg ψ then X else X.map (starRingEnd ℂ)
    have hF : ∀ X Y, F (X * Y) = F X * F Y := fun X Y => by
      simp only [F]; split_ifs; exacts [rfl, Matrix.map_mul]
    have hFs : ∀ (c : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ℝ) (X : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ),
        F (∑ i, c i • X i) = ∑ i, (c i : ℂ) • F (X i) := fun c X => by
      simp only [F]; split_ifs
      · simp [Complex.coe_smul]
      · ext a b; simp [Matrix.sum_apply, Matrix.map_apply, map_sum, Complex.real_smul]
    have hk' : r (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k ψ).val = F ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r k (plQ ψ)) := by
      have := congrArg (fun u : GL (Fin (M.n + 1)) ℂ => u.val) (hsg k ψ hp)
      refine Eq.trans this ?_
      simp only [F]
      split_ifs <;> rfl
    have hY' : ∀ i, r (Yf i ψ) = F (((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i).1 (plQ ψ)) := by
      intro i
      obtain ⟨⟨l, a⟩, rfl⟩ : ∃ x, toLex x = i := ⟨ofLex i, toLex_ofLex i⟩
      have h1 := (hY (toLex ⟨l, a⟩) 0).2
      refine ArtinGaloisProofs.CartanDecompositionInjectivity.exp_inj fun t => ?_
      have h2 := congrArg (fun u : GL (Fin (M.n + 1)) ℂ => u.val)
        (hsg ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y (toLex ⟨l, a⟩)) t) ψ hp)
      rw [(hY (toLex ⟨l, a⟩) t).1] at h2
      have hs := (Classical.epsilon_spec (ArtinGaloisProofs.CochainHeckeDifferential.ex_exists D j (t • Y1 D j (Yf (toLex ⟨l, a⟩))))).2 ψ
      change r (twistedInfiniteCoordinate D j ψ (ex D j (t • Y1 D j (Yf (toLex ⟨l, a⟩)))) : Matrix (Fin D.N) (Fin D.N) ℂ) = _ at h2
      change (twistedInfiniteCoordinate D j ψ (ex D j (t • Y1 D j (Yf (toLex ⟨l, a⟩)))) : Matrix (Fin D.N) (Fin D.N) ℂ) = _ at hs
      replace hs := hs.trans (congrArg NormedSpace.exp (ArtinGaloisProofs.CartanDecompositionInjectivity.rl_smul_Y1_Yf_eq_smul_Yf hY (toLex ⟨l, a⟩) t hp))
      rw [hs] at h2
      have hm : r (NormedSpace.exp (t • Yf (toLex ⟨l, a⟩) ψ)) = NormedSpace.exp (t • r (Yf (toLex ⟨l, a⟩) ψ)) :=
        (NormedSpace.map_exp r r.toLinearMap.continuous_of_finiteDimensional _).trans
          (congrArg NormedSpace.exp (r.toLinearMap.map_smul_of_tower t _))
      refine hm.symm.trans (h2.trans ?_)
      rw [← Complex.coe_smul]
      have hr : ∀ (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n), (g (plQ ψ)).val = (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r g (plQ ψ) := fun g => rfl
      have hex := congrFun ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r_ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y (toLex ⟨l, a⟩)) t) (plQ ψ)
      replace hex := ((hr _).trans hex).trans (NormedSpace.map_exp (Pi.evalRingHom
        (fun _ : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I => Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) (plQ ψ)) (continuous_apply (plQ ψ)) _)
      change _ = NormedSpace.exp (t • ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y (toLex ⟨l, a⟩)).1 (plQ ψ)) at hex
      simp only [F]
      split_ifs
      · rw [hex, Complex.coe_smul]
      · show ((_ : GL (Fin (M.n + 1)) ℂ).val).map (starRingEnd ℂ) = _
        rw [hex]
        let cc : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ →+* Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ :=
          (starRingEnd ℂ).mapMatrix
        refine (NormedSpace.map_exp cc (continuous_id.matrix_map Complex.continuous_conj) _).trans ?_
        congr 1
        ext x y
        simp [cc, Complex.real_smul]
    refine r.injective ?_
    have he := congrArg F (congrFun ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adjointNoncompactEq k hk q) (plQ ψ))
    change F ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r k (plQ ψ) * ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y q).1 (plQ ψ)) =
      F ((∑ i, (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k i q • ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i).1) (plQ ψ) * (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r k (plQ ψ)) at he
    rw [show (∑ i, (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k i q • ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i).1) (plQ ψ) =
      ∑ i, (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k i q • ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i).1 (plQ ψ) from Finset.sum_apply _ _ _] at he
    replace he := (hF _ _).symm.trans (he.trans ((hF _ _).trans (congrArg (fun z => z * F ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r k (plQ ψ)))
      (hFs (fun i => (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k i q) (fun i => ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i).1 (plQ ψ))))))
    rw [← hk', ← hY'] at he
    simp only [← hY'] at he
    rw [map_mul, map_mul, map_sum, he]
    congr 1
  funext ψ
  rw [Finset.sum_apply]
  show (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k ψ).val * Yf q ψ * ((ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι k ψ)⁻¹ : GL (Fin D.N) ℂ).val = _
  by_cases hp : Phi D j ψ
  · rw [hP ψ hp, Units.mul_inv_cancel_right]; rfl
  · have hp' := ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j ψ hp
    have e : ∀ i, Yf i ψ = -(Yf i (cj D ψ)) := fun i => by
      conv_lhs => rw [← ArtinGaloisProofs.DeRhamAugmentation₂.conjEmbedding_involution D ψ]
      exact (ArtinGaloisProofs.DeterminantTwistForms.frame_Y2_eq_zero_and_rl_and_cj hι hY i).2.2 _
    rw [← (hK ψ).1, e q, mul_neg, neg_mul, hP _ hp', Units.mul_inv_cancel_right, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, e i, smul_neg]

end ArtinGaloisProofs.CochainLevelInvariance
