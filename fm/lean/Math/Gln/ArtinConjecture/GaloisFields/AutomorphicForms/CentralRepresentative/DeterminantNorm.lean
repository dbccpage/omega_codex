import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.CentralDirection
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.HorizontalRepresentative
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.StandardIdentification
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Twist
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CentralOneFormRepresentative
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open ArtinGaloisProofs.StandardAdelicIdentification (toAdelicGroup cE)

theorem pow_bd {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) (hU : IsCompact (U : Set G)) (f : G →* ℝ)
    (hf : Continuous f) (hp : ∀ g, 0 < f g) {g : G} (hg : g ∈ U) : f g = 1 := by
  obtain ⟨C, hC⟩ := (hU.image hf).bddAbove
  have h1 : ∀ x ∈ U, f x ≤ 1 := fun x hx => by
    by_contra h
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (lt_of_not_ge h)
    have := hC ⟨x ^ m, U.pow_mem hx m, map_pow f x m⟩
    linarith
  refine le_antisymm (h1 g hg) ?_
  have h3 : f g⁻¹ * f g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  nlinarith [h1 g⁻¹ (U.inv_mem hg), hp g, hp g⁻¹]

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
variable (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)

def DeterminantAbsoluteValue (h : RamanujanSelberg.G D.K D.N) : ℝ := AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (toAdelicGroup M.hN h))

theorem detNorm_pos₂ (h : RamanujanSelberg.G D.K D.N) : 0 < DeterminantAbsoluteValue M h := AutomorphicRepresentationsGL.ideleNorm_pos₂ _
theorem detNorm_mul (g h : RamanujanSelberg.G D.K D.N) : DeterminantAbsoluteValue M (g * h) = DeterminantAbsoluteValue M g * DeterminantAbsoluteValue M h := by
  rw [DeterminantAbsoluteValue, map_mul, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃]; rfl

theorem twf_eq_detNorm_iota_rpow (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (s : ℝ) :
    ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s x = ((DeterminantAbsoluteValue M (ArtinGaloisProofs.StandardAdelicIdentification.iota M x) ^ s : ℝ) : ℂ) := by
  rw [DeterminantAbsoluteValue, ArtinGaloisProofs.StandardAdelicIdentification.toGA_iota_eq_eH_symm]; rfl

def nw (h : RamanujanSelberg.G D.K D.N) (w : AutomorphicRepresentationsGL.CP D.K) : ℝ :=
  ‖(Matrix.GeneralLinearGroup.map (RamanujanSelberg.AdelicModelIsomorphism.co w) h).val.det‖

theorem det_cG {n N : ℕ} (e : N = n + 1) {R : Type} [CommRing R] (g : GL (Fin N) R) :
    (ArtinGalois.HarmonicCochainModel.cG e R g).val.det = g.val.det := Matrix.det_submatrix_equiv_self (finCongr e).symm g.val

theorem determinantAbsoluteValue_eq_prod (h : RamanujanSelberg.G D.K D.N) :
    DeterminantAbsoluteValue M h = (∏ w : AutomorphicRepresentationsGL.CP D.K, nw h w ^ 2) * AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det (ArtinGalois.HarmonicCochainModel.cG M.hN _ (adelicFinitePart D h))) := by
  rw [DeterminantAbsoluteValue, AutomorphicRepresentationsGL.ideleNorm_eq_prod, Finset.prod_eq_one (fun w _ => absurd (IsTotallyComplex.isComplex w.1)
    (InfinitePlace.not_isComplex_iff_isReal.2 w.2)), one_mul]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => ?_) (congrArg (fun g => AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det g)) ?_)
  · rw [nw, ← det_cG M.hN]
    exact congrArg (fun g : GL (Fin (M.n + 1)) ℂ => ‖g.val.det‖ ^ 2) (ArtinGaloisProofs.StandardAdelicIdentification.cG_map M.hN (RamanujanSelberg.AdelicModelIsomorphism.co w) h).symm
  · exact (ArtinGaloisProofs.StandardAdelicIdentification.cG_map M.hN (RingHom.snd _ _) h).symm

theorem norm_det_twc_eq_nw (j : DworkFamily.St.Qb →+* ℂ) {τ : D.K →+* ℂ} (hP : Phi D j τ) (h : RamanujanSelberg.G D.K D.N) :
    ‖(twistedInfiniteCoordinate D j τ h).val.det‖ = nw h (plQ τ) := by
  rw [twistedInfiniteCoordinate, if_pos hP, ArtinGaloisProofs.StandardAdelicIdentification.twc_eq_ite_map_co]
  split_ifs
  · rfl
  · show ‖(((starRingEnd ℂ).mapMatrix (Matrix.GeneralLinearGroup.map (RamanujanSelberg.AdelicModelIsomorphism.co (plQ τ)) h).val)).det‖ = _
    rw [← RingHom.map_det, Complex.norm_conj]; rfl

theorem phi_at (j : DworkFamily.St.Qb →+* ℂ) (w : AutomorphicRepresentationsGL.CP D.K) : ∃ τ, Phi D j τ ∧ plQ τ = w := by
  by_cases h : Phi D j (AutomorphicRepresentationsGL.coE w)
  · exact ⟨_, h, Subtype.ext (InfinitePlace.mk_embedding w.1)⟩
  · refine ⟨_, ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j _ h, Subtype.ext ?_⟩
    show InfinitePlace.mk _ = w.1
    rw [← ArtinGaloisProofs.DeRhamAugmentation₂.conjugate_eq_conjEmbedding, InfinitePlace.mk_conjugate_eq]; exact InfinitePlace.mk_embedding w.1

theorem detNorm_eq_pow_of_finite_part_eq_one (j : DworkFamily.St.Qb →+* ℂ) (h : RamanujanSelberg.G D.K D.N) (hf : adelicFinitePart D h = 1) (r : ℝ)
    (hr : ∀ τ, Phi D j τ → ‖(twistedInfiniteCoordinate D j τ h).val.det‖ = r) : DeterminantAbsoluteValue M h = (r ^ 2) ^ Fintype.card (AutomorphicRepresentationsGL.CP D.K) := by
  rw [determinantAbsoluteValue_eq_prod, hf, map_one, map_one, AutomorphicRepresentationsGL.finiteIdelicNorm_one, mul_one]
  refine (Finset.prod_congr rfl fun w _ => ?_).trans (Finset.prod_const _)
  obtain ⟨τ, hP, rfl⟩ := phi_at j w
  rw [← norm_det_twc_eq_nw j hP, hr τ hP]

theorem detNorm_rational_eq_one (γ : GL (Fin D.N) D.K) : DeterminantAbsoluteValue M (rationalPointsToAdelic D γ) = 1 := by
  have h : ArtinGaloisProofs.StandardAdelicIdentification.toAdelicGroup M.hN (rationalPointsToAdelic D γ) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ D.K _ (ArtinGalois.HarmonicCochainModel.cG M.hN _ γ) := by
    have := ArtinGaloisProofs.StandardAdelicIdentification.toGA_iota_eq_eH_symm M ((ArtinGaloisProofs.StandardAdelicIdentification.iota M).symm (rationalPointsToAdelic D γ))
    rw [MulEquiv.apply_symm_apply, ArtinGaloisProofs.StandardAdelicIdentification.symm_rat] at this
    exact this.trans (ContinuousMulEquiv.symm_apply_apply _ _)
  rw [DeterminantAbsoluteValue, h, AutomorphicRepresentationsGL.adelicDet_rational, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one]

theorem detNorm_eq_one_of_mem_level {U : Subgroup (FiniteAdelicGL₁₁ D)} {S' : Set (RamanujanSelberg.Pl D.K)} (hL : Lev D U Uw S') {u : FiniteAdelicGL₁₁ D} (hu : u ∈ U) {h : RamanujanSelberg.G D.K D.N}
    (hh : IsFinPartA D u h) : DeterminantAbsoluteValue M h = 1 := by
  have hf : adelicFinitePart D h = u := Units.ext (Matrix.ext fun a b => (hh a b).2)
  have hn : ∀ w, nw h w = 1 := fun w => by
    have e : Matrix.GeneralLinearGroup.map (RamanujanSelberg.AdelicModelIsomorphism.co w) h = 1 := Units.ext (Matrix.ext fun a b => by
      show RamanujanSelberg.AdelicModelIsomorphism.co w (h.val a b) = _
      have key : ∀ x y : RamanujanSelberg.Ad D.K, x.1 = y.1 → RamanujanSelberg.AdelicModelIsomorphism.co w x = RamanujanSelberg.AdelicModelIsomorphism.co w y := fun x y e => by
        show (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2) (x.1 w.1) = (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2) (y.1 w.1)
        rw [e]
      rw [key (h.val a b) (if a = b then 1 else 0) ((hh a b).1.trans (by split_ifs <;> rfl)), Matrix.GeneralLinearGroup.coe_one]
      by_cases hab : a = b
      · rw [if_pos hab, map_one, Matrix.one_apply, if_pos hab]
      · rw [if_neg hab, map_zero, Matrix.one_apply, if_neg hab])
    rw [nw, e, Units.val_one, Matrix.det_one, norm_one]
  rw [determinantAbsoluteValue_eq_prod, hf]
  simp only [hn, one_pow, Finset.prod_const_one, one_mul]
  refine finprod_eq_one_of_forall_eq_one fun v => ?_
  obtain ⟨g, hg, hgu⟩ := (hL.1.1 u).1 hu v
  have hd : AutomorphicRepresentationsGL.ev v (ArtinGalois.HarmonicCochainModel.cG M.hN _ u).val.det = g.val.det := by
    rw [det_cG, RingHom.map_det, hgu]; rfl
  show ‖AutomorphicRepresentationsGL.ev v (ArtinGalois.HarmonicCochainModel.cG M.hN _ u).val.det‖ = 1
  rw [hd]
  refine pow_bd (Uw v) (hL.2.2.2.1 v).2
    { toFun := fun g : GL (Fin D.N) (v.adicCompletion D.K) => ‖g.val.det‖, map_one' := by simp
      map_mul' := fun a b => by simp [norm_mul] } ?_ ?_ hg
  · exact continuous_norm.comp Units.continuous_val.matrix_det
  · exact fun a => norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero

variable {j : DworkFamily.St.Qb →+* ℂ}

theorem cont_det_exp : ContDiff ℝ ArtinGaloisProofs.drd.sm (fun X : Matrix (Fin D.N) (Fin D.N) ℂ => ‖(NormedSpace.exp X).det‖) := by
  have h1 : ContDiff ℝ ArtinGaloisProofs.drd.sm (fun X : Matrix (Fin D.N) (Fin D.N) ℂ => NormedSpace.exp X) :=
    contDiff_iff_contDiffAt.2 fun X => (NormedSpace.exp_analytic X).contDiffAt
  have h2 : ContDiff ℝ ArtinGaloisProofs.drd.sm (fun X : Matrix (Fin D.N) (Fin D.N) ℂ => (NormedSpace.exp X).det) := by
    simp only [Matrix.det_apply]
    refine ContDiff.sum fun p _ => ContDiff.const_smul _ ?_
    refine contDiff_prod fun a _ => ?_
    exact ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ (p a) a)).contDiff).comp h1
  exact h2.norm ℂ fun X => ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp X)).ne_zero

theorem contDiff_detNorm_exp : ContDiff ℝ ArtinGaloisProofs.drd.sm (fun Y : RealLieAlgebraCoordinates D j => DeterminantAbsoluteValue M (ex D j Y)) := by
  have e : (fun Y : RealLieAlgebraCoordinates D j => DeterminantAbsoluteValue M (ex D j Y)) = fun Y : RealLieAlgebraCoordinates D j =>
      ∏ w : AutomorphicRepresentationsGL.CP D.K, ‖(NormedSpace.exp (rl D j Y (phi_at j w).choose)).det‖ ^ 2 := by
    funext Y
    rw [determinantAbsoluteValue_eq_prod, ArtinGaloisProofs.DeRhamAugmentation₂.finitePart_archExp, map_one, map_one, AutomorphicRepresentationsGL.finiteIdelicNorm_one, mul_one]
    refine Finset.prod_congr rfl fun w _ => ?_
    obtain ⟨hP, hw⟩ := (phi_at j w).choose_spec
    conv_lhs => rw [← hw, ← norm_det_twc_eq_nw j hP, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom_ex, ArtinGaloisProofs.DeRhamAugmentation₂.coe_eU_eq_exp]
  rw [e]
  refine contDiff_prod fun w _ => (cont_det_exp.comp ?_).pow 2
  set p : {τ // Phi D j τ} := ⟨_, (phi_at j w).choose_spec.1⟩ with hp
  have e2 : (fun Y : RealLieAlgebraCoordinates D j => rl D j Y (phi_at j w).choose) = fun Y : RealLieAlgebraCoordinates D j => Matrix.of (Y p) :=
    funext fun Y => ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_of_mem D j Y _ p.2
  rw [e2]
  let L : RealLieAlgebraCoordinates D j →ₗ[ℝ] Matrix (Fin D.N) (Fin D.N) ℂ :=
    { toFun := fun Y => Matrix.of (Y p), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).contDiff

theorem detNorm_cA_eq_exp (t : ℝ) : DeterminantAbsoluteValue M (cA D j t) = Real.exp (t * (2 * Fintype.card (AutomorphicRepresentationsGL.CP D.K) * D.N)) := by
  rw [detNorm_eq_pow_of_finite_part_eq_one M j (cA D j t) (ArtinGaloisProofs.DeRhamAugmentation₂.finitePart_archExp D j _) (Real.exp t ^ D.N) fun τ hP => ?_]
  · rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
  · rw [show twistedInfiniteCoordinate D j τ (cA D j t) = cK D j t τ from (ArtinGaloisProofs.drd.kap_inf D j (Z1 D j) t).2 τ, cK_val_eq_exp, zV, if_pos hP]
    rw [show ((t : ℂ) • (1 : Matrix (Fin D.N) (Fin D.N) ℂ)) = Matrix.diagonal (fun _ => (t : ℂ)) by
      ext a b; by_cases h : a = b <;> simp [h, Matrix.one_apply, Matrix.diagonal],
      Matrix.exp_diagonal, Matrix.det_diagonal]
    simp [norm_prod, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp]

theorem detNorm_eq_one_of_unitaryCompact {κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ} (hκ : InUnitaryCompactSubgroup D κ) {h : RamanujanSelberg.G D.K D.N} (hh : IsInfK D j κ h) : DeterminantAbsoluteValue M h = 1 := by
  rw [detNorm_eq_pow_of_finite_part_eq_one M j h (Units.ext (Matrix.ext fun a b => by
    show (h.val a b).2 = _; rw [hh.1, Units.val_one, Matrix.one_apply])) 1 fun τ _ => ?_, one_pow, one_pow]
  rw [hh.2 τ]
  exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary (hκ τ).2)

def tau (h : RamanujanSelberg.G D.K D.N) : ℝ := Real.log (DeterminantAbsoluteValue M h) / (2 * Fintype.card (AutomorphicRepresentationsGL.CP D.K) * D.N)

include M in
theorem den_pos : (0 : ℝ) < 2 * Fintype.card (AutomorphicRepresentationsGL.CP D.K) * D.N := by
  have : 0 < Fintype.card (AutomorphicRepresentationsGL.CP D.K) := by
    have ⟨v⟩ : Nonempty (InfinitePlace D.K) := inferInstance
    exact Fintype.card_pos_iff.2 ⟨⟨v, IsTotallyComplex.isComplex v⟩⟩
  have h2 : 0 < D.N := M.hN ▸ M.n.succ_pos
  positivity

theorem isCentralHeight_tau {U : Subgroup (FiniteAdelicGL₁₁ D)} {S' : Set (RamanujanSelberg.Pl D.K)} (hL : Lev D U Uw S') : IsCentralHeight D j U (tau M) := by
  have hm : ∀ g h, tau M (g * h) = tau M g + tau M h := fun g h => by
    rw [tau, tau, tau, detNorm_mul, Real.log_mul (detNorm_pos₂ M g).ne' (detNorm_pos₂ M h).ne', add_div]
  have h1 : ∀ h, DeterminantAbsoluteValue M h = 1 → tau M h = 0 := fun h e => by rw [tau, e, Real.log_one, zero_div]
  refine ⟨fun x => ?_, fun x t => ?_, fun γ x => ?_, fun u hu h x hh => ?_, fun κ hκ h hh x => ?_⟩
  · simp only [hm]
    exact contDiff_const.add (((contDiff_detNorm_exp M).log fun Y => (detNorm_pos₂ M _).ne').div_const _)
  · rw [hm]; congr 1
    rw [tau, detNorm_cA_eq_exp, Real.log_exp, mul_div_assoc, div_self (den_pos M).ne', mul_one]
  · rw [hm, h1 _ (detNorm_rational_eq_one M γ), zero_add]
  · rw [hm, h1 _ (detNorm_eq_one_of_mem_level M hL hu hh), add_zero]
  · rw [hm, h1 _ (detNorm_eq_one_of_unitaryCompact M hκ hh), add_zero]

end ArtinGaloisProofs.CentralOneFormRepresentative
