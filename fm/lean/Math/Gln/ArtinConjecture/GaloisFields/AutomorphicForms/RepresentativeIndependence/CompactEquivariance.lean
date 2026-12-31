import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RepresentativeIndependence.CompactCoordinates
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RepresentativeIndependence.FinitePart
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RepresentativeIndependence.LogDeterminantNorm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RepresentativeIndependence.SmoothTranslate
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeChainMap.InfinitePart
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Untwisting.ExponentialDerivative
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.ArchimedeanComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.IntertwiningDerivative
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
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {U : Subgroup (FiniteAdelicGL₁₁ D)}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N} {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)}
  {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D} {tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ}

theorem tw_exp (hW : IsRealPowerOfAbsDet M tw) : ∃ s : ℝ, ∀ x, tw x = ((Real.exp (s * logIdeleNormDet x) : ℝ) : ℂ) := by
  obtain ⟨s, hs⟩ := hW
  refine ⟨s, fun x => ?_⟩
  rw [hs x, Real.rpow_def_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _), mul_comm]
  rfl

theorem tw_left (hW : IsRealPowerOfAbsDet M tw) (y x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (h : logIdeleNormDet y = 0) : tw (y * x) = tw x := by
  obtain ⟨s, hs⟩ := tw_exp hW
  rw [hs, hs, logIdeleNormDet_mul, h, zero_add]

theorem tw_right (hW : IsRealPowerOfAbsDet M tw) (x y : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (h : logIdeleNormDet y = 0) : tw (x * y) = tw x := by
  obtain ⟨s, hs⟩ := tw_exp hW
  rw [hs, hs, logIdeleNormDet_mul, h, add_zero]

theorem transportedForm_apply (k : ℕ) (ω : Alt D V k) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n)
    (p : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) :
    TfQ M ι ev Yf tw k ω x p = if h : p.1.card = k then tw x * ev (ω (fun m => Yf (p.1.orderEmbOfFin h m)) (ι x)) p.2 else 0 := rfl

theorem transportedForm_rationalPoint_mul (hI : IsStandardIdentification j M ι) (hW : IsRealPowerOfAbsDet M tw) {k : ℕ} {ω : Om D j ρi U k} (hinv : ∀ γ, DifferentialFormsRep D j ρi U k γ ω = ω)
    (γ : GL (Fin D.N) D.K) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    TfQ M ι ev Yf tw k ω (ι.symm (rationalPointsToAdelic D γ) * x) = TfQ M ι ev Yf tw k ω x := by
  funext p
  rw [transportedForm_apply, transportedForm_apply, tw_left hW _ _ (logIdeleNormDet_rationalPoint hI γ)]
  split_ifs with h
  · have e : (ω : Alt D V k) (fun m => Yf (p.1.orderEmbOfFin h m)) (ι x) =
        (ω : Alt D V k) (fun m => Yf (p.1.orderEmbOfFin h m)) (rationalPointsToAdelic D γ * ι x) := by
      have h2 := congrArg (fun w : Om D j ρi U k => (w : Alt D V k) (fun m => Yf (p.1.orderEmbOfFin h m)) (ι x)) (hinv γ⁻¹)
      refine h2.symm.trans ?_
      show (ω : Alt D V k) _ ((rationalPointsToAdelic D γ⁻¹)⁻¹ * ι x) = _
      rw [map_inv, inv_inv]
    rw [map_mul, MulEquiv.apply_symm_apply, e]
  · rfl

theorem fin_mem (hI : IsStandardIdentification j M ι) (hP : IsProd D U Uw) {u : AutomorphicCohomology.GfN D.K M.n}
    (hu : ∀ w, ∃ h ∈ Uw w, ArtinGalois.HarmonicCochainModel.cG M.hN _ h = ArithmeticGroupCohomology.localComponentGL w ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv u)) :
    adelicFinitePart D (ι (1, u)) ∈ U := by
  refine (hP.1 _).2 fun w => ?_
  obtain ⟨h, hm, he⟩ := hu w
  refine ⟨h, hm, ?_⟩
  have e : h = ArithmeticGroupCohomology.localComponentGL w (adelicFinitePart D (ι ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n), u))) :=
    (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_bij M.hN _).injective (he.trans (fin_comp hI u w).symm)
  rw [e]
  rfl

theorem fin_part (hI : IsStandardIdentification j M ι) (u : AutomorphicCohomology.GfN D.K M.n) :
    IsFinPartA D (adelicFinitePart D (ι (1, u))) (ι (1, u)) := by
  obtain ⟨h', hh⟩ : ∃ h', IsFinPartA D (adelicFinitePart D (ι ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n), u))) h' := ⟨_, ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_finiteAdelicLift D _⟩
  have e : ι (1, u) = h' := ArtinGaloisProofs.DeRhamAugmentation₂.eq_of_finitePart_twistedCoordHom D j _ _ (((ArtinGaloisProofs.CochainHeckeDifferential.isFinPartA_iff_infinitePart_finitePart D _ _).1 hh).2).symm fun τ hτ => by
    rw [← ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ← ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, hI.inf1, ArtinGaloisProofs.AutomorphicUntwisting.twistingFactor_finitePart j hh]
  rw [← e] at hh
  exact hh

theorem transportedForm_mul_level (hI : IsStandardIdentification j M ι) (hW : IsRealPowerOfAbsDet M tw) (hP : IsProd D U Uw)
    (hc : ∀ w, IsCompact (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K)))) {k : ℕ} (ω : Om D j ρi U k)
    {u : AutomorphicCohomology.GfN D.K M.n} (hu : ∀ w, ∃ h ∈ Uw w, ArtinGalois.HarmonicCochainModel.cG M.hN _ h = ArithmeticGroupCohomology.localComponentGL w ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv u))
    (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    TfQ M ι ev Yf tw k ω (x.1, x.2 * u) = TfQ M ι ev Yf tw k ω x := by
  have hx : ((x.1, x.2 * u) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) = x * (1, u) := Prod.ext (mul_one x.1).symm rfl
  funext p
  rw [hx, transportedForm_apply, transportedForm_apply, tw_right hW _ _ (logIdeleNormDet_level hc hu)]
  split_ifs with h
  · rw [map_mul, ω.2.2.2.1 _ _ (fin_mem hI hP hu) _ _ (fin_part hI u)]
  · rfl

theorem exists_local_and_character_eq_one_of_mem_level {u : AutomorphicCohomology.GfN D.K M.n} (hu : u ∈ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) :
    (∀ w, ∃ h ∈ Uw w, ArtinGalois.HarmonicCochainModel.cG M.hN _ h = ArithmeticGroupCohomology.localComponentGL w ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv u)) ∧ ((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ ⟨u, hu⟩ : ℂ) = 1 := by
  have key : ∀ L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa D.K (M.n + 1)), L = ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodGL fun w => (Uw w).map (ArtinGalois.HarmonicCochainModel.cG M.hN (w.adicCompletion D.K))) →
      ∀ (v : ArithmeticGroupCohomology.GLa D.K (M.n + 1)) (hv : v ∈ L.K), (∀ w, ∃ h ∈ Uw w, ArtinGalois.HarmonicCochainModel.cG M.hN _ h = ArithmeticGroupCohomology.localComponentGL w v) ∧ (L.χ ⟨v, hv⟩ : ℂ) = 1 := by
    rintro L rfl v hv
    refine ⟨fun w => ?_, rfl⟩
    have := Subgroup.mem_iInf.1 hv w
    exact Subgroup.mem_map.1 this
  exact key M.L M.hL _ hu

theorem contDiff_matrix_family_entry (p : AutomorphicRepresentationsGL.CP D.K) (a b : Fin (M.n + 1)) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    fun X : AutomorphicRepresentationsGL.CP D.K → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ => X p a b :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := fun X => X p a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      (AutomorphicRepresentationsGL.CP D.K → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) →ₗ[ℝ] ℂ)).contDiff

theorem smooth_logIdeleNormDet (y : AutomorphicCohomology.GfN D.K M.n) :
    UnitaryBaseChange.IsLocallySmoothRestriction (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG fun x => logIdeleNormDet ((x, y) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) := by
  set c : ℝ := AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv y)) with hc
  let G : (AutomorphicRepresentationsGL.CP D.K → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) → ℝ := fun X => (∏ p, ‖(X p).det‖ ^ 2) * c
  have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := by
    refine ContDiff.mul (contDiff_prod fun p _ => ?_) contDiff_const
    refine ContDiff.norm_sq ℂ ?_
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun a _ => contDiff_matrix_family_entry p _ _)
  have he : ∀ x, G ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.r x) = AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm (x, y))) := fun x =>
    (ideleNorm_det_eq_prod_mul_finite x y).symm
  refine UnitaryBaseChange.IsLocallySmoothRestriction.of_ev fun x => ⟨fun X => Real.log (G X), ?_, Filter.Eventually.of_forall fun z => congrArg Real.log (he z).symm⟩
  have hp : G ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.r x) ≠ 0 := by rw [he]; exact (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne'
  filter_upwards [hG.continuous.continuousAt.eventually_ne hp] with X hX
  exact hG.contDiffAt.log hX

theorem smooth_TfQ (hI : IsStandardIdentification j M ι) (hW : IsRealPowerOfAbsDet M tw) {k : ℕ} (ω : Om D j ρi U k) :
    AutomorphicCohomology.IsSmoothForm (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) (TfQ M ι ev Yf tw k ω) := by
  intro y
  refine UnitaryBaseChange.IsLocallySmoothRestriction.pi fun p => ?_
  by_cases h : p.1.card = k
  · simp only [transportedForm_apply, dif_pos h]
    obtain ⟨s, hs⟩ := tw_exp hW
    have h1 : UnitaryBaseChange.IsLocallySmoothRestriction (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG fun x => tw ((x, y) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) := by
      simp only [hs]
      exact ((smooth_logIdeleNormDet y).comp (f := fun t : ℝ => ((Real.exp (s * t) : ℝ) : ℂ))
        (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))))
    refine h1.mul ?_
    have h2 := smooth_comp_translate_iota hI (ω.2.2.1 (fun m => Yf (p.1.orderEmbOfFin h m)) ((LinearMap.proj p.2).comp ev)) (ι (1, y))
    simp only [← map_mul, Prod.mk_mul_mk, one_mul, mul_one] at h2
    exact h2
  · simp only [transportedForm_apply, dif_neg h]
    exact UnitaryBaseChange.smooth_const_lieGroup 0

theorem lam_eq {κ' : Type} [Fintype κ'] [LinearOrder κ'] (a : Matrix κ' κ' ℝ) {k : ℕ} {P Q : Finset κ'} (hP : P.card = k)
    (hQ : Q.card = k) : Lam a Q P = (Matrix.of fun l m => a (Q.orderEmbOfFin hQ l) (P.orderEmbOfFin hP m)).det := by
  subst hQ
  simp only [Lam, Matrix.of_apply, dif_pos hP]
  rfl

theorem lam_zero {κ' : Type} [Fintype κ'] [LinearOrder κ'] (a : Matrix κ' κ' ℝ) {P Q : Finset κ'} (h : P.card ≠ Q.card) :
    Lam a Q P = 0 := by
  simp only [Lam, Matrix.of_apply, dif_neg h]

theorem lam_orth {κ' : Type} [Fintype κ'] [LinearOrder κ'] (a : Matrix κ' κ' ℝ)
    (h : ∀ i j, (a * aᵀ) i j = if i = j then 1 else 0) (P Q : Finset κ') :
    ∑ T, Lam a P T * Lam a Q T = if P = Q then 1 else 0 := by
  have h1 : a * aᵀ = 1 := Matrix.ext fun i j => (h i j).trans (Matrix.one_apply).symm
  have h3 : Lam a * (Lam a)ᵀ = 1 := by rw [← UnitaryBaseChange.ExteriorMultiplicationMatrices.Lam_transpose', ← UnitaryBaseChange.ExteriorMultiplicationMatrices.Lam_mul', h1, UnitaryBaseChange.ExteriorMultiplicationMatrices.Lam_one']
  have h2 := congrFun (congrFun h3 P) Q
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h2

theorem transportedForm_compact_equivariant (hI : IsStandardIdentification j M ι) (hW : IsRealPowerOfAbsDet M tw) (hY : IsBasisVectorTransport j M ι Yf) {χ : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n → ℂ}
    (hχ : ∀ g v, ev (ρi (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι g) v) = χ g • (M.u.w.W g *ᵥ ev v)) {k : ℕ} (ω : Om D j ρi U k)
    {g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hg : g ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    χ g • ((LocallySymmetricDeRham.complexify₂ (Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp g)) ⊗ₖ M.u.w.W g) *ᵥ TfQ M ι ev Yf tw k ω (x.1 * g, x.2)) =
      TfQ M ι ev Yf tw k ω x := by
  obtain ⟨hk1, hk2⟩ := kap_spec hI hY hg
  set a := (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp g with ha
  have hin : IsInfK D j (ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι g) (ι (g, 1)) := ⟨fun p q => by
      have h := congrArg (fun u : FiniteAdelicGL₁₁ D => u.val p q) (hI.fin1 g)
      simp only [Units.val_one, Matrix.one_apply] at h
      exact h, fun _ => rfl⟩
  have hxg : ι (x.1 * g, x.2) = ι x * ι (g, 1) := by
    rw [← map_mul]
    exact congrArg ι (Prod.ext rfl (mul_one x.2).symm)
  have htw : tw (x.1 * g, x.2) = tw x := by
    rw [show ((x.1 * g, x.2) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) = x * (g, 1) from Prod.ext rfl (mul_one x.2).symm]
    exact tw_right hW _ _ (logIdeleNormDet_maximalCompact hg)
  let T := {P : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) // P.card = k}
  let u : T → (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ) := fun Q => tw x • ev ((ω : Alt D V k) (fun m => Yf (Q.1.orderEmbOfFin Q.2 m)) (ι x))
  have key : ∀ P : T, χ g • (M.u.w.W g *ᵥ (tw x • ev ((ω : Alt D V k) (fun m => Yf (P.1.orderEmbOfFin P.2 m)) (ι (x.1 * g, x.2))))) =
      ∑ Q : T, ((Lam a Q.1 P.1 : ℝ) : ℂ) • u Q := by
    intro P
    have h4 := ω.2.2.2.2 _ hk1 _ hin (fun m => Yf (P.1.orderEmbOfFin P.2 m)) (ι x)
    rw [← hxg] at h4
    have h5 : χ g • (M.u.w.W g *ᵥ ev ((ω : Alt D V k) (fun m => Yf (P.1.orderEmbOfFin P.2 m)) (ι (x.1 * g, x.2)))) =
        ev ((ω : Alt D V k) (fun m => ∑ l, ((a l (P.1.orderEmbOfFin P.2 m) : ℝ) : ℂ) • Yf l) (ι x)) := by
      rw [← hχ, ← h4]
      exact congrArg (fun X => ev ((ω : Alt D V k) X (ι x))) (funext fun m => hk2 _)
    rw [Matrix.mulVec_smul, smul_comm, h5, expand (ω : Alt D V k) Yf _, Finset.sum_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Pi.smul_apply, map_smul, smul_comm]
    congr 1
    rw [lam_eq a P.2 Q.2, ← Complex.ofRealHom_eq_coe, RingHom.map_det]
    rfl
  funext pb
  obtain ⟨P0, b⟩ := pb
  set f := TfQ M ι ev Yf tw k ω with hf
  have step : ∀ T0 : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n), χ g * (∑ c, M.u.w.W g b c * f (x.1 * g, x.2) (T0, c)) =
      ∑ Q, ((Lam a Q T0 : ℝ) : ℂ) * f x (Q, b) := by
    intro T0
    by_cases hT : T0.card = k
    · have h := congrFun (key ⟨T0, hT⟩) b
      rw [Finset.sum_apply] at h
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h
      simp only [hf, transportedForm_apply, dif_pos hT, htw]
      refine h.trans ?_
      refine Eq.symm ?_
      rw [← Finset.sum_filter_of_ne (p := fun Q : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) => Q.card = k) (fun Q _ hne => by
          by_contra hQ; exact hne (by rw [dif_neg hQ, mul_zero])),
        Finset.sum_subtype (p := fun Q : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) => Q.card = k) _ (fun Q => by simp)]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [dif_pos Q.2]
      rfl
    · refine Eq.trans (by simp [hf, transportedForm_apply, dif_neg hT]) (Finset.sum_eq_zero fun Q _ => ?_).symm
      by_cases hQ : Q.card = k
      · rw [lam_zero a (by omega), Complex.ofReal_zero, zero_mul]
      · simp [hf, transportedForm_apply, dif_neg hQ]
  have hLL : ∀ Q, ∑ T0, Lam a P0 T0 * Lam a Q T0 = if P0 = Q then 1 else 0 := by
    intro Q
    convert lam_orth a (fun i j => ?_) P0 Q using 2
    rw [mul_eq_one_comm.1 ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adjointP_orthogonal g hg), Matrix.one_apply]
    congr
  calc (χ g • ((LocallySymmetricDeRham.complexify₂ (Lam a) ⊗ₖ M.u.w.W g) *ᵥ f (x.1 * g, x.2))) (P0, b)
      = ∑ T0, ((Lam a P0 T0 : ℝ) : ℂ) * (χ g * ∑ c, M.u.w.W g b c * f (x.1 * g, x.2) (T0, c)) := by
        simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, smul_eq_mul,
          Finset.mul_sum, LocallySymmetricDeRham.complexify₂, Matrix.map_apply]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ T0, ∑ Q, ((Lam a P0 T0 * Lam a Q T0 : ℝ) : ℂ) * f x (Q, b) := by
        refine Finset.sum_congr rfl fun T0 _ => ?_
        rw [step, Finset.mul_sum]
        exact Finset.sum_congr rfl fun Q _ => by push_cast; ring
    _ = f x (P0, b) := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun Q _ => show _ = ((if P0 = Q then 1 else 0 : ℝ) : ℂ) * f x (Q, b) by
          rw [← hLL Q, Complex.ofReal_sum, Finset.sum_mul]]
        refine (Finset.sum_eq_single P0 (fun Q _ hQ => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
        · rw [if_neg (Ne.symm hQ)]; simp
        · rw [if_pos rfl]; simp

end ArtinGaloisProofs.WedgeCentralDirection
