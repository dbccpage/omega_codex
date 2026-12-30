import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.HermitianAction
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z
open scoped ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6quo
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def cc (g : GL (Fin N) K) : ℝ := (|Algebra.norm ℚ g.val.det| : ℚ) ^ N

theorem det_ne (g : GL (Fin N) K) : g.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det_ne_zero g)

theorem cc_pos (g : GL (Fin N) K) : 0 < cc g :=
  pow_pos (Rat.cast_pos.2 (abs_pos.2 (Algebra.norm_ne_zero_iff.2 (det_ne g)))) N

theorem cc_inv (g : GL (Fin N) K) : cc g⁻¹ = (cc g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [cc, cc, ← mul_pow, ← Rat.cast_mul, ← abs_mul, ← map_mul, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.det_one, map_one, abs_one, Rat.cast_one, one_pow]

def coneActionLinear₂ (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H :=
  LinearMap.pi fun σ => hermitianCongruence (g.val.map σ.1) ∘ₗ LinearMap.proj σ

theorem coneActionLinear_apply (g : GL (Fin N) K) (x : X.H) : coneActionLinear₂ X g x = X.act g x := rfl

theorem hermitianMatrix_act₄ (g : GL (Fin N) K) (x : X.H) (σ : X.Φ) :
    hm (X.act g x σ) = g.val.map σ.1 * hm (x σ) * (g.val.map σ.1)ᴴ := hm_conjL_eq_mul_conjTranspose _ _

theorem act_mul (g h : GL (Fin N) K) (x : X.H) : X.act (g * h) x = X.act g (X.act h x) := by
  funext σ
  have e : (g * h).val.map σ.1 = g.val.map σ.1 * h.val.map σ.1 := Matrix.map_mul
  show hermitianCongruence ((g * h).val.map σ.1) (x σ) = hermitianCongruence _ (hermitianCongruence _ (x σ))
  rw [e, hermitianCongruence_mul]

theorem act_one (x : X.H) : X.act 1 x = x := by
  funext σ
  show hermitianCongruence ((1 : GL (Fin N) K).val.map σ.1) (x σ) = x σ
  rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), hermitianCongruence_one]

theorem map_unit (g : GL (Fin N) K) (σ : K →+* ℂ) : IsUnit (g.val.map σ) :=
  g.isUnit.map σ.mapMatrix

theorem act_cone (g : GL (Fin N) K) {x : X.H} (h : x ∈ X.cone) : X.act g x ∈ X.cone :=
  fun σ => posDef_hermitianCongruence (map_unit g σ.1) (h σ)

theorem act_cone_iff (g : GL (Fin N) K) {x : X.H} : X.act g x ∈ X.cone ↔ x ∈ X.cone := by
  refine ⟨fun h => ?_, act_cone X g⟩
  have := act_cone X g⁻¹ h
  rwa [← act_mul, inv_mul_cancel, act_one] at this

theorem cone_meas : MeasurableSet X.cone := by
  have : X.cone = ⋂ σ : X.Φ, (fun x : X.H => x σ) ⁻¹' {y | (hm y).PosDef} := by
    ext x; simp [Setup.cone]
  rw [this]
  exact MeasurableSet.iInter fun σ => measurable_pi_apply σ measurable_posDef

include X in
theorem prod_Phi (x : K) : (∏ σ : X.Φ, ‖σ.1 x‖ ^ 2 : ℝ) = ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  have h' := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_prod] at h'
  rw [show (algebraMap ℚ ℂ) (Algebra.norm ℚ x) = (((Algebra.norm ℚ x : ℚ) : ℝ) : ℂ) by simp,
    Complex.norm_real, Real.norm_eq_abs, ← Rat.cast_abs] at h'
  rw [h']
  have e : (∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖) = ∏ σ : K →+* ℂ, ‖σ x‖ :=
    (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ : K →+* ℂ => ‖σ x‖) (fun σ => ‖σ x‖) fun σ => rfl).symm
  rw [e, ← Finset.prod_mul_prod_compl X.Φ (fun σ : K →+* ℂ => ‖σ x‖),
    Finset.prod_coe_sort X.Φ (fun σ => ‖σ x‖ ^ 2)]
  have e2 : ∏ σ ∈ X.Φᶜ, ‖σ x‖ = ∏ σ ∈ X.Φ, ‖σ x‖ := by
    have inv : ∀ τ : K →+* ℂ, (starRingEnd ℂ).comp ((starRingEnd ℂ).comp τ) = τ := fun τ => by ext y; simp
    refine Finset.prod_nbij' (fun τ => (starRingEnd ℂ).comp τ) (fun τ => (starRingEnd ℂ).comp τ) ?_ ?_ ?_ ?_ ?_
    · intro τ h
      simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_compl] at h ⊢
      rw [X.typ] at h; simpa using h
    · intro τ h
      simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_compl] at h ⊢
      exact (X.typ τ).1 h
    · intro τ _; exact inv τ
    · intro τ _; exact inv τ
    · intro τ _; simp
  rw [e2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun σ _ => sq _

theorem det_coneActionLinear (g : GL (Fin N) K) : LinearMap.det (coneActionLinear₂ X g) = cc g := by
  rw [coneActionLinear₂, LinearMap.det_pi]
  simp only [det_hermitianCongruence, cc, pow_mul]
  rw [Finset.prod_pow, ← prod_Phi X]
  congr 1
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [show g.val.map σ.1 = σ.1.mapMatrix g.val from rfl, ← RingHom.map_det]

instance discQ : DiscreteMeasurableSpace (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := ⟨fun _ => trivial⟩

theorem cnt_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.SeparableSpace G] (H : Subgroup G) (ho : IsOpen (H : Set G)) : Countable (G ⧸ H) := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun q : G ⧸ H => {g : G | (g : G ⧸ H) = q}) ?_ ?_ ?_
  · intro a b hab
    exact Set.disjoint_left.2 fun g ha hb => hab (ha.symm.trans hb)
  · intro q
    have e : {g : G | (g : G ⧸ H) = q} = (fun g => g⁻¹ * q.out) ⁻¹' (H : Set G) := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq
    rw [e]; exact ho.preimage (continuous_inv.mul continuous_const)
  · intro q; exact ⟨q.out, QuotientGroup.out_eq' q⟩

instance cntQ : Countable (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
  haveI : SecondCountableTopology (FiniteAdelicGeneralLinear₂ K N) := AutomorphicRepresentationsGL.secondCountable_units₂
  exact cnt_open X.U X.opn

def coneCylinder : Set X.Z := {z | z.1 ∈ X.cone}

theorem measurableSet_coneCylinder : MeasurableSet (coneCylinder X) := measurable_fst (cone_meas X)

def T (g : GL (Fin N) K) (z : X.Z) : X.Z := (X.act g z.1, iK K N g • z.2)

theorem T_mul (g h : GL (Fin N) K) (z : X.Z) : T X (g * h) z = T X g (T X h z) :=
  Prod.ext (act_mul X g h z.1) (by show iK K N (g * h) • z.2 = _; rw [map_mul, mul_smul]; rfl)

theorem T_one (z : X.Z) : T X 1 z = z :=
  Prod.ext (act_one X z.1) (by show iK K N 1 • z.2 = _; rw [map_one, one_smul])

theorem T_inv (g : GL (Fin N) K) (z : X.Z) : T X g⁻¹ (T X g z) = z := by rw [← T_mul, inv_mul_cancel, T_one]

theorem T_inv' (g : GL (Fin N) K) (z : X.Z) : T X g (T X g⁻¹ z) = z := by rw [← T_mul, mul_inv_cancel, T_one]

theorem continuous_setup_act (g : GL (Fin N) K) : Continuous (X.act g) := (coneActionLinear₂ X g).continuous_of_finiteDimensional

theorem T_meas (g : GL (Fin N) K) : Measurable (T X g) :=
  (((continuous_setup_act X g).measurable).comp measurable_fst).prodMk
    ((Measurable.of_discrete (f := fun q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => iK K N g • q)).comp measurable_snd)

def ConeActionMeasurableEquiv (g : GL (Fin N) K) : X.Z ≃ᵐ X.Z where
  toFun := T X g
  invFun := T X g⁻¹
  left_inv := T_inv X g
  right_inv := T_inv' X g
  measurable_toFun := T_meas X g
  measurable_invFun := T_meas X g⁻¹

instance haarH : (volume : Measure X.H).IsAddHaarMeasure := by
  have i1 : (volume : Measure (Fin N → ℝ)).IsAddHaarMeasure := inferInstance
  have : MeasurableAdd (Fin N → ℝ) := inferInstance
  have : MeasurableAdd (Fin N → Fin N → ℝ) := inferInstance
  have : SigmaFinite (volume : Measure (Fin N → Fin N → ℝ)) := inferInstance
  have i2 : (Measure.pi fun _ : Fin N => (volume : Measure (Fin N → ℝ))).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  exact @Measure.pi.isAddHaarMeasure _ _ _ _ (fun _ : X.Φ => (volume : Measure (Fin N → Fin N → ℝ))) _ _ _ (fun _ => i2) _

theorem map_T (g : GL (Fin N) K) : X.μ.map (T X g) = ENNReal.ofReal (cc g⁻¹) • X.μ := by
  have h1 : (volume : Measure X.H).map (X.act g) = ENNReal.ofReal (cc g⁻¹) • (volume : Measure X.H) := by
    have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure X.H) (f := coneActionLinear₂ X g)
      (by rw [det_coneActionLinear]; exact (cc_pos g).ne')
    rw [det_coneActionLinear, ← cc_inv, abs_of_pos (cc_pos _)] at this
    exact this
  have h2 : (Measure.count : Measure (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)).map (fun q => iK K N g • q) = Measure.count := by
    refine Measure.ext_of_singleton fun q => ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton q),
      show (fun p : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => iK K N g • p) ⁻¹' {q} = {(iK K N g)⁻¹ • q} by
        ext p; simp [eq_inv_smul_iff],
      Measure.count_singleton, Measure.count_singleton]
  show X.μ.map (Prod.map (X.act g) fun q => iK K N g • q) = _
  rw [Setup.μ, ← Measure.map_prod_map _ _ (continuous_setup_act X g).measurable Measurable.of_discrete, h1, h2,
    Measure.prod_smul_left]

theorem setLInt_T (g : GL (Fin N) K) (S : Set X.Z) (f : X.Z → ENNReal) :
    ∫⁻ z in T X g ⁻¹' S, f (T X g z) ∂X.μ = ENNReal.ofReal (cc g⁻¹) * ∫⁻ z in S, f z ∂X.μ := by
  have h := (ConeActionMeasurableEquiv X g).measurableEmbedding
  refine (h.lintegral_map (μ := X.μ.restrict (T X g ⁻¹' S)) f).symm.trans ?_
  show ∫⁻ z, f z ∂((X.μ.restrict ((ConeActionMeasurableEquiv X g) ⁻¹' S)).map (ConeActionMeasurableEquiv X g)) = _
  rw [← h.restrict_map]
  show ∫⁻ z, f z ∂((X.μ.map (T X g)).restrict S) = _
  rw [map_T, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

theorem setInt_T (g : GL (Fin N) K) (S : Set X.Z) (f : X.Z → ℂ) :
    ∫ z in T X g ⁻¹' S, f (T X g z) ∂X.μ = (cc g⁻¹ : ℂ) * ∫ z in S, f z ∂X.μ := by
  have h := (ConeActionMeasurableEquiv X g).measurableEmbedding
  refine (h.integral_map (μ := X.μ.restrict (T X g ⁻¹' S)) f).symm.trans ?_
  show ∫ z, f z ∂((X.μ.restrict ((ConeActionMeasurableEquiv X g) ⁻¹' S)).map (ConeActionMeasurableEquiv X g)) = _
  rw [← h.restrict_map]
  show ∫ z, f z ∂((X.μ.map (T X g)).restrict S) = _
  rw [map_T, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (cc_pos _).le, Complex.real_smul]

theorem out_smul (g : FiniteAdelicGeneralLinear₂ K N) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ∃ u ∈ X.U, (g • q).out = g * q.out * u := by
  have e : g • q = ((g * q.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (g * q.out)
  exact ⟨u.1, u.2, by rw [e]; exact hu⟩

theorem adet_eq_abF_det (a : FiniteAdelicGeneralLinear₂ K N) : Setup.adet a = AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det a) := by
  refine finprod_congr fun w => congrArg norm ?_
  exact (RingHom.map_det (RestrictedProduct.evalRingHom (fun u : RamanujanSelberg.Pl K => u.adicCompletion K) w) a.val).symm

theorem adelicDet_mul₄ (a b : FiniteAdelicGeneralLinear₂ K N) : Setup.adet (a * b) = Setup.adet a * Setup.adet b := by
  rw [adet_eq_abF_det, adet_eq_abF_det, adet_eq_abF_det, map_mul, AutomorphicRepresentationsGL.finiteIdelicNorm_mul]

theorem adelicDet_pos₃ (a : FiniteAdelicGeneralLinear₂ K N) : 0 < Setup.adet a := by rw [adet_eq_abF_det]; exact AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ _

theorem adet_eq_one_of_mem {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) : Setup.adet u = 1 := by
  have hc : Continuous fun a : FiniteAdelicGeneralLinear₂ K N => Setup.adet a := by
    simp only [adet_eq_abF_det]
    exact AutomorphicRepresentationsGL.isLocallyConstant_finiteIdeleNorm.continuous.comp AutomorphicRepresentationsGL.det_cont
  obtain ⟨M, hM⟩ := (X.cptU.image hc).bddAbove
  have hp : ∀ v ∈ X.U, ∀ n : ℕ, Setup.adet v ^ n ≤ M := fun v hv n => by
    refine hM ⟨v ^ n, X.U.pow_mem hv n, ?_⟩
    show Setup.adet (v ^ n) = _
    rw [adet_eq_abF_det, adet_eq_abF_det, map_pow]
    induction n with
    | zero => simp [AutomorphicRepresentationsGL.finiteIdelicNorm_one]
    | succ n ih => rw [pow_succ, AutomorphicRepresentationsGL.finiteIdelicNorm_mul, ih, pow_succ]
  have le : ∀ v ∈ X.U, Setup.adet v ≤ 1 := fun v hv => by
    by_contra h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (not_le.1 h)
    exact absurd (hp v hv n) (not_le.2 hn)
  have h1 : Setup.adet u * Setup.adet u⁻¹ = 1 := by
    rw [← adelicDet_mul₄, mul_inv_cancel, adet_eq_abF_det, map_one, AutomorphicRepresentationsGL.finiteIdelicNorm_one]
  nlinarith [le u hu, le u⁻¹ (X.U.inv_mem hu), adelicDet_pos₃ u]

theorem adet_iK_eq_inv_abs_norm_det (g : GL (Fin N) K) : Setup.adet (iK K N g) = ((|Algebra.norm ℚ g.val.det| : ℚ) : ℝ)⁻¹ := by
  rw [← Rat.cast_inv, ← FinitePlace.prod_eq_inv_abs_norm (det_ne g), ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finprod_congr fun w => ?_
  rw [show (cpt w (iK K N g)).val = (algebraMap K (w.adicCompletion K)).mapMatrix g.val from rfl, ← RingHom.map_det,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  rfl

theorem m_eq (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) : X.m (x, ↑a) = X.detProduct₂ x * Setup.adet a := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U a
  show X.detProduct₂ x * Setup.adet ((a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out) = _
  rw [hu, adelicDet_mul₄, adet_eq_one_of_mem X u.2, mul_one]

theorem m_T (g : GL (Fin N) K) (z : X.Z) : X.m (T X g z) = X.m z := by
  obtain ⟨u, hu, e⟩ := out_smul X (iK K N g) z.2
  show X.detProduct₂ (X.act g z.1) * Setup.adet (iK K N g • z.2).out = X.detProduct₂ z.1 * Setup.adet z.2.out
  rw [e, adelicDet_mul₄, adelicDet_mul₄, adet_eq_one_of_mem X hu, mul_one, adet_iK_eq_inv_abs_norm_det]
  have hd : X.detProduct₂ (X.act g z.1) = ((|Algebra.norm ℚ g.val.det| : ℚ) : ℝ) * X.detProduct₂ z.1 := by
    rw [← prod_Phi X, Setup.detProduct₂, Setup.detProduct₂, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [hermitianMatrix_act₄, det_mul, det_mul, det_conjTranspose, show g.val.map σ.1 = σ.1.mapMatrix g.val from rfl,
      ← RingHom.map_det, mul_comm _ (star _), ← mul_assoc, mul_comm (star _) _, Complex.star_def, Complex.mul_conj']
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [hd]
  have : ((|Algebra.norm ℚ g.val.det| : ℚ) : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.2 (abs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 (det_ne g)))
  field_simp

theorem m_meas : Measurable X.m := by
  refine Measurable.mul ?_ ((Measurable.of_discrete (f := fun q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => Setup.adet q.out)).comp measurable_snd)
  refine (Continuous.measurable (f := X.detProduct₂) ?_).comp measurable_fst
  exact continuous_finsetProd _ fun σ _ =>
    continuous_re.comp (continuous_hermitianMatrix₂.comp (continuous_apply σ)).matrix_det

end ArtinGaloisProofs.z6quo
