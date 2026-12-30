import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.UnconjugatedIdentification
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.ParabolicSubgroups
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.ArchimedeanComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CochainRepresentationModel
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section dense
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem loc_ext {X : Type} [Group X] [TopologicalSpace X] [T2Space X] [ContinuousMul X] (f f' : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) →* X)
    (c : Continuous f) (c' : Continuous f') (h : ∀ w t, f (ArithmeticGroupCohomology.localToAdelicGL w t) = f' (ArithmeticGroupCohomology.localToAdelicGL w t)) : f = f' := by
  refine MonoidHom.ext fun x => ?_
  have hy : ∀ T : Finset (Pl K), ∃ y, f y = f' y ∧ ∀ v, AutomorphicRepresentationsGL.Loc.cp v y = if v ∈ T then AutomorphicRepresentationsGL.Loc.cp v x else 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by simp, fun v => by simp⟩
    | insert a T ha ih =>
      obtain ⟨y, hy, hc⟩ := ih
      refine ⟨y * ArithmeticGroupCohomology.localToAdelicGL a (AutomorphicRepresentationsGL.Loc.cp a x), by rw [map_mul, map_mul, hy, h], fun v => ?_⟩
      rw [map_mul, hc]
      by_cases e : v = a
      · subst e
        rw [if_neg ha, if_pos (Finset.mem_insert_self _ _), one_mul]
        exact ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc v _
      · rw [show AutomorphicRepresentationsGL.Loc.cp v (ArithmeticGroupCohomology.localToAdelicGL a (AutomorphicRepresentationsGL.Loc.cp a x)) = 1 from ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc_ne e _, mul_one]
        simp [Finset.mem_insert, e]
  choose y hy hc using hy
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset (Pl K), ∀ v ∉ T₀, AutomorphicRepresentationsGL.Loc.cp v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin m) :=
    ⟨(eventually_cofinite.1 (AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ x)).toFinset, fun v hv => by simpa using hv⟩
  have hu : ∀ T, T₀ ⊆ T → x * (y T)⁻¹ ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin m) := fun T hT => AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => by
    rw [map_mul, map_inv, hc]
    split_ifs with hv
    · rw [mul_inv_cancel]; exact one_mem _
    · rw [inv_one, mul_one]; exact hT₀ v fun h' => hv (hT h')
  have hlim : Tendsto (fun T => x * (y T)⁻¹) atTop (𝓝 1) := by
    refine AutomorphicRepresentationsGL.Loc.Kf_compact.tendsto_nhds_of_unique_mapClusterPt
      (eventually_atTop.2 ⟨T₀, fun T hT => hu T hT⟩) fun z _ hz => AutomorphicRepresentationsGL.Loc.gl_ext fun v => ?_
    have a := hz.continuousAt_comp (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v).continuousAt
    have b : Tendsto (AutomorphicRepresentationsGL.Loc.cp v ∘ fun T => x * (y T)⁻¹) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ({v} : Finset (Pl K))] with T hT
      simp only [Function.comp]
      rw [map_mul, map_inv, hc, if_pos (hT (Finset.mem_singleton_self v)), mul_inv_cancel]
    rw [map_one]
    exact eq_of_nhds_neBot (a.clusterPt.mono b)
  have key : ∀ g : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) →* X, Continuous g → Tendsto (fun T => g (x * (y T)⁻¹)) atTop (𝓝 1) := fun g hg => by
    have := (hg.tendsto 1).comp hlim
    simpa [Function.comp_def] using this
  have e : ∀ T, f (x * (y T)⁻¹) = (f x * (f' x)⁻¹) * f' (x * (y T)⁻¹) := fun T => by
    simp only [map_mul, map_inv, hy]
    group
  have h1 := key f c
  simp only [e] at h1
  have h2 := (key f' c').const_mul (f x * (f' x)⁻¹)
  have := tendsto_nhds_unique h1 (by simpa using h2)
  exact (mul_inv_eq_one.1 this.symm)

end dense

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
  (j : DworkFamily.St.Qb →+* ℂ) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)
  (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N)

theorem iota_fin (hι : IsStandardIdentification j M ι) (gf : AutomorphicCohomology.GfN D.K M.n) :
    ArtinGalois.HarmonicCochainModel.cG M.hN (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) (adelicFinitePart D (ι (1, gf))) = UnitaryTraceFormula.e0 D.K (M.n + 1) gf := by
  let e0 := UnitaryTraceFormula.e0 D.K (M.n + 1)
  let inr : AutomorphicCohomology.GfN D.K M.n →* ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n := MonoidHom.inr _ _
  let f : GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) →* GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) :=
    (ArtinGalois.HarmonicCochainModel.cG M.hN (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)).comp ((adelicFinitePart D).comp (ι.toMonoidHom.comp (inr.comp e0.toMulEquiv.symm.toMonoidHom)))
  have hc : Continuous f := by
    have c1 : Continuous (adelicFinitePart D) := SymplecticTransfer.glMap_cont continuous_snd
    have c2 : Continuous (ArtinGalois.HarmonicCochainModel.cG M.hN (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) :=
      Continuous.units_map _ (continuous_id.matrix_reindex _ _)
    exact c2.comp (c1.comp (hι.cont.1.comp (continuous_const.prodMk e0.symm.continuous)))
  have hf : f = MonoidHom.id _ := by
    refine loc_ext f _ hc continuous_id fun w t => AutomorphicRepresentationsGL.Loc.gl_ext fun v => ?_
    obtain ⟨t0, rfl⟩ := (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_bij M.hN _).2 t
    show AutomorphicRepresentationsGL.Loc.cp v (ArtinGalois.HarmonicCochainModel.cG M.hN (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) (adelicFinitePart D (ι (1, hwQ M w t0)))) = _
    rw [← ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_map]
    obtain ⟨h1, h2⟩ := hι.loc w t0
    by_cases e : v = w
    · subst e
      refine (congrArg (ArtinGalois.HarmonicCochainModel.cG M.hN _) (Units.ext ?_ : _ = t0)).trans (ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc v _).symm
      exact Matrix.ext fun a b => congrFun (congrFun h2 a) b
    · refine (congrArg (ArtinGalois.HarmonicCochainModel.cG M.hN _) (Units.ext ?_ : _ = (1 : GL (Fin D.N) _))).trans
        ((map_one _).trans (ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc_ne e _).symm)
      exact Matrix.ext fun a b => congrFun (congrFun (h1 v e) a) b
  have := DFunLike.congr_fun hf (e0 gf)
  simpa [f, inr, e0] using this

theorem cG_finP_eH (hι : IsStandardIdentification j M ι) (z : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1))) :
    ArtinGalois.HarmonicCochainModel.cG M.hN (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) (adelicFinitePart D (ι (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n z))) = z.2 := by
  have : ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n z = ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n z).1, 1) * (1, (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n z).2) := by simp
  rw [this, map_mul, map_mul, hι.fin1, one_mul, iota_fin j M ι hι]
  rw [ArtinGaloisProofs.cohn.adelicSplit_snd]
  exact ContinuousMulEquiv.apply_symm_apply _ _

theorem inf_one (hι : IsStandardIdentification j M ι) (gf : AutomorphicCohomology.GfN D.K M.n) (τ : D.K →+* ℂ) :
    ArtinGaloisProofs.DeRhamAugmentation₂.rawH D τ (ι (1, gf)) = 1 := by
  by_cases hP : Phi D j τ
  · have := hι.inf1 gf τ
    rwa [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_pos hP] at this
  · have h1 := ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j τ hP
    have := hι.inf1 gf (cj D τ)
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_pos h1] at this
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.rawH_cj_eq_map_conj D (cj D τ) τ (ArtinGaloisProofs.DeRhamAugmentation₂.conjEmbedding_involution D τ), this, map_one]

theorem forced (hι : IsStandardIdentification j M ι) (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (i : AutomorphicRepresentationsGL.CP D.K) :
    ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (g, 1))) = g i := by
  obtain ⟨sg, hsg⟩ := hι.inf
  obtain ⟨z, hz, hΓ⟩ := hι.lat
  have hcc : ∀ x : GL (Fin (M.n + 1)) ℂ,
      Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) x) = x :=
    fun x => Units.ext (Matrix.ext fun a b => by simp)
  have hdich : (∀ g, ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (g, 1))) = g i) ∨
      (∀ g, ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (g, 1))) =
        Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (g i)) := by
    by_cases hP : Phi D j (AutomorphicRepresentationsGL.coE i)
    · have hi : plQ (AutomorphicRepresentationsGL.coE i) = i := Subtype.ext (InfinitePlace.mk_embedding i.1)
      have hr : ∀ g, _ := fun g => hsg g (AutomorphicRepresentationsGL.coE i) hP
      simp only [hi, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_pos hP] at hr
      cases hs : sg (AutomorphicRepresentationsGL.coE i)
      · exact Or.inr fun g => (hr g).trans (by rw [hs]; rfl)
      · exact Or.inl fun g => (hr g).trans (by rw [hs]; rfl)
    · have hP' := ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j _ hP
      have hi : plQ (cj D (AutomorphicRepresentationsGL.coE i)) = i := by
        apply Subtype.ext
        show InfinitePlace.mk _ = i.1
        rw [← ArtinGaloisProofs.DeRhamAugmentation₂.conjugate_eq_conjEmbedding, InfinitePlace.mk_conjugate_eq]
        exact InfinitePlace.mk_embedding i.1
      have hr : ∀ g, _ := fun g => hsg g (cj D (AutomorphicRepresentationsGL.coE i)) hP'
      simp only [hi, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_pos hP'] at hr
      have hc : ∀ g, ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (g, 1))) = Matrix.GeneralLinearGroup.map
          (starRingEnd ℂ) (ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (cj D (AutomorphicRepresentationsGL.coE i)) (ι (g, 1)))) := fun g => by
        rw [ArtinGaloisProofs.DeRhamAugmentation₂.rawH_cj_eq_map_conj D (AutomorphicRepresentationsGL.coE i) _ rfl, ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_map, hcc]
      cases hs : sg (cj D (AutomorphicRepresentationsGL.coE i))
      · exact Or.inl fun g => by rw [hc g, hr g, hs]; exact hcc _
      · exact Or.inr fun g => by rw [hc g, hr g, hs]; rfl
  rcases hdich with hgood | hbad
  · exact hgood g
  exfalso
  have key : ∀ a : D.Kˣ, starRingEnd ℂ (AutomorphicRepresentationsGL.coE i (a : D.K)) = AutomorphicRepresentationsGL.coE i (a : D.K) := by
    intro a
    let c : GL (Fin (M.n + 1)) D.K := Units.map (Matrix.scalar (Fin (M.n + 1))).toMonoidHom a
    obtain ⟨γ, hγ⟩ := (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_bij M.hN D.K).2 c
    obtain ⟨⟨g, gf⟩, hX⟩ : ∃ X, X = ι.symm (rationalPointsToAdelic D γ) := ⟨_, rfl⟩
    have hιX : ι (g, 1) * ι (1, gf) = rationalPointsToAdelic D γ := by
      rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, hX, MulEquiv.apply_symm_apply]
    have hmem : (g, gf) ∈ M.u.Γ := (hΓ _).2 ⟨γ, 0, by rw [zpow_zero, ← Prod.one_eq_mk, mul_one]; exact hX⟩
    obtain ⟨γ', k, hk⟩ := (ArtinGaloisProofs.cohn.mem_Γ M.u _).1 hmem
    have hgf : UnitaryTraceFormula.e0 D.K (M.n + 1) gf = ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K _ γ' := by
      rw [← ArtinGaloisProofs.cohn.e0_xA γ' k, ← hk]
    have hgf' : UnitaryTraceFormula.e0 D.K (M.n + 1) gf = ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K _ c := by
      rw [← iota_fin j M ι hι, ← hγ]
      have : adelicFinitePart D (ι (1, gf)) = adelicFinitePart D (rationalPointsToAdelic D γ) := by rw [← hιX, map_mul, hι.fin1, one_mul]
      rw [this]
      exact Units.ext (Matrix.ext fun _ _ => rfl)
    obtain ⟨w⟩ : Nonempty (RamanujanSelberg.Pl D.K) := by
      obtain ⟨P, hP0, hP⟩ := Ring.not_isField_iff_exists_prime.1 (NumberField.RingOfIntegers.not_isField D.K)
      exact ⟨⟨P, hP, hP0⟩⟩
    have hγc : γ' = c := by
      have := congrArg (ArithmeticGroupCohomology.localComponentGL w) (hgf.symm.trans hgf')
      rw [ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_rat, ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_rat] at this
      exact ArtinGaloisProofs.CoefficientsAtInfinityIso.gl_inj (RingHom.injective _) this
    have hg : Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (g i) = Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) c := by
      rw [← hbad g, ← hγ, ← ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_map, ← ArtinGaloisProofs.CoefficientsAtInfinityIso.rawH_rationalPointsToAdelic, ← hιX, map_mul, inf_one j M ι hι, mul_one]
    have hg' : g i = Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ' * Matrix.GeneralLinearGroup.scalar _ (ArtinGaloisProofs.cohn.t2 k) := by
      rw [← ArtinGaloisProofs.cohn.adelicSplit_fst_rational_two_pow, ← hk]
    have e1 := congrArg (fun x : GL (Fin (M.n + 1)) ℂ => x.val 0 0) hg
    simp only [Matrix.GeneralLinearGroup.map_apply] at e1
    have hc0 : c.val 0 0 = (a : D.K) := by simp [c]
    have e3 : (g i).val 0 0 = AutomorphicRepresentationsGL.coE i (c.val 0 0) * (2 : ℂ) ^ k := by
      rw [hg', hγc, Units.val_mul]
      show ((c.val.map (AutomorphicRepresentationsGL.coE i)) * Matrix.scalar (Fin (M.n + 1)) ((ArtinGaloisProofs.cohn.t2 k : ℂˣ) : ℂ)) 0 0 = _
      rw [Matrix.scalar_apply, Matrix.mul_diagonal]
      simp [ArtinGaloisProofs.cohn.t2]
    rw [e3, hc0] at e1
    have e2 : starRingEnd ℂ (AutomorphicRepresentationsGL.coE i (a : D.K) * (2 : ℂ) ^ k) = AutomorphicRepresentationsGL.coE i (a : D.K) := e1
    have hn := congrArg norm e2
    simp only [RCLike.norm_conj, norm_mul, norm_zpow, Complex.norm_ofNat] at hn
    have h0 : ‖AutomorphicRepresentationsGL.coE i (a : D.K)‖ ≠ 0 := by simp
    have : k = 0 := zpow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num) (((mul_eq_left₀ h0).1 hn).trans (zpow_zero _).symm)
    simpa [this] using e2
  refine IsTotallyComplex.complexEmbedding_not_isReal (AutomorphicRepresentationsGL.coE i) (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a => ?_))
  by_cases ha : a = 0
  · simp [ha]
  · exact key (Units.mk0 a ha)

theorem cG_rawH_eH (hι : IsStandardIdentification j M ι) (z : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1))) (i : AutomorphicRepresentationsGL.CP D.K) :
    ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n z))) = z.1.2 i := by
  have : ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n z = ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n z).1, 1) * (1, (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n z).2) := by simp
  rw [this, map_mul, map_mul, inf_one j M ι hι, mul_one, forced j M ι hι]
  show ArtinGalois.ArchimedeanStandardDatum.eI (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) 1 z.1 i = _
  have hw : ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) i = i := Subtype.ext (InfinitePlace.mk_embedding i.1)
  refine (ArtinGalois.ArchimedeanStandardDatum.archimedeanConjugation_apply (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) 1 z.1 i).trans ?_
  have : ArtinGalois.ArchimedeanStandardDatum.conjAtIndex (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) i = MonoidHom.id _ := by
    unfold ArtinGalois.ArchimedeanStandardDatum.conjAtIndex
    exact if_pos (congrArg AutomorphicRepresentationsGL.coE hw).symm
  rw [this]
  show (1 : GL (Fin (M.n + 1)) ℂ) * z.1.2 (ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) i) * (1 : GL (Fin (M.n + 1)) ℂ)⁻¹ = _
  rw [one_mul, inv_one, mul_one]
  exact congrArg z.1.2 hw

end ArtinGaloisProofs.CochainRepresentationModel
