import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.AdelicIdentification
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.UnconjugatedIdentification
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.ArchimedeanComponents
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.WhittakerLaws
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
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}

section dens
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem lim_val (g : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (h : Finset (AdelicSymplecticBasics.Pl K) → GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))
    (hh : ∀ T v, ArithmeticGroupCohomology.localComponentGL v (h T) = if v ∈ T then ArithmeticGroupCohomology.localComponentGL v g else 1) :
    Tendsto (fun T => (h T).val) atTop (nhds g.val) := by
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  set e : AutomorphicRepresentationsGL.FiniteAdeles₄ K := (1 : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) a b with he
  have he' : ∀ v, AutomorphicRepresentationsGL.ev v e = (1 : GL (Fin m) (AdelicSymplecticBasics.Fv K v)).val a b := fun v => by
    rw [he, Units.val_one]; simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev v)]
  have e1 : ∀ T, (h T).val a b = e + ∑ v ∈ T, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v (g.val a b - e)) := by
    intro T
    refine AutomorphicRepresentationsGL.ext_ev fun w => ?_
    have hw : AutomorphicRepresentationsGL.ev w ((h T).val a b) = (ArithmeticGroupCohomology.localComponentGL w (h T)).val a b := rfl
    rw [map_add, map_sum, hw, hh]
    by_cases hT : w ∈ T
    · rw [if_pos hT, Finset.sum_eq_single w (fun v _ hv => by rw [AutomorphicRepresentationsGL.ev_update_ne (Ne.symm hv), map_zero])
        (fun hn => absurd hT hn), AutomorphicRepresentationsGL.ev_update_self, map_sub, add_sub_cancel]
      rfl
    · rw [if_neg hT, Finset.sum_eq_zero (fun v hv => by
        rw [AutomorphicRepresentationsGL.ev_update_ne (ne_of_mem_of_not_mem hv hT).symm, map_zero]), add_zero, he']
  simp only [e1]
  simpa using (tendsto_const_nhds (x := e)).add (UnitaryConverseTheorem.hasSum_upd_ev (g.val a b - e))

theorem dense_loc (H : Subgroup (GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) (hH : IsClosed (H : Set (GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))))
    (hl : ∀ v x, ArithmeticGroupCohomology.localToAdelicGL v x ∈ H) (g : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : g ∈ H := by
  have ex1 : ∀ T : Finset (AdelicSymplecticBasics.Pl K), ∃ h ∈ H, ∀ v, ArithmeticGroupCohomology.localComponentGL v h = if v ∈ T then ArithmeticGroupCohomology.localComponentGL v g else 1 := by
    intro T
    induction T using Finset.induction with
    | empty => exact ⟨1, H.one_mem, fun v => by simp⟩
    | insert a T ha ih =>
      obtain ⟨h, hh, he⟩ := ih
      refine ⟨h * ArithmeticGroupCohomology.localToAdelicGL a (ArithmeticGroupCohomology.localComponentGL a g), H.mul_mem hh (hl _ _), fun v => ?_⟩
      rw [map_mul, he]
      by_cases hv : v = a
      · subst hv; rw [ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc]; simp [ha]
      · rw [ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc_ne hv, mul_one]; simp [hv]
  choose h hh he using ex1
  refine hH.mem_of_tendsto (f := h) (b := atTop) ?_ (Eventually.of_forall hh)
  refine (Units.isInducing_embedProduct.tendsto_nhds_iff).2 (Prod.tendsto_iff _ _ |>.2 ⟨lim_val g h he, ?_⟩)
  refine ((MulOpposite.continuous_op).tendsto _).comp (lim_val g⁻¹ (fun T => (h T)⁻¹) fun T v => ?_)
  rw [map_inv, he]
  split_ifs <;> simp
end dens

theorem continuous_finP : Continuous (adelicFinitePart D) :=
  Continuous.units_map _ (continuous_id.matrix_map continuous_snd)

theorem fin_eq (hI : IsStandardIdentification j M ι) (gf : AutomorphicCohomology.GfN D.K M.n) :
    adelicFinitePart D (ι (1, gf)) = adelicFinitePart D (ArtinGaloisProofs.StandardAdelicIdentification.iota M (1, gf)) := by
  let inr := MonoidHom.inr (ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (AutomorphicCohomology.GfN D.K M.n)
  let e := (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm.toMulEquiv.toMonoidHom
  let F1 := (adelicFinitePart D).comp (ι.toMonoidHom.comp (inr.comp e))
  let F2 := (adelicFinitePart D).comp ((ArtinGaloisProofs.StandardAdelicIdentification.iota M).toMonoidHom.comp (inr.comp e))
  have c0 : Continuous fun g : GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) => ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n), (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm g) :=
    continuous_const.prodMk (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm.continuous
  have c1 : Continuous F1 := continuous_finP.comp (hI.cont.1.comp c0)
  have c2 : Continuous F2 := continuous_finP.comp ((ArtinGaloisProofs.StandardAdelicIdentification.cont M).1.comp c0)
  have h := dense_loc (F1.eqLocus F2) (isClosed_eq c1 c2) (fun v x => by
    obtain ⟨t, ht⟩ := (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_bij M.hN _).2 x
    show adelicFinitePart D (ι (1, (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm _)) = adelicFinitePart D (ArtinGaloisProofs.StandardAdelicIdentification.iota M (1, (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm _))
    rw [← ht]
    refine Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => ?_)
    show comp D (adelicFinitePart D (ι (1, hwQ M v t))) w a b = comp D (adelicFinitePart D (ArtinGaloisProofs.StandardAdelicIdentification.iota M (1, hwQ M v t))) w a b
    by_cases hw : w = v
    · subst hw; rw [(hI.loc w t).2, (ArtinGaloisProofs.StandardAdelicIdentification.loc M w t).2]
    · rw [(hI.loc v t).1 w hw, (ArtinGaloisProofs.StandardAdelicIdentification.loc M v t).1 w hw]) (UnitaryTraceFormula.e0 D.K (M.n + 1) gf)
  have h' : adelicFinitePart D (ι (1, (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm (UnitaryTraceFormula.e0 D.K (M.n + 1) gf))) =
      adelicFinitePart D (ArtinGaloisProofs.StandardAdelicIdentification.iota M (1, (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm (UnitaryTraceFormula.e0 D.K (M.n + 1) gf))) := h
  rwa [ContinuousMulEquiv.symm_apply_apply] at h'

theorem iota_eq (hI : IsStandardIdentification j M ι) : ι = ArtinGaloisProofs.StandardAdelicIdentification.iota M := by
  have hfin : ∀ x, adelicFinitePart D (ι x) = adelicFinitePart D (ArtinGaloisProofs.StandardAdelicIdentification.iota M x) := fun x => by
    have e : x = (x.1, 1) * ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n), x.2) := by simp
    rw [e, map_mul, map_mul, map_mul, map_mul, hI.fin1, ArtinGaloisProofs.StandardAdelicIdentification.fin1, one_mul, one_mul, fin_eq hI]
  obtain ⟨sg, hsg⟩ := hI.inf
  obtain ⟨z, hz, hΓ⟩ := hI.lat
  have hS : ∀ τ, Phi D j τ → sg τ = decide (AutomorphicRepresentationsGL.coE (plQ τ) = τ) := by
    intro τ hP
    set σ := AutomorphicRepresentationsGL.coE (plQ τ) with hσ
    have key : ∀ a : D.Kˣ, τ a = if sg τ then σ a else starRingEnd ℂ (σ a) := by
      intro a
      let γ0 : GL (Fin D.N) D.K := Matrix.GeneralLinearGroup.scalar (Fin D.N) a
      obtain ⟨⟨g, gf⟩, hx⟩ : ∃ x, x = ι.symm (rationalPointsToAdelic D γ0) := ⟨_, rfl⟩
      have hιx : ι (g, gf) = rationalPointsToAdelic D γ0 := by rw [hx, MulEquiv.apply_symm_apply]
      obtain ⟨γ', k, hk⟩ := (ArtinGaloisProofs.cohn.mem_Γ M.u (g, gf)).1
        ((hΓ _).2 ⟨γ0, 0, by rw [zpow_zero, ← Prod.one_eq_mk, mul_one]; exact hx⟩)
      have hgf : UnitaryTraceFormula.e0 D.K (M.n + 1) gf = ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K _ γ' := by rw [← ArtinGaloisProofs.cohn.e0_xA γ' k, ← hk]
      have hγ : γ' = ArtinGalois.HarmonicCochainModel.cG M.hN _ γ0 := by
        apply ArtinGaloisProofs.CoefficientsAtInfinityIso.gl_inj (algebraMap D.K (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)).injective
        have h1 := ArtinGaloisProofs.StandardAdelicIdentification.key_fin M (g, gf)
        rw [← hfin, hιx, hgf] at h1
        exact h1.symm.trans ((congrArg (ArtinGalois.HarmonicCochainModel.cG M.hN _) (ArtinGaloisProofs.DeRhamAugmentation₂.finitePart_rationalPointsToAdelic D γ0)).trans
          (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_map M.hN (algebraMap D.K (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) γ0))
      have ht : twistedInfiniteCoordinate D j τ (ι (g, 1)) = Matrix.GeneralLinearGroup.map τ γ0 := by
        rw [← ArtinGaloisProofs.CoefficientsAtInfinityIso.rawH_rationalPointsToAdelic τ γ0, ← hιx, show (g, gf) = (g, 1) * ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n), gf) by simp,
          map_mul, map_mul]
        have h1 := hI.inf1 gf τ
        rw [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_pos hP] at h1 ⊢
        rw [h1, mul_one]
      have hg : g (plQ τ) = Matrix.GeneralLinearGroup.map σ γ' * Matrix.GeneralLinearGroup.scalar _ (ArtinGaloisProofs.cohn.t2 k) := by
        rw [← ArtinGaloisProofs.cohn.adelicSplit_fst_rational_two_pow, ← hk]
      have hv : (g (plQ τ)).val 0 0 = σ a * (2 : ℂ) ^ k := by
        rw [hg, hγ, Units.val_mul]
        show (((ArtinGalois.HarmonicCochainModel.cG M.hN D.K γ0).val.map σ) * Matrix.scalar (Fin (M.n + 1)) ((ArtinGaloisProofs.cohn.t2 k : ℂˣ) : ℂ)) 0 0 = _
        rw [Matrix.scalar_apply, Matrix.mul_diagonal]
        simp [γ0, ArtinGalois.HarmonicCochainModel.cG, Matrix.GeneralLinearGroup.scalar, ArtinGaloisProofs.cohn.t2]
      have h3 := hsg g τ hP
      rw [ht] at h3
      have h4 := congrArg (fun x : GL (Fin (M.n + 1)) ℂ => x.val 0 0) h3
      have h5 : τ a = if sg τ then σ a * (2 : ℂ) ^ k else starRingEnd ℂ (σ a * (2 : ℂ) ^ k) := by
        rw [← hv]
        split_ifs at h4 ⊢ <;>
          simpa [γ0, ArtinGalois.HarmonicCochainModel.cG, Matrix.GeneralLinearGroup.scalar] using h4
      have hn : ‖τ a‖ = ‖σ a‖ := by
        rcases InfinitePlace.embedding_mk_eq τ with he | he <;> simp [hσ, AutomorphicRepresentationsGL.coE, plQ, he]
      have h2 : ((2 : ℝ) ^ k) = 1 := by
        have h6 : ‖σ a‖ * (2 : ℝ) ^ k = ‖σ a‖ * 1 := by
          rw [mul_one]; conv_rhs => rw [← hn, h5]
          split_ifs <;> simp
        exact mul_left_cancel₀ (norm_ne_zero_iff.2 ((map_ne_zero σ).2 a.ne_zero)) h6
      rw [show (2 : ℂ) ^ k = ((2 : ℝ) ^ k : ℝ) by push_cast; rfl, h2, Complex.ofReal_one, mul_one] at h5
      exact h5
    have key' : ∀ a : D.K, τ a = if sg τ then σ a else starRingEnd ℂ (σ a) := fun a => by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · exact key (Units.mk0 a ha)
    cases hs : sg τ
    · refine (decide_eq_false fun h => ?_).symm
      refine ArtinGaloisProofs.DeRhamAugmentation₂.conjEmbedding_ne D τ (RingHom.ext fun a => ?_)
      have := key' a
      rw [hs, h] at this
      simpa [ArtinGalois.HarmonicFormComparison.cj] using this.symm
    · refine (decide_eq_true ?_).symm
      exact RingHom.ext fun a => by have := key' a; rw [hs] at this; exact this.symm
  refine MulEquiv.ext fun x => ArtinGaloisProofs.DeRhamAugmentation₂.eq_of_finitePart_twistedCoordHom D j _ _ (hfin x) fun τ hP => ?_
  have e : x = (x.1, 1) * ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n), x.2) := by simp
  rw [e, map_mul, map_mul, map_mul, map_mul]
  simp only [← ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, hI.inf1, ArtinGaloisProofs.StandardAdelicIdentification.twc_iota_one_eq_one, mul_one]
  apply (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_bij M.hN ℂ).1
  rw [hsg _ τ hP, ArtinGaloisProofs.StandardAdelicIdentification.infinite_component_eq M j _ τ hP, hS τ hP]

end ArtinGaloisProofs.CentralOneFormRepresentative
