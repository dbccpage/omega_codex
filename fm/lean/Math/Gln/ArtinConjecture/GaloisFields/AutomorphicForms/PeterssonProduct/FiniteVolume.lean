import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
set_option autoImplicit false
open MeasureTheory NumberField
noncomputable section
namespace ArtinGaloisProofs.PeterssonFiniteVolume₂

theorem ab_eq {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ} (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (x : RamanujanSelberg.G k N) : ArtinGalois.SliceCentralCharacter.ab x = AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (e x)) := by
  obtain ⟨-, h2, h3⟩ := he x
  have : IsEmpty (AutomorphicRepresentationsGL.RP k) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩
  have hR : (∏ w : AutomorphicRepresentationsGL.RP k, |((AutomorphicRepresentationsGL.adelicDet (e x)).1.1 w : ℝ)|) = 1 := Fintype.prod_empty _
  have hC : (∏ w : AutomorphicRepresentationsGL.CP k, ‖((AutomorphicRepresentationsGL.adelicDet (e x)).1.2 w : ℂ)‖ ^ 2) = ∏ w : InfinitePlace k, ‖(ArtinGalois.SliceCentralCharacter.cI w x).det‖ ^ 2 := by
    refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun w => IsTotallyComplex.isComplex w) _ _ fun w => ?_
    show ‖(Matrix.GeneralLinearGroup.det ((e x).1.2 w) : ℂ)‖ ^ 2 = _
    rw [h2 w, Matrix.GeneralLinearGroup.val_det_apply]
    rfl
  have hF : (∏ᶠ v, ‖AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.adelicDet (e x)).2.val‖) = ∏ᶠ w, ArtinGalois.SliceCentralCharacter.localAbsDet x w := by
    refine finprod_congr fun v => ?_
    show ‖AutomorphicRepresentationsGL.ev v (Matrix.GeneralLinearGroup.det (e x).2).val‖ = ‖(ArtinGalois.AutomorphicAnalyticInputs.cpt v x).val.det‖
    rw [h3, Matrix.GeneralLinearGroup.val_det_apply]
    have e1 : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : GL (Fin N) A),
        ((Matrix.GeneralLinearGroup.map f g).val).det = f g.val.det := fun f g => (RingHom.map_det f g.val).symm
    erw [e1]
    unfold ArtinGalois.AutomorphicAnalyticInputs.cpt
    erw [e1]
    rfl
  unfold ArtinGalois.SliceCentralCharacter.ab AutomorphicRepresentationsGL.abI
  rw [hR, hC, hF]; ring

theorem fin_T {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] (D1 : Set (AutomorphicRepresentationsGL.G1 K (Fin n)))
    (D1m : MeasurableSet D1) (hD1 : ∀ ν, IsFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin n)) D1 ν) (a b : ℝ)
    (μ : Measure (AutomorphicRepresentationsGL.GA K (Fin n))) [μ.IsHaarMeasure] :
    μ {x | AutomorphicRepresentationsGL.pj x ∈ D1 ∧ AutomorphicRepresentationsGL.tG x ∈ Set.Icc a b} < ⊤ := by
  let μ1 : Measure (AutomorphicRepresentationsGL.G1 K (Fin n)) := Measure.haar
  have f1 : μ1 D1 < ⊤ := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ1 D1 inferInstance (hD1 μ1)).1
  set D : Set (AutomorphicRepresentationsGL.GA K (Fin n)) := {x | AutomorphicRepresentationsGL.pj x ∈ D1 ∧ AutomorphicRepresentationsGL.tG x ∈ Set.Icc a b}
  have Dm : MeasurableSet D :=
    (D1m.preimage AutomorphicRepresentationsGL.continuous_normOneProj.measurable).inter (measurableSet_Icc.preimage AutomorphicRepresentationsGL.continuous_logNormDet.measurable)
  borelize (Multiplicative ℝ)
  let l : Measure (Multiplicative ℝ) := Measure.haar
  let E : Set (Multiplicative ℝ) := {t | t.toAdd ∈ Set.Icc a b}
  have El : l E < ⊤ := by
    refine (measure_mono fun t ht => ?_).trans_lt ((isCompact_Icc (a := a) (b := b)).image
      continuous_ofAdd).measure_lt_top
    exact ⟨t.toAdd, ht, rfl⟩
  let eK := LocalHarmonicAnalysis.StrongMultiplicityOne₂.eK K n
  have em : Measurable eK := eK.continuous.measurable
  let μ' := (l.prod μ1).map eK
  have : μ'.IsHaarMeasure := eK.isHaarMeasure_map _
  have pre : eK ⁻¹' D = E ×ˢ D1 := by
    ext z
    have h := eK.symm_apply_apply z
    have h1 : AutomorphicRepresentationsGL.pj (eK z) = z.2 := congrArg Prod.snd h
    have h2 : Multiplicative.ofAdd (AutomorphicRepresentationsGL.tG (eK z)) = z.1 := congrArg Prod.fst h
    simp only [Set.mem_preimage, D, Set.mem_ofPred_eq, h1, Set.mem_prod, E, and_comm]
    rw [← h2]; exact and_comm
  have e1 : μ' D < ⊤ := by
    rw [Measure.map_apply em Dm, pre, Measure.prod_prod]
    exact ENNReal.mul_lt_top El f1
  rw [Measure.isMulLeftInvariant_eq_smul μ μ', Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top e1

theorem countable_rationalGL (K : Type) [Field K] [NumberField K] (N : ℕ) : Countable (ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear K N) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have : Countable (Matrix (Fin N) (Fin N) K) := (inferInstance : Countable (Fin N → Fin N → K))
  have : Countable (GL (Fin N) K) := Units.val_injective.countable
  exact (MonoidHom.rangeRestrict_surjective _).countable

set_option synthInstance.maxHeartbeats 400000 in
theorem vol_gen {F : Type} [Field F] [NumberField F] {N : ℕ} (Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix F N) (S : Set (RamanujanSelberg.G F N))
    (hS : ∀ e : RamanujanSelberg.G F N ≃ₜ* RamanujanSelberg.GK F N, RamanujanSelberg.IsAdelicModelComparison e → ∀ x ∈ S, 1 ≤ AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (e x)) ∧ AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (e x)) ≤ 2) :
    Z.μ (Z.D ∩ S) < ⊤ := by
  have hH := Z.h
  have hL : Z.μ.IsMulLeftInvariant := inferInstance
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (RamanujanSelberg.G F 0) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
    have : Finite (RamanujanSelberg.G F 0) := Finite.of_subsingleton
    exact (measure_mono (Set.subset_univ _)).trans_lt isCompact_univ.measure_lt_top
  have : NeZero N := ⟨hN.ne'⟩
  have := countable_rationalGL F N
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F N
  obtain ⟨D1, D1m, hD1⟩ := RankinSelbergTheory.L2.exists_fd (AutomorphicRepresentationsGL.Γ1 F (Fin N))
  set c : ℝ := Real.log 2 / (N * AutomorphicRepresentationsGL.dK F)
  set T : Set (AutomorphicRepresentationsGL.GA F (Fin N)) := {x | AutomorphicRepresentationsGL.pj x ∈ D1 ∧ AutomorphicRepresentationsGL.tG x ∈ Set.Icc 0 c}
  have Tm : MeasurableSet T :=
    (D1m.preimage AutomorphicRepresentationsGL.continuous_normOneProj.measurable).inter (measurableSet_Icc.preimage AutomorphicRepresentationsGL.continuous_logNormDet.measurable)
  have : (Z.μ.map e).IsHaarMeasure := e.isHaarMeasure_map Z.μ
  have fT : Z.μ.map e T < ⊤ := fin_T D1 D1m hD1 0 c _
  rw [Measure.map_apply (map_continuous e).measurable Tm] at fT
  have cov : ∀ x ∈ S, ∃ γ ∈ ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear F N, γ * x ∈ e ⁻¹' T := by
    intro x hx
    obtain ⟨g1, hg1, -⟩ := SimpleTraceFormula.Soft.strict _ _ hD1 (AutomorphicRepresentationsGL.pj (e x))
    obtain ⟨δ, hδ⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 g1.2
    refine ⟨Matrix.GeneralLinearGroup.map (algebraMap F (RamanujanSelberg.Ad F)) δ, ⟨δ, rfl⟩, ?_⟩
    have ee : e (Matrix.GeneralLinearGroup.map (algebraMap F (RamanujanSelberg.Ad F)) δ * x) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ F (Fin N) δ * e x := by
      rw [map_mul, (RamanujanSelberg.isoB F N e he).1 δ]
    simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, ee]
    have t0 : AutomorphicRepresentationsGL.tG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F (Fin N) δ) = 0 := by
      have := SimpleTraceFormula.Soft.tG_ratG_mul_scA_zpow hN 1 (δ, 0)
      simpa using this
    refine ⟨?_, ?_⟩
    · rw [AutomorphicRepresentationsGL.normOneProj_mul, AutomorphicRepresentationsGL.normOneProj_coe ⟨_, AutomorphicRepresentationsGL.rat_mem δ⟩]
      have : (⟨AutomorphicRepresentationsGL.rationalToAdelicGL₄ F (Fin N) δ, AutomorphicRepresentationsGL.rat_mem δ⟩ : AutomorphicRepresentationsGL.G1 F (Fin N)) = g1.1 := Subtype.ext hδ
      rw [this]; exact hg1
    · rw [AutomorphicRepresentationsGL.logNormDet_mul, t0, zero_add]
      obtain ⟨h1, h2⟩ := hS e he x hx
      have hd : (0 : ℝ) ≤ N * AutomorphicRepresentationsGL.dK F := by positivity
      unfold AutomorphicRepresentationsGL.tG
      rw [Fintype.card_fin]
      exact ⟨div_nonneg (Real.log_nonneg h1) hd,
        div_le_div_of_nonneg_right (Real.log_le_log (by linarith) h2) hd⟩
  have key : Z.μ (S ∩ Z.D) ≤ Z.μ (e ⁻¹' T) := by
    rw [Z.fd.measure_eq_tsum (e ⁻¹' T)]
    refine le_trans (measure_mono fun x hx => ?_) (measure_iUnion_le _)
    obtain ⟨γ, h1, h2⟩ := cov x hx.1
    exact Set.mem_iUnion.2 ⟨⟨γ, h1⟩⁻¹, ⟨_, h2, by simp [Subgroup.smul_def]⟩, hx.2⟩
  rw [Set.inter_comm]
  exact key.trans_lt fT

theorem finVol : ArtinGalois.AutomorphicHeckeAnalysis.Mt.FinVol := by
  intro _ k _ _ g N
  exact vol_gen (g.Z N) _ fun e he x hx => by rw [← ab_eq e he x]; exact hx

end ArtinGaloisProofs.PeterssonFiniteVolume₂
