import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.HeckeTranslateVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Unfolding.MajorantMeasurable

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstSeriesSummability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.UnfoldedMajorantBound (TranslateSupMajorant measurable_translateSupMajorant translateSupMajorant_rat_unipotent_mul l1)
open GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing (IsRationalUnipotentInvariant rationalUnipotentInvariant_of_forall reidx)
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem tsum_iSup_enorm_ne_top_of_uniform_gauge [AdeleTopologyProperties k] (hb : St_base) (hJ : GaugeTorusIntegralConverges) (hU : UnfoldingNonnegative) (A : G k (m + 1) → G k m → ℂ) (C' : ℝ) (hA : GgU A)
    (hAc : ∀ o', Continuous (A o') ∧ IsUnipotentEquivariant₃ 1 (A o')) (h : G k m) :
    ∑' γ : RationalUnipotentCosets k m, ⨆ o' ∈ (BoundedEntriesSet₂ C' : Set (G k (m + 1))), ‖A o' (rat γ.out * h)‖ₑ ≠ ⊤ := by
  obtain ⟨σ, -, hfin⟩ := l1 hb hJ A C' hA
  obtain ⟨hcnt, hunf⟩ := hU k m
  haveI := hcnt
  have ho := hb.om k m
  set f : G k m → ℝ≥0∞ := fun g => TranslateSupMajorant A C' g * ENNReal.ofReal (Real.exp (σ * lnd g)) with hf
  have hm : Measurable f := (measurable_translateSupMajorant A C' fun o' => (hAc o').1).mul
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ho.lnd.1)).measurable)
  have hfi : ∀ y : GL (Fin m) k, Uni y → ∀ g, f (rat y * g) = f g := fun y hy g => by
    simp only [hf]
    rw [translateSupMajorant_rat_unipotent_mul hb A C' (fun o' => (hAc o').2) y hy g, ho.lnd.2.1, ho.lnd.2.2, zero_add]
  have hi0 : IsInvariantRationalUnipotentFromRow 0 f := fun γ g hγ => hfi γ (((hb.mat k m).z0 γ).1.2 hγ) g
  have hN : IsRationalUnipotentInvariant f := rationalUnipotentInvariant_of_forall _ hfi
  set Φ : G k m → ℝ≥0∞ := fun g => ∑' γ : RationalUnipotentCosets k m, f (rat γ.out * g) with hΦ
  have hΦm : Measurable Φ := Measurable.ennreal_tsum fun γ => hm.comp (measurable_const_mul _)
  have hint : ∫⁻ g, Φ g ∂qm k m m ≠ ⊤ := by
    rw [← hunf _ hm hi0]; exact hfin.ne
  have hae : ∀ᵐ g ∂qm k m m, Φ g < ⊤ := ae_lt_top hΦm hint
  have hinv : ∀ (δ : GL (Fin m) k) g, Φ (rat δ * g) = Φ g := fun δ g => reidx _ hN δ g
  obtain ⟨_, _, hq, _⟩ := hb.qm k m m
  have hB : MeasurableSet {g | Φ g = ⊤} := hΦm (measurableSet_singleton _)
  have hz : (Measure.haar : Measure (G k m)) {g | Φ g = ⊤} = 0 := by
    rw [← lintegral_indicator_one hB, hq _ (measurable_one.indicator hB)]
    rw [lintegral_eq_zero_iff' (by
      refine Measurable.aemeasurable ?_
      haveI := (hb.qm k m m).1
      exact Measurable.ennreal_tsum fun γ => (measurable_one.indicator hB).comp (measurable_const_mul _))]
    filter_upwards [hae] with g hg
    simp only [Pi.zero_apply, ENNReal.tsum_eq_zero]
    intro γ
    rw [Set.indicator_of_notMem]
    simp only [Set.mem_setOf_eq, hinv]
    exact hg.ne
  have hae2 : ∀ᵐ g ∂(Measure.haar : Measure (G k m)), Φ g < ⊤ := by
    rw [ae_iff]; simpa [not_lt] using hz
  have hd : Dense {g | Φ g < ⊤} := Measure.dense_of_ae hae2
  have hnh : {g : G k m | h⁻¹ * g ∈ (BoundedEntriesSet₂ 2 : Set (G k m))} ∈ 𝓝 h :=
    (continuous_const_mul h⁻¹).continuousAt.preimage_mem_nhds (by simpa using ho.nhd)
  obtain ⟨g₁, hg₁, ho₁⟩ := hd.inter_nhds_nonempty hnh
  have ho₂ : (h⁻¹ * g₁)⁻¹ ∈ (BoundedEntriesSet₂ 2 : Set (G k m)) := (ho.mul 2 2 _ ho₁).1
  have hle : ∀ γ : RationalUnipotentCosets k m, (⨆ o' ∈ (BoundedEntriesSet₂ C' : Set (G k (m + 1))), ‖A o' (rat γ.out * h)‖ₑ) ≤
      f (rat γ.out * g₁) * ENNReal.ofReal (Real.exp (-(σ * lnd g₁))) := fun γ => by
    have e1 : f (rat γ.out * g₁) * ENNReal.ofReal (Real.exp (-(σ * lnd g₁))) = TranslateSupMajorant A C' (rat γ.out * g₁) := by
      simp only [hf]
      rw [ho.lnd.2.1, ho.lnd.2.2, zero_add, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp
    rw [e1]
    unfold TranslateSupMajorant
    refine iSup₂_mono fun o' _ => ?_
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun o (_ : o ∈ (BoundedEntriesSet₂ 2 : Set (G k m))) => ‖A o' (rat γ.out * g₁ * o)‖ₑ) _ ho₂)
    congr 2; group
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top (ne_of_lt hg₁) ENNReal.ofReal_ne_top

end GeneralLinearForms.Proofs₂.FirstSeriesSummability
