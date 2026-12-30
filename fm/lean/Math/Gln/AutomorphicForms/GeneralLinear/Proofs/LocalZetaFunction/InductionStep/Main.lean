import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InductionStep.GlobalLemmas
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaInductionStep₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.WhittakerSectionFactorization (off adeleAwayFromPlace off_v off_mul)
variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i n : ℕ}

theorem off_mul_localEmbedding (hc : AdelicGLComponentProperties k n) (h : G k n) (x : GL (Fin n) (v.adicCompletion k)) : off v (h * finitePlaceEmbedding v x) = off v h := by
  unfold off
  rw [map_mul, (hc.jF v _).2.1, _root_.mul_inv_rev, map_mul, mul_assoc, ← mul_assoc (finitePlaceEmbedding v x), ← map_mul, mul_inv_cancel, map_one, one_mul]

theorem main : ScaledCharacterConductor → AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → EisensteinSums.BigCellSectionLevel → EisensteinSums.BigCellSectionInvariance → LevelIffLocalLevel → AdelicUnipotentAveraging → EisensteinWhittakerUnfolding → EisensteinSectionAtPlace → IntegralFactorsAtPlace → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → AdelicAnalysis.St_avg → MirabolicExpansion.St_co1 → AdelicAnalysis.AllIdeleLogNormProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → EisensteinKeepsFactorization := by
  intro hch hb hp hL hI hlj hcs hsU hsv hpr hc _ hlc _ _ _ _ _ ha h1 _ _ hk hC k _ _ _ _ v i c S M b Φ z V r w κ hc0 hv hS hQ hV hb1 hb2 hFk
  have hS1 : SecD S M b (co c 0 Φ) constOneGLOne := ⟨hS.md, hS.lt, ⟨GeneralLinearForms.Proofs₂.SectionWhittakerCoefficient.co_lev h1 c 0 M hS.lev.1, hS.lev.2⟩,
    ⟨GeneralLinearForms.Proofs₂.SectionWhittakerCoefficient.co_cont hp ha c 0 hS.cont.1, hS.cont.2.1, hS.cont.2.2⟩, hS.cpt, hS.pos⟩
  obtain ⟨s', hs, hF⟩ := hsv k v i c S M b Φ z w κ hv hS hFk
  obtain ⟨ρ, hχ⟩ := hch k v c hc0
  have : ProperSpace (v.adicCompletion k) := (hlc k v).1
  obtain ⟨μ, hμ⟩ := (hlc k v).2.1
  have D : ∀ g : GL (Fin (i + 1)) (v.adicCompletion k), ∃ (m : GL (Fin (i + 1)) (v.adicCompletion k) →₀ ℂ) (t' : v.adicCompletion k) (ε' : ℝ), t' ≠ 0 ∧ 0 < ε' ∧
      HasLevelAlong v (finitePlaceEmbedding v) t' (aJ v m (fun h => sec S M b (co c 0 Φ) constOneGLOne z (h * finitePlaceEmbedding v g))) ∧ (∀ h, Nst 1 ε' (gv v h) → aJ v m (fun h => sec S M b (co c 0 Φ) constOneGLOne z (h * finitePlaceEmbedding v g)) h = 0) ∧
      ∀ y, gv v y = 1 →
        Integrable (fun X => aJ v m (fun h => sec S M b (co c 0 Φ) constOneGLOne z (h * finitePlaceEmbedding v g)) (wb i 1 * uni X * y) * conj (psi (algebraMap k _ c * SymmetricFunctions.sup 0 (uni X : G k (i + 1))))) (muP k (Blk (i + 1) 1)) ∧
        co c 0 (eis (sec S M b Φ constOneGLOne z)) (y * finitePlaceEmbedding v g) = ∫ X, aJ v m (fun h => sec S M b (co c 0 Φ) constOneGLOne z (h * finitePlaceEmbedding v g)) (wb i 1 * uni X * y) * conj (psi (algebraMap k _ c * SymmetricFunctions.sup 0 (uni X : G k (i + 1)))) ∂muP k (Blk (i + 1) 1) := by
    intro g
    obtain ⟨t, ht, hlev⟩ := lev_tr (v := v) hlj hk (M ^ 2) g
    obtain ⟨m, t', ε', ht', hε', hNP, hm⟩ := hcs k v i c t hc0 ht
    have A := hm (fun h => sec S M b Φ constOneGLOne z (h * finitePlaceEmbedding v g)) (fun x h => by
      show sec S M b Φ constOneGLOne z (col i x * h * finitePlaceEmbedding v g) = _
      rw [mul_assoc]; exact (hI k i 1 S M b Φ constOneGLOne z hS).1 _ _) (hlev _ (hL k i 1 S M b Φ constOneGLOne z hS))
    have B := hm (fun h => sec S M b (co c 0 Φ) constOneGLOne z (h * finitePlaceEmbedding v g)) (fun x h => by
      show sec S M b (co c 0 Φ) constOneGLOne z (col i x * h * finitePlaceEmbedding v g) = _
      rw [mul_assoc]; exact (hI k i 1 S M b (co c 0 Φ) constOneGLOne z hS1).1 _ _) (hlev _ (hL k i 1 S M b (co c 0 Φ) constOneGLOne z hS1))
    exact ⟨m, t', ε', ht', hε', B.1, B.2, fun y hy => hsU k v i c S M b Φ z V r m g y hc0 hS hQ hV hb1 hb2 hNP (fun h hne h0 => hne (A.2 h (lastRowSmall_of_eq_zero hε' h0))) hy⟩
  choose m t' ε' ht' hε' hLj hVan hU using D
  have hE : ∀ h, co c 0 (eis (sec S M b Φ constOneGLOne z)) h = ∫ X, th (TranslatedWeightedSum (m (gv v h)) (sv v i w z (pv v M.val)) (gv v h)) (fun x => psi (algebraMap k _ c * ev v x)) (fun j => pv v (X j)) * CharacterTwistedSectionIntegrand v c s' (off v h) X ∂muP k (Blk (i + 1) 1) := fun h => by
    conv_lhs => rw [← off_mul (v := v) h]
    rw [(hU (gv v h) (off v h) (off_v (hc k _) h)).2]
    exact integral_congr_ae (Eventually.of_forall fun X => integrand hp (hc k _) c hs hF _ _ (off_v (hc k _) h) X)
  by_cases hz : ∀ h, s' h = 0
  · refine ⟨fun _ => 0, fun _ => 0, And.intro (fun h => ?_) fun _ _ => rfl⟩
    rw [hE, zero_mul]
    refine (integral_congr_ae (Eventually.of_forall fun X => ?_)).trans (integral_zero _ _)
    show _ * CharacterTwistedSectionIntegrand v c s' (off v h) X = 0
    rw [CharacterTwistedSectionIntegrand, hz, zero_mul, mul_zero]
  push Not at hz
  obtain ⟨h₀, hh₀⟩ := hz
  refine ⟨fun g => (∫ x, th (TranslatedWeightedSum (m g) (sv v i w z (pv v M.val)) g) (fun x => psi (algebraMap k _ c * ev v x)) x ∂Measure.pi fun _ : Blk (i + 1) 1 => μ) /
      ((Measure.pi fun _ : Blk (i + 1) 1 => μ) {x | ∀ j, ‖x j‖ ≤ 1}).toReal,
    fun h => ∫ X, (if ∀ j, ‖pv v (X j)‖ ≤ 1 then CharacterTwistedSectionIntegrand v c s' (off v h) X else 0) ∂muP k (Blk (i + 1) 1), And.intro (fun h => ?_) fun x h => ?_⟩
  · rw [hE]
    refine hpr k v μ _ _ _ (th_lc hC (ht' _) (Lj_Tg_of_Lj_aJ_translate (hc k _) hs hF _ _ hh₀ (hLj _)) hχ) (th_cs (hε' _) (Tg_eq_zero_of_Nst (hc k _) hs hF _ _ hh₀ (hVan _)) _)
      (fun X x => offFactor_add_local hb hc c hs (off_v (hc k _) h) X x) ?_
    have := (hU (gv v h) (off v h) (off_v (hc k _) h)).1
    rwa [show (fun X => aJ v (m (gv v h)) (fun h' => sec S M b (co c 0 Φ) constOneGLOne z (h' * finitePlaceEmbedding v (gv v h))) (wb i 1 * uni X * off v h) * conj (psi (algebraMap k _ c * SymmetricFunctions.sup 0 (uni X : G k (i + 1))))) = _ from
      funext fun X => integrand hp (hc k _) c hs hF _ _ (off_v (hc k _) h) X] at this
  · show (∫ X, (if ∀ j, ‖pv v (X j)‖ ≤ 1 then CharacterTwistedSectionIntegrand v c s' (off v (h * finitePlaceEmbedding v x)) X else 0) ∂muP k (Blk (i + 1) 1)) = _
    rw [off_mul_localEmbedding (hc k _)]
end GeneralLinearForms.Proofs₂.LocalZetaInductionStep₂
