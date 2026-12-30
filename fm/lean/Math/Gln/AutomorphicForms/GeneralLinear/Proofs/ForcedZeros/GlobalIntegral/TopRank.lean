import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.VectorLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.WhittakerFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalIntegralTopRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g2

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.TranslateMeanProperties → RankinSelbergIntegrals.St_fDec → ForcedZeros.St_gTop := by
  intro _ _ hCmp hMat hCo1 hRt hExt hfmT hDec k _ _ _ m n d c hd hcc hmn
  obtain ⟨w₀, hw₀V, hw₀s, hw₀⟩ := hcc.ki.top hmn
  have hbase := base_placesOver hd
  have hpin : ∀ i, pinf (d.t' i).val = 1 := fun i => (hbase i).1
  have hw₀I := (hd.mem w₀ hw₀V).1
  obtain ⟨C, hC'⟩ := hDec k m n hmn d.X d.η w₀ (d.M₁ * d.Mv) d.t' c.e hd.pos hd.id hd.ch hw₀I.1 hw₀I.2.1 hw₀s
    (lev_univ hCmp hd w₀ hw₀V)
  have FT := hfmT k k n d.X.toExt d.PlacesWithChosenPlace (c.M ^ c.e) c.T (SphericalWhittakerFactor.mean_mono hcc.kf.1 places_subset_enlarged_places)
  have hcard : ∀ u ∉ placesOver₉ k ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)), (d.A u).card = n := fun u hu =>
    (hw₀I.2.2 u (by rwa [UnequalRankTestFamily.placesOver_self_unequalRankLemmas] at hu)).1
  have hTw : In d.η (placesOver₉ k ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k))) d.A (c.T w₀) :=
    FT.2.2.2.2.1 d.η d.A w₀ hcard (by rw [UnequalRankTestFamily.placesOver_self_unequalRankLemmas]; exact hw₀I)
  have hτ : glInfiniteComponent (tau m d.t') = 1 := UnequalRankTestFamily.tau_inf (hMat (Ad k) n) m d.t' hpin
  have hP : c.P = fun _ => True := by
    rcases hcc.cs with ⟨h, _⟩ | ⟨_, _, h⟩
    · omega
    · exact h
  have key : ∀ p < m, ∀ g, co d.X.c p (RightTranslationOperator₂ (tau m d.t') (c.T w₀)) (up hmn.le g) =
      cutoffFirstFactor d.X hmn.le c.T c.vv (tau m d.t') (fun _ => True) p g := fun p hp g =>
    UnequalRankTestFamily.coefficient_rightTranslate_upperBlock_eq_testFamily d.X hd.id hmn c.T c.vv w₀ d.t' (hCo1 k n d.X.c) (hRt k n) (hCmp k m) (hMat (Ad k) m) (hExt k k d.X.toExt m n hmn.le)
      (FT.2.2.2.2.2 d.X.c) hw₀ hτ p hp g
  refine ⟨RightTranslationOperator₂ (tau m d.t') (c.T w₀), UnequalRankTestFamily.cuspidal_rightTranslate (hRt k n) _ _ hTw.1, fun p hp g => ?_, C * Real.exp (-(C * ln c.M)), fun g => ?_⟩
  · rw [← hd.c1]
    show _ = cutoffFirstFactor d.X d.h c.T c.vv (tau m d.t') c.P p g
    rw [hP]; exact key p hp g
  · have := hC' d.S c.M c.T hcc.compatibleChoice.md hcc.kf.1 hpin g
    rw [← hd.c1]
    refine this.trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end GeneralLinearForms.Proofs₂.GlobalIntegralTopRank
