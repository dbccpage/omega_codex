import Gln.AutomorphicForms.GeneralLinear.StandardLFunctions.Continuation
import Gln.AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.FourierCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.StandardEntireTestFamily
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.UnequalRankTestFamily GeneralLinearForms.Proofs₂.TestVectorFourierCoefficients

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → SmoothVectors₃.St_kf → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.TranslateMeanProperties →
    RankinSelbergIntegrals.St_fSupp → RankinSelbergIntegrals.St_fLow → RankinSelbergIntegrals.St_fGa → RankinSelbergIntegrals.FirstFactorWhittakerProperty → WeightedTestVectors.WeightedArchimedeanTestVectors → StandardEntire.FourierCoefficientDecay → StandardEntire.StandardTestFamilyExists := by
  intro hBas hCmp hMat hCo1 hRt hSp hKf hExt hfmT hSupp hLow hGa hWhi hKi hDec
  intro k _ _ _ m n h X η S A M₁ φ t' D ε r M hm hε hι hD hP hF hBs
  have hC := hCmp k n
  have hB := hBas k
  have hcard : ∀ u ∉ placesOver₉ k (S : Set (Pl k)), (A u).card = n := fun u hu => (hP.mem.2.2 u hu).1
  obtain ⟨⟨V, hVc, hV⟩, hVr⟩ := hSp k n η (placesOver₉ k (S : Set (Pl k))) Set.univ A (X.ιu M₁) hcard
  have hVmem : ∀ w ∈ V, IsInvariantRationalUnipotentFromRow n ⇑w ∧ ∀ y, RightTranslationOperator₂ (jE y) w ∈ V := by
    intro w hw
    obtain ⟨hI, hL⟩ := (hV w).1 hw
    exact ⟨hI.1.1, fun y => (hV _).2 ⟨(hVr w).1 (jE y) (fun u _ => (hC.jE y).2 u) hI, (hVr w).2 y hL⟩⟩
  have hφV : φ ∈ V := (hV φ).2 ⟨hP.mem, hP.lev⟩
  obtain ⟨v, hv, hρ⟩ := hKi k m n X h V φ ε hm hε hVc hVmem hφV hP.sm
  obtain ⟨e, he, hKfe⟩ := hKf m
  have stg : TestVectorBaseData X h.le η S A M₁ φ V ε v (t' ∘ Fin.castLE h.le) t' :=
    ⟨hm, hε, hP, hVc, hV, hv, fun i => (ideleEmbedding_apply_of_id X.toExt hι _).symm⟩
  obtain ⟨ε', hε', hlow⟩ := hLow k k m n X h.le η S A M₁ φ V ε v _ t' stg
  obtain ⟨M₀, K, hga⟩ := hGa k k m n X h.le η S A M₁ φ V ε v _ t' D stg hD
  have hpin : ∀ i, pinf (t' i).val = 1 := fun i => (hBs i).1
  have hlt : ∀ u ∈ S, ‖pv u M.val‖ < 1 := m_lt hB hF.lt
  obtain ⟨T, hT⟩ := hKfe k k m n X h.le S M D le_rfl h hD hF.md hlt hF.th
  have stgS : PlaceSetDependentData X h.le D D M₁ S (t' ∘ Fin.castLE h.le) t' S r M e m T (fun _ => True) :=
    ⟨Finset.Subset.refl _, hF, he, hT, by rw [placesOver_self_unequalRankLemmas]; exact hBs, Or.inr ⟨h, rfl, rfl⟩⟩
  obtain ⟨-, -, -, -, hTIn, hTlast⟩ := hfmT k k n X.toExt S (M ^ e) T hT.1
  have hτ : glInfiniteComponent (tau m t') = 1 := tau_inf (hMat (Ad k) n) m t' hpin
  obtain ⟨hG1, hG2⟩ := hga D S r M e m T _ stgS
  obtain ⟨hkin, hwhi⟩ := hWhi k k m n X h.le η S A M₁ φ V ε v _ t' D D S r M e m T _ stg stgS
  obtain ⟨w₀, hw₀V, hw₀s, hw₀⟩ := hρ (fun _ => 1) contDiff_const
  have hw₀I := (hV w₀).1 hw₀V
  have hw₀L : Lev Set.univ M₁ ⇑w₀ := by
    have := hw₀I.2
    rwa [ideleEmbedding_apply_of_id X.toExt hι] at this
  have hTw : In η (placesOver₉ k (S : Set (Pl k))) A (T w₀) := hTIn η A w₀ hcard hw₀I.1
  refine ⟨ε', M₀, K, e, cutoffFirstFactor X h.le T v (tau m t') (fun _ => True), RightTranslationOperator₂ (tau m t') (T w₀), hε', ⟨hG1, hG2, hkin, ?_, ?_⟩, hwhi,
    cuspidal_rightTranslate (hRt k n) _ _ hTw.1, fun N => ?_, fun p hp g => ?_⟩
  · exact hSupp k k m n X h.le η S A M₁ φ V ε v _ t' D D S r M e m T _ stg stgS
  · exact hlow D D S r M e m T _ stgS
  · exact hDec k m n h X η w₀ M₁ t' e N S M T hm hι hP.ch hw₀I.1.1 hw₀I.1.2.1 hw₀s hw₀L hF.md hT.1 hpin
  · rw [co_rightTranslate_up_eq_mul_aF X hι h T v w₀ t' (fun _ => 1) (hCo1 k n X.c) (hRt k n) (hCmp k m) (hMat (Ad k) m) (hExt k k X.toExt m n h.le)
      (hTlast X.c) hw₀ hτ p hp g, one_mul]

end GeneralLinearForms.Proofs₂.StandardEntireTestFamily
