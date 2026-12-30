import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.UnequalRankLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnequalRankTestFamily
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_red →
    MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientSatakeParameters → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → SmoothVectors₃.SmoothFunctionGaugeEstimates → SmoothVectors₃.SmoothVectorFamilyExistence → SmoothVectors₃.St_kf → SmoothVectors₃.CuspidalFunctionDecay → ExtensionEmbeddingPropertiesHold →
    NumberFieldPlaces.St_up → DatumConstantsNeZero → TranslateMeanProperties → St_fSupp → St_fLow → St_fGa → FirstFactorWhittakerProperty → St_fDec → TestVectorFamilyLowerRank := by
  intro hBas _ hCmp _ _ _ hMat _ _ hCo1 _ _ hRt hSp _ hKi hKf _ hExt _ _ hfmT hSupp hLow hGa hWhi hDec
  intro k _ _ _ m n h X η S₁ A M₁ φ t' D ε hm hε hι hD hP
  have hC := hCmp k n
  have hB := hBas k
  have hcard : ∀ u ∉ placesOver₉ k (S₁ : Set (Pl k)), (A u).card = n := fun u hu => (hP.mem.2.2 u hu).1
  obtain ⟨⟨V, hVc, hV⟩, hVr⟩ := hSp k n η (placesOver₉ k (S₁ : Set (Pl k))) Set.univ A (X.ιu M₁) hcard
  have hVmem : ∀ w ∈ V, IsInvariantRationalUnipotentFromRow n ⇑w ∧ ∀ y, RightTranslationOperator₂ (jE y) w ∈ V := by
    intro w hw
    obtain ⟨hI, hL⟩ := (hV w).1 hw
    exact ⟨hI.1.1, fun y => (hV _).2 ⟨(hVr w).1 (jE y) (fun u _ => (hC.jE y).2 u) hI, (hVr w).2 y hL⟩⟩
  have hφV : φ ∈ V := (hV φ).2 ⟨hP.mem, hP.lev⟩
  obtain ⟨v, hv⟩ := hKi k k m n X h.le V φ ε hm hε hVc hVmem hφV hP.sm
  obtain ⟨w₀, hw₀V, hw₀s, hw₀⟩ := hv.top h
  obtain ⟨e, he, hKfe⟩ := hKf m
  have stg : TestVectorBaseData X h.le η S₁ A M₁ φ V ε v (t' ∘ Fin.castLE h.le) t' :=
    ⟨hm, hε, hP, hVc, hV, hv, fun i => (ideleEmbedding_apply_of_id X.toExt hι _).symm⟩
  obtain ⟨ε', hε', hlow⟩ := hLow k k m n X h.le η S₁ A M₁ φ V ε v _ t' stg
  obtain ⟨M₀, K, hga⟩ := hGa k k m n X h.le η S₁ A M₁ φ V ε v _ t' D stg hD
  have hw₀I := (hV w₀).1 hw₀V
  have hw₀L : Lev Set.univ M₁ ⇑w₀ := by
    have := hw₀I.2
    rwa [ideleEmbedding_apply_of_id X.toExt hι] at this
  obtain ⟨C, hC'⟩ := hDec k m n h X η w₀ M₁ t' e hm hι hP.ch hw₀I.1.1 hw₀I.1.2.1 hw₀s hw₀L
  refine ⟨ε', C, M₀, K, e, hε', fun S hS r M hF hBs => ?_⟩
  have hpin : ∀ i, pinf (t' i).val = 1 := fun i => (hBs i).1
  have hlt : ∀ u ∈ S, ‖pv u M.val‖ < 1 := m_lt hB hF.lt
  obtain ⟨T, hT⟩ := hKfe k k m n X h.le S M D le_rfl h hD hF.md hlt hF.th
  have stgS : PlaceSetDependentData X h.le D D M₁ S₁ (t' ∘ Fin.castLE h.le) t' S r M e m T (fun _ => True) :=
    ⟨hS, hF, he, hT, by rw [placesOver_self_unequalRankLemmas]; exact hBs, Or.inr ⟨h, rfl, rfl⟩⟩
  have hS1 : placesOver₉ k (S₁ : Set (Pl k)) ⊆ placesOver₉ k (S : Set (Pl k)) := by
    rw [placesOver_self_unequalRankLemmas, placesOver_self_unequalRankLemmas]; exact_mod_cast hS
  obtain ⟨-, -, -, -, hTIn, hTlast⟩ := hfmT k k n X.toExt S (M ^ e) T hT.1
  have hTw : In η (placesOver₉ k (S : Set (Pl k))) A (T w₀) :=
    hTIn η A w₀ (fun u hu => hcard u (fun h' => hu (hS1 h'))) (in_mono hS1 hw₀I.1)
  have hτ : glInfiniteComponent (tau m t') = 1 := tau_inf (hMat (Ad k) n) m t' hpin
  have key : ∀ p < m, ∀ g, co X.c p (RightTranslationOperator₂ (tau m t') (T w₀)) (up h.le g) =
      cutoffFirstFactor X h.le T v (tau m t') (fun _ => True) p g := fun p hp g =>
    coefficient_rightTranslate_upperBlock_eq_testFamily X hι h T v w₀ t' (hCo1 k n X.c) (hRt k n) (hCmp k m) (hMat (Ad k) m) (hExt k k X.toExt m n h.le)
      (hTlast X.c) hw₀ hτ p hp g
  have k0 : (fun g => co X.c 0 (RightTranslationOperator₂ (tau m t') (T w₀)) (up h.le g)) = cutoffFirstFactor X h.le T v (tau m t') (fun _ => True) 0 :=
    funext (key 0 hm)
  obtain ⟨hG1, hG2⟩ := hga D S r M e m T _ stgS
  obtain ⟨hkin, hwhi⟩ := hWhi k k m n X h.le η S₁ A M₁ φ V ε v _ t' D D S r M e m T _ stg stgS
  refine ⟨RightTranslationOperator₂ (tau m t') (T w₀), cuspidal_rightTranslate (hRt k n) _ _ hTw.1, fun g => hC' S M T hF.md hT.1 hpin g, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp N
    obtain ⟨M', K', hMK⟩ := hG1 p hp N
    refine ⟨M', K', ?_⟩
    convert hMK using 1
    funext g
    exact key p hp g
  · intro N
    have := hG2 N
    rw [← k0] at this
    exact this
  · intro y g hy
    show co X.c 0 _ (up h.le (g * y)) = co X.c 0 _ (up h.le g)
    rw [key 0 hm, key 0 hm]
    exact hkin y g hy
  · intro g hg
    have := hSupp k k m n X h.le η S₁ A M₁ φ V ε v _ t' D D S r M e m T _ stg stgS g hg
    rw [← k0] at this
    exact this
  · intro σ hσ
    have := hlow D D S r M e m T _ stgS σ hσ
    rw [← k0] at this
    exact this
  · rw [← k0] at hwhi
    exact hwhi
