import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.EqualRankLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EqualRankTestFamily
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_red → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 →
    MirabolicExpansion.CoefficientSatakeParameters → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → SmoothVectors₃.SmoothFunctionGaugeEstimates → SmoothVectors₃.SmoothVectorFamilyExistence → SmoothVectors₃.St_kf → ExtensionEmbeddingPropertiesHold → NumberFieldPlaces.St_up → DatumConstantsNeZero → TranslateMeanProperties → St_fSupp →
    St_fLow → St_fGa → FirstFactorWhittakerProperty → TestVectorFamilyEqualRank := by
  intro hB _ hCm _ hMt _ _ hC1 _ _ _ hSp _ hKi hKf _ _ _ hmT hSupp hLow hGa hWhi
  intro k k' _ _ _ _ _ _ _ n X η S₁ A M₁ φ t D D' ε hn hε hD hD' hP ht1
  have hc₁ : ∀ w ∉ placesOver₉ k' (S₁ : Set (Pl k)), (A w).card = n := fun w hw => (hP.mem.2.2 w hw).1
  obtain ⟨⟨V, hVc, hVm⟩, hVr⟩ := hSp k' n η (placesOver₉ k' (S₁ : Set (Pl k))) Set.univ A (X.ιu M₁) hc₁
  have Cm' := hCm k' n
  have hVi : ∀ w ∈ V, IsInvariantRationalUnipotentFromRow n w ∧ ∀ y, RightTranslationOperator₂ (jE y) w ∈ V := fun w hw => by
    have h := (hVm w).1 hw
    exact ⟨h.1.1.1, fun y => (hVm _).2 ⟨(hVr w).1 (jE y) (fun u _ => (Cm'.jE y).2 u) h.1, (hVr w).2 y h.2⟩⟩
  have hφV : φ ∈ V := (hVm φ).2 ⟨hP.mem, hP.lev⟩
  obtain ⟨v, hv⟩ := hKi k k' n n X le_rfl V φ ε hn hε hVc hVi hφV hP.sm
  have hStg : TestVectorBaseData X le_rfl η S₁ A M₁ φ V ε v t (X.ιu ∘ t) := ⟨hn, hε, hP, hVc, hVm, hv, fun i => rfl⟩
  obtain ⟨ε', hε', hlow⟩ := hLow k k' n n X le_rfl η S₁ A M₁ φ V ε v t (X.ιu ∘ t) hStg
  obtain ⟨M₀, K, hga⟩ := hGa k k' n n X le_rfl η S₁ A M₁ φ V ε v t (X.ιu ∘ t) D' hStg hD'
  obtain ⟨e, he, hkf⟩ := hKf (n - 1)
  refine ⟨v, ε', M₀, K, e, hv.diff, hv.cpt, hv.zero, hε', fun S hS r M hfit hbase => ?_⟩
  obtain ⟨T, hT⟩ := hkf k k' n n X le_rfl S M D (Nat.sub_le n 1) (Nat.sub_lt hn one_pos) hD hfit.md
    (fun u hu => (hfit.lt u hu).trans_le (pow_le_one₀ (norm_nonneg _) (nat_le_one (hB k) u r))) hfit.th
  have hKfT : Kf X le_rfl S M e (n - 1) T := hT
  have hSS : PlaceSetDependentData X le_rfl D D' M₁ S₁ t (X.ιu ∘ t) S r M e (n - 1) T (cut (M ^ e)) :=
    ⟨hS, hfit, he, hKfT, hbase, Or.inl ⟨rfl, Nat.sub_add_cancel (Nat.succ_le_of_lt hn), rfl, ht1⟩⟩
  obtain ⟨hTn, -, -, -, hTin, -⟩ := hmT k k' n X.toExt S (M ^ e) T hT.1
  have hsub : placesOver₉ k' (S₁ : Set (Pl k)) ⊆ placesOver₉ k' (S : Set (Pl k)) := fun w hw =>
    show w.under (𝓞 k) ∈ (S : Set (Pl k)) from hS hw
  have hc : ∀ u ∉ placesOver₉ k' (S : Set (Pl k)), (A u).card = n := fun u hu => hc₁ u fun h => hu (hsub h)
  have hvS : ∀ x, In η (placesOver₉ k' (S : Set (Pl k))) A (v x) := fun x => in_mono hsub ((hVm _).1 (hv.mem x).1).1
  have hIS : ∫ x, v x ∈ V := int_mem V hVc fun x => (hv.mem x).1
  refine ⟨T, hTn, fun x => hTin η A (v x) hc (hvS x), hTin η A _ hc (in_mono hsub ((hVm _).1 hIS).1), fun Φ hΦ => ?_⟩
  have ha : (fun p g => co X.c p (Φ (lastRow₄ g)) (X.j le_rfl g)) = cutoffFirstFactor X le_rfl T v (tau n (X.ιu ∘ t)) (cut (M ^ e)) := by
    funext p g
    rw [hΦ]
    unfold cutoffFirstFactor
    rw [tau_n (hMt _ n), mul_one]
    split_ifs
    · rfl
    · rw [co_zero (hC1 k' n X.c)]; rfl
  have ha0 : (fun g => co X.c 0 (Φ (lastRow₄ g)) (X.j le_rfl g)) = cutoffFirstFactor X le_rfl T v (tau n (X.ιu ∘ t)) (cut (M ^ e)) 0 :=
    funext fun g => congrFun (congrFun ha 0) g
  have hB' := hB k
  have hΦc : Continuous Φ := by
    have hΦe : Φ = fun x => if cut (M ^ e) x then T (v (pinf ∘ x)) else 0 := funext hΦ
    rw [hΦe]
    have hc0 := cut_clopen (n := n) hB' (M ^ e)
    refine continuous_if (fun a ha' => by rw [hc0.frontier_eq] at ha'; exact absurd ha' (Set.notMem_empty a)) ?_
      continuousOn_const
    exact (T.continuous.comp (hv.diff.continuous.comp (continuous_pi fun i => hB'.cont.1.comp (continuous_apply i)))).continuousOn
  have hCu : ∀ x, IsCuspidalFunction₂ (Φ x) := fun x => by
    rw [hΦ]
    split_ifs
    · exact (hTin η A (v _) hc (hvS _)).1
    · exact cuspidal_zero
  have hW := hWhi k k' n n X le_rfl η S₁ A M₁ φ V ε v t (X.ιu ∘ t) D D' S r M e (n - 1) T (cut (M ^ e)) hStg hSS
  obtain ⟨hgall, hga0⟩ := hga D S r M e (n - 1) T (cut (M ^ e)) hSS
  refine ⟨hΦc, hCu, ?_, ?_⟩
  · rw [ha]
    exact ⟨hgall, hga0, hW.1, hSupp k k' n n X le_rfl η S₁ A M₁ φ V ε v t (X.ιu ∘ t) D D' S r M e (n - 1) T (cut (M ^ e)) hStg hSS,
      hlow D D' S r M e (n - 1) T (cut (M ^ e)) hSS⟩
  · rw [ha0]; exact hW.2

end GeneralLinearForms.Proofs₂.EqualRankTestFamily
