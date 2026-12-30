import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Evaluation.CharacterConductor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.LocalRayVector (act_def orbit_fin cont_act inv_act moderateGrowth_act₂)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1)
open GeneralLinearForms.Proofs₂.BandIdentityComparison (logDet_mul_eq_add₂ logDet_continuous)
open GeneralLinearForms.Proofs₂.QuotientMeasureRightInvariance (invTranspose_mul₁₂ invTranspose_rational)

namespace GeneralLinearForms.Proofs₂.GammaGlobalIntegralEvaluation

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem infiniteComponent_transposeInv (y : G k n) : glInfiniteComponent (transposeInverse₃ y) = transposeInverse₃ (glInfiniteComponent y) := GeneralLinearForms.Proofs₂.GoodIntegrandPeriodBound.map_tinv' _ y

theorem mapDomain_up_inverseTranspose_comm (μ : G k m →₀ ℂ) : (μ.mapDomain (up m.le_succ)).mapDomain transposeInverse₃ = (μ.mapDomain transposeInverse₃).mapDomain (up m.le_succ) := by
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  have : (transposeInverse₃ ∘ up m.le_succ : G k m → G k (m + 1)) = up m.le_succ ∘ transposeInverse₃ := funext fun y => GeneralLinearForms.Proofs₂.LongWeylElement.invTranspose_blockEmbed _ y
  rw [this]

theorem gg_wH_of_gg_co [AdeleTopologyProperties k] {c : k} {Φ : G k (m + 1) → ℂ} (h : IsGaugeDominated fun x => co c 0 Φ (up m.le_succ x * 1)) : IsGaugeDominated (wH c Φ) := by
  have e : wH c Φ = fun x => co c 0 Φ (up m.le_succ x * 1) := by funext x; simp [wH]
  rw [e]; exact h

theorem main : SymmetricFunctions.St_cos → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → GodementJacquet.St_ht → EisensteinSums.MirabolicCoefficientProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → GaugeLinearCombination → GaugeIntegrableFarRight → WhittakerProductIntegrable → GlobalIntegralFunctionalEquation → St_op → St_side → IteratedLocalOperatorsProperties → DualWhittakerFactorisation → DualSatakeParametersInverse → InvolutionPreservesLocalWhittaker → TranslatesPreserveLocalWhittaker → St_eval := by
  intro hcos hb hcmp hl hm hun hht hC hL hS hL1 hw hfe hop hside hactL hdFP hmir hthl hactl
  intro k _ _ _ v m c S a b r ϖ Φ₁ Ξ w w' κ κ' t₀ N T χ e ζ u₁ μ₁ op W W' κP κP' ν ν' hPD hTw hu₁ hZ hrel hFP hFP' hloc
  have hc0 : c ≠ 0 := hPD.hc.1
  have hSP : S.erase v ∪ insert v T = S ∪ T := by
    ext u
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro (⟨-, h⟩ | rfl | h)
      · exact Or.inl h
      · exact Or.inl hPD.hv
      · exact Or.inr h
    · rintro (h | h)
      · by_cases hu : u = v
        · exact Or.inr (Or.inl hu)
        · exact Or.inl ⟨hu, h⟩
      · exact Or.inr (Or.inr h)
  have hoff : ∀ u ∉ S ∪ T, u ∉ S ∧ u ∉ ((insert v T : Finset (Pl k)) : Set (Pl k)) := fun u hu =>
    ⟨fun h => hu (Finset.mem_union_left _ h), fun h => hu (hSP ▸ Finset.mem_union_right _ h)⟩
  obtain ⟨⟨μP, hμP, hactP⟩, -, hFa⟩ := hactL k (m + 1) (insert v T) ν
  obtain ⟨⟨μP', hμP', hactP'⟩, -, hFa'⟩ := hactL k m (insert v T) ν'
  have F1 := hFa c Φ₁ W κP hPD.isPreparedVector.mg.1 hFP
  have F1' := hFa' (-c) Ξ W' κP' hPD.mgX.1 hFP'
  rw [hactP] at F1
  rw [hactP'] at F1'
  have c2 : Continuous (act μP Φ₁) := cont_act _ hPD.isPreparedVector.mg.1
  have i2 : IsInvariantRationalUnipotentFromRow (m + 1) (act μP Φ₁) := inv_act _ hPD.isPreparedVector.inv
  have g2 : HasModerateGrowthOfOrder r (act μP Φ₁) := moderateGrowth_act₂ (hht k _) _ hPD.isPreparedVector.mg
  have gX : HasModerateGrowthOfOrder r (act μP' Ξ) := moderateGrowth_act₂ (hht k _) _ hPD.mgX
  have iX : IsInvariantRationalUnipotentFromRow m (act μP' Ξ) := inv_act _ hPD.invX
  have s2 : ∀ u ∉ S ∪ T, Sat u (act μP Φ₁) (a u) := fun u hu =>
    sat_act hcmp hcos μP (fun y hy => (hμP y hy).2 u (hoff u hu).2) (hPD.isPreparedVector.sat u (hoff u hu).1).1
  have sX : ∀ u ∉ S ∪ T, Sat u (act μP' Ξ) (b u) := fun u hu =>
    sat_act hcmp hcos μP' (fun y hy => (hμP' y hy).2 u (hoff u hu).2) (hPD.satX u (hoff u hu).1).1
  have G2 := gaugeBound_whittakerCoeff_act hL hS c Φ₁ hPD.isPreparedVector.mg.1 (fun y hy => (hPD.isPreparedVector.gg y hy).1) μP fun y hy => (hμP y hy).1
  have ct : Continuous (transposeInverse₃ : G k (m + 1) → G k (m + 1)) := (hun k (m + 1)).2.1
  have G2t : ∀ y, glInfiniteComponent y = 1 → IsGaugeDominated fun x => co c 0 (act μP Φ₁ ∘ transposeInverse₃) (up m.le_succ x * y) := by
    rw [act_comp_transposeInv]
    exact gaugeBound_whittakerCoeff_act hL hS c (Φ₁ ∘ transposeInverse₃) (hPD.isPreparedVector.mg.1.comp ct) (fun y hy => (hPD.isPreparedVector.gg y hy).2) _
      (supp_map _ _ _ fun y hy => by rw [infiniteComponent_transposeInv, (hμP y hy).1, GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.transposeInv_one_eq_one])
  have eM : (μ₁.mapDomain fun y => up m.le_succ (finitePlaceEmbedding u₁ y)) = (μ₁.mapDomain (finitePlaceEmbedding u₁)).mapDomain (up m.le_succ) :=
    Finsupp.mapDomain_comp (f := finitePlaceEmbedding u₁) (g := up m.le_succ)
  have hj1 : ∀ y ∈ (μ₁.mapDomain (finitePlaceEmbedding u₁)).support, glInfiniteComponent y = 1 := supp_map _ _ _ fun y _ => ((hcmp k m).jF u₁ y).1
  have hM1 : ∀ y ∈ ((μ₁.mapDomain (finitePlaceEmbedding u₁)).mapDomain (up m.le_succ)).support, glInfiniteComponent y = 1 :=
    supp_map _ _ _ fun y hy => by rw [infiniteComponent_upperLeftEmbedding hm, hj1 y hy, map_one]
  have eMt : ((μ₁.mapDomain (finitePlaceEmbedding u₁)).mapDomain (up m.le_succ)).mapDomain transposeInverse₃ = ((μ₁.mapDomain (finitePlaceEmbedding u₁)).mapDomain transposeInverse₃).mapDomain (up m.le_succ) := mapDomain_up_inverseTranspose_comm _
  have hjt : ∀ y ∈ ((μ₁.mapDomain (finitePlaceEmbedding u₁)).mapDomain transposeInverse₃).support, glInfiniteComponent y = 1 :=
    supp_map _ _ _ fun y hy => by rw [infiniteComponent_transposeInv, hj1 y hy, GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.transposeInv_one_eq_one]
  obtain ⟨z1, z2⟩ := hZ _ c2 i2 (s2 u₁ hu₁)
  rw [eM] at z1 z2
  have Gd1 : Gd u₁ c (act ((μ₁.mapDomain (finitePlaceEmbedding u₁)).mapDomain (up m.le_succ)) (act μP Φ₁)) :=
    ⟨cont_act _ c2, inv_act _ i2, z1, gg_wH_of_gg_co (gaugeBound_whittakerCoeff_act hL hS c _ c2 G2 _ hM1 1 (map_one _))⟩
  have Gd2 : Gd u₁ c (act ((μ₁.mapDomain (finitePlaceEmbedding u₁)).mapDomain (up m.le_succ)) (act μP Φ₁) ∘ transposeInverse₃) :=
    ⟨(cont_act _ c2).comp ct, invariant_comp_transposeInv₂ hm (inv_act _ i2), z2, by
      rw [act_comp_transposeInv]
      exact gg_wH_of_gg_co (gaugeBound_whittakerCoeff_act hL hS c _ (c2.comp ct) G2t _
        (supp_map _ _ _ fun y hy => by rw [infiniteComponent_transposeInv, hM1 y hy, GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.transposeInv_one_eq_one]) 1 (map_one _))⟩
  obtain ⟨E, σ₀, dE, hE⟩ := hfe k m c _ (act μP' Ξ) χ r u₁ hc0 Gd1 Gd2 gX iX hTw.ch
  have hrel' : ∀ s x, ((μ₁.mapDomain (finitePlaceEmbedding u₁)).sum fun y a => a * (GammaMultiplicativity.tw (act μP' Ξ) χ (x * y⁻¹) * exp ((s - 1 / 2) * lnd (x * y⁻¹)))) =
      op s * (GammaMultiplicativity.tw (act μP' Ξ) χ x * exp ((s - 1 / 2) * lnd x)) := by
    intro s
    refine rel_tr _ (fun x => GammaMultiplicativity.tw Ξ χ x * exp ((s - 1 / 2) * lnd x)) _ μP'.support _ (fun x => theta_act hl hTw.ch μP' Ξ (s - 1 / 2) x) ?_ _ fun x => ?_
    · intro z hz
      exact supp_map _ _ (fun y => z * y = y * z) fun y _ => comm1 hcmp ((hμP' z hz).2 u₁ (hoff u₁ hu₁).2) y
    · rw [Finsupp.sum_mapDomain_index (by simp) (by intro a b c; ring)]
      exact hrel s x
  obtain ⟨σ₁, hO1⟩ := oneSide hl hm hC hL hL1 hw hop c _ c2 i2 G2 _ r gX iX χ hTw.ch _ hj1 op hrel'
  obtain ⟨σ₂, hO2⟩ := oneSide hl hm hC hL hL1 hw hop c _ (c2.comp ct) (invariant_comp_transposeInv₂ hm i2) G2t _ r (moderateGrowth_comp_transposeInv hun hht gX) (invariant_comp_transposeInv₂ hm iX) (ci χ)
    (GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.char_ci hTw.ch) _ hjt (fun s => op (1 - s)) (rel_dual hl _ _ χ op hrel')
  rw [← eMt, ← act_comp_transposeInv] at hO2
  have hdj : Disjoint (S.erase v) (insert v T) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    rcases Finset.mem_insert.1 hu' with h | h
    · exact (Finset.mem_erase.1 hu).1 h
    · exact Finset.disjoint_left.1 hTw.dj (Finset.mem_erase.1 hu).2 h
  have hUn : IsUnramifiedCharacterOff c ((S.erase v ∪ insert v T : Finset (Pl k)) : Set (Pl k)) := by
    rw [hSP]
    exact ⟨hc0, fun D hD u hu => hPD.hc.2 D hD u fun h => hu (by simpa using Or.inl h)⟩
  have hlc : ∀ u ∈ insert v T, _ := fun u hu => exists_local_level_conductor hthl hactl u c (W u) (W' u) (ν u) (ν' u) χ (hloc u hu).1 (hloc u hu).2.1 (hloc u hu).2.2 (by
    rcases Finset.mem_insert.1 hu with rfl | h
    · exact exists_cu_eq_one_of_near_one hb hTw.atv (ϖ u) (hPD.hϖ u)
    · exact hTw.sm u h)
  obtain ⟨σ₃, hS1⟩ := hside k m c (S.erase v) (insert v T) ϖ a b e _ _ χ _ _ κP κP' r hPD.hm hdj hPD.hϖ hUn g2 i2 gX iX
    (gg_wH_of_gg_co (G2 1 (map_one _))) hTw.ch hTw.tr
    (fun u hu => by
      rw [hSP] at hu
      exact ⟨s2 u hu, sX u hu, (hPD.isPreparedVector.sat u (hoff u hu).1).2, (hPD.satX u (hoff u hu).1).2, hTw.un u hu⟩)
    F1 F1' fun u hu => (hlc u hu).1
  have hinv0 : ∀ x : Multiset ℂ, (0 : ℂ) ∉ x → (0 : ℂ) ∉ x.map (·⁻¹) := by
    intro x hx h
    obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 h
    rw [inv_eq_zero] at hy0
    exact hx (hy0 ▸ hy)
  obtain ⟨σ₄, hS2⟩ := hside k m c (S.erase v) (insert v T) ϖ (iv a) (iv b) (fun u => (e u)⁻¹) _ _ (ci χ) _ _ (κP ∘ th) (κP' ∘ th) r hPD.hm hdj hPD.hϖ hUn
    (moderateGrowth_comp_transposeInv hun hht g2) (invariant_comp_transposeInv₂ hm i2) (moderateGrowth_comp_transposeInv hun hht gX) (invariant_comp_transposeInv₂ hm iX)
    (gg_wH_of_gg_co (G2t 1 (map_one _))) (GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.char_ci hTw.ch)
    (fun z hz => by rw [GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.ci_apply, hTw.tr z hz, inv_one])
    (fun u hu => by
      rw [hSP] at hu
      have ha := (hPD.isPreparedVector.sat u (hoff u hu).1).2
      have hb' := (hPD.satX u (hoff u hu).1).2
      exact ⟨hmir k _ u _ _ (s2 u hu) ha, hmir k _ u _ _ (sX u hu) hb', hinv0 _ ha, hinv0 _ hb', GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation.chAt_ci_inv (hTw.un u hu)⟩)
    (hdFP k (m + 1) c _ _ _ _ c2 i2 F1) (hdFP k m (-c) _ _ _ _ gX.1 iX F1') fun u hu => (hlc u hu).2
  rw [hSP] at hS1 hS2
  refine ⟨E, max σ₀ (max σ₁ (max σ₂ (max σ₃ σ₄))), dE, fun s hs L L' hL hL' => ?_⟩
  simp only [max_lt_iff] at hs
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  have hL2 : HasProd (fun u : {u // u ∉ S ∪ T} => (eulerFactorPolynomial (ten (iv a u) (iv b u)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' := by
    have e1 : ∀ u : Pl k, ten (iv a u) (iv b u) = iv (tn a b) u := fun u => tensor_map_inv _ _
    simp only [e1]
    exact hL'
  constructor
  · rw [(hE s h0).1, hO1 s h1, hS1 s h3 L hL]; ring
  · rw [(hE s h0).2, hO2 s h2, hS2 s h4 L' hL2]; ring

end GeneralLinearForms.Proofs₂.GammaGlobalIntegralEvaluation
