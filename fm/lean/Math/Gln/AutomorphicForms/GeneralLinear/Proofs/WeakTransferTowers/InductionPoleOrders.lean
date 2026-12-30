import Gln.AutomorphicForms.GeneralLinear.Proofs.WeakTransferTowers.TwistedPoleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionPoleOrders
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.WeakTransferTowers

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.NumberFieldPlaces.St_up → GeneralLinearForms.SatakeUniqueness.SatakeParametersUnique₂ → GeneralLinearForms.WhittakerExponentBound.St_cS → GeneralLinearForms.ArchimedeanParameters.TwistedFormSatakeParameters → GeneralLinearForms.SphericalZetaIntegral.UnramifiedEigenformOrderedSatake → GeneralLinearForms.WhittakerRays.St_o0 → GeneralLinearForms.WhittakerRays.St_mul → GeneralLinearForms.WhittakerExponentBound.InducedParametersPoleOrders → GeneralLinearForms.WeakTransferTowers.TwistedWeakInductionPoleOrder := by
  intro hq1 hup _ hcS htw hsph ho0 hmul hccmp F E _ _ _ _ _ _ _ _ _ p V V' fd fd' c μ μ' e Y o o' hV hV' hc hμ hμ' he hW ho ho' z hz
  obtain ⟨b, hb, hY⟩ := hW
  have hμn : μ.n = 1 := by
    obtain ⟨u⟩ : Nonempty (Pl F) := (hq1 F).2.1.nonempty
    exact ((hμ u).1).symm
  have hμn' : μ'.n = 1 := by
    obtain ⟨u⟩ : Nonempty (Pl E) := (hq1 E).2.1.nonempty
    exact ((hμ' u).1).symm
  obtain ⟨e', -, he'⟩ := htw E e μ' hμn'
  choose g _ hg using fun i => htw F (Y.f i) μ hμn
  have hEe' : Eigen e' := hb.mono fun w hw => ⟨_, he' w _ _ hw (hμ' w)⟩
  have hEY : ∀ i, Eigen (Y.f i) := fun i => hY.mono fun v hv => by
    obtain ⟨β, hβ, _⟩ := hv
    exact ⟨β i, hβ i⟩
  have hEg : ∀ i, Eigen (g i) := fun i => (hEY i).mono fun v hv => by
    obtain ⟨a, ha⟩ := hv
    exact ⟨_, hg i v _ _ ha (hμ v)⟩
  choose O hO using fun w => ho0 E w e' hEe'
  choose O' hO' using fun i u => ho0 F u (g i) (hEg i)
  obtain ⟨M, N, V1, T, V1', T', fd1, fd1', h1, h1', hT, hT', hpM, hBk, hBK, hOv, -⟩ :=
    hcS F E p (Filter.eventually_cofinite.mp hY).toFinset (Filter.eventually_cofinite.mp hb).toFinset hV.1
  have eV : V1 = V := Finset.ext fun u => (h1.2.1 u).trans (hV.2.1 u).symm
  have eV' : V1' = V' := Finset.ext fun u => (h1'.2.1 u).trans (hV'.2.1 u).symm
  subst eV eV'
  have hPar : Par e' (V1' ∪ T') (fun w => (b w).map (· * characterBaseChange E c w)) := fun w hw => by
    refine he' w _ _ ?_ (hμ' w)
    by_contra hn
    exact hw (hBK (by simpa using hn))
  have hYs : ∀ v ∉ V1 ∪ T, RealIsobaricSum.HasIsobaricSatakeParameters ⟨Y.r, g, Y.x⟩ v (GeneralLinearForms.WhittakerExponentBound.ind E (fun w => (b w).map (· * characterBaseChange E c w)) v) := fun v hv => by
    have h0 : Y.HasIsobaricSatakeParameters v (GeneralLinearForms.WhittakerExponentBound.ind E b v) := by
      by_contra hn
      exact hv (hBk (by simpa [GeneralLinearForms.WhittakerExponentBound.ind] using hn))
    obtain ⟨β, hβ, hs⟩ := h0
    refine ⟨fun i => (β i).map (· * c v), fun i => hg i v _ _ (hβ i) (hμ v), ?_⟩
    rw [ind_map_mul_resC hup, hs]
    rw [← Multiset.coe_mapAddMonoidHom, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Multiset.coe_mapAddMonoidHom, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun x _ => mul_right_comm _ _ _
  have h := hccmp F E p M V1 T V1' T' fd fd' e' _ ⟨Y.r, g, Y.x⟩ O O' hV hV' hT hT' hpM hOv hPar hYs
    (fun w _ => hO w) (fun i u _ => hO' i u) z hz
  have hL : ∀ i, ∀ u ∈ V1, o' i u (z ^ fd u * (q u ^ Y.x i : ℝ) / c u) = O' i u (z ^ fd u * (q u ^ Y.x i : ℝ)) := fun i u hu => by
    refine (mv hsph hmul F u (Y.f i) μ (g i) c _ _ hμ (hEY i) (hg i) (ho' i u hu) (hO' i u) _ ?_).symm
    have hq : (0 : ℝ) < q u := lt_of_lt_of_le two_pos ((hq1 F).1 u)
    exact mul_ne_zero (pow_ne_zero _ hz) (by exact_mod_cast (Real.rpow_pos_of_pos hq _).ne')
  have hR : ∀ w ∈ V1', o w (z ^ fd' w / characterBaseChange E c w) = O w (z ^ fd' w) := fun w hw =>
    (mv hsph hmul E w e μ' e' (characterBaseChange E c) _ _ hμ' he he' (ho w hw) (hO w) _ (pow_ne_zero _ hz)).symm
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hL i), Finset.sum_congr rfl hR]
  exact h

end GeneralLinearForms.Proofs₂.InductionPoleOrders
