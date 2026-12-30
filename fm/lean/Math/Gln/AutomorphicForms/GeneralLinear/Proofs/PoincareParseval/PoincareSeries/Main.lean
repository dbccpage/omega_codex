import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.PoincareSeries.CoefficientsToNorms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParsevalPoincareSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.PoincareParseval_cut GeneralLinearForms.Proofs₂.CentralAverage

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem ot (B : St_base) (hcut : PoincareParseval.St_cut) (hn : PoincareParseval.UnipotentQuotientFiniteMeasure) {D : AuxiliaryPlaceData k} (hD : D.IsAdmissibleAuxiliaryPlaces) {Ω W : Set (G k m)} (hΩ : IsCompact Ω) (hW : W ∈ 𝓝 1) {t : D.u₂.adicCompletion k} (ht : t ≠ 0)
    (h1 : ∀ (γ : GL (Fin m) k) (h : G k m), h ∈ UnipotentSaturation₂ ((fun p : G k m × G k m => p.1 * p.2⁻¹) '' (Ω ×ˢ W)) → rat γ * h ∈ UnipotentSaturation₂ ((fun p : G k m × G k m => p.1 * p.2⁻¹) '' (Ω ×ˢ W)) →
      gv D.u₂ h ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ D.u₂ m t) → gv D.u₂ (rat γ * h) ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ D.u₂ m t) → Uni γ)
    {A : G k m → ℂ} (hA : IsAdapted₂ D A) (hs : ∀ g, A g ≠ 0 → g ∈ UnipotentSaturation₂ Ω) : ∃ L, IsOneTermFunction (unipotentSaturationCutoff D.u₂ t A) L := by
  obtain ⟨c1, c2, -, -, -, C, hC⟩ := hcut k m D A t hD ht hA
  have s1 : ∀ g, unipotentSaturationCutoff D.u₂ t A g ≠ 0 → g ∈ UnipotentSaturation₂ Ω ∧ gv D.u₂ g ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ D.u₂ m t) := fun g hg => by
    unfold unipotentSaturationCutoff at hg
    split_ifs at hg with h
    · exact ⟨hs g hg, h⟩
    · exact (hg rfl).elim
  obtain ⟨L, hL⟩ := hΩ.exists_bound_of_continuousOn (B.om k m).lnd.1.continuousOn
  refine ⟨L, c1, ne_invQ B c2, ⟨C, fun g => ?_⟩, ⟨_, (hn k m Ω hΩ).1, fun g hg => (s1 g hg).1⟩, fun g hg => ?_, _, inter_mem hW (kl_nhd B D.u₂ ht),
    one_of (S := {h | h ∈ UnipotentSaturation₂ ((fun p : G k m × G k m => p.1 * p.2⁻¹) '' (Ω ×ˢ W)) ∧ gv D.u₂ h ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ D.u₂ m t)}) (fun γ h a b => h1 γ h a.1 b.1 a.2 b.2) fun h v hv h0 => ?_⟩
  · unfold unipotentSaturationCutoff
    split_ifs
    · exact hC g
    · exact norm_zero.trans_le ((norm_nonneg _).trans (hC 1))
  · obtain ⟨y, hy, h⟩ := (s1 g hg).1
    have := hL _ h
    rw [PoincareParseval_cut.logNormDet_unipotent_mul₅ B hy] at this
    exact abs_le.1 this
  · obtain ⟨⟨y, hy, h2⟩, h3⟩ := s1 _ h0
    rw [map_mul, mul_congruence_mem_unipotentSaturation_iff B hv.2] at h3
    exact ⟨⟨y, hy, (_, v), ⟨h2, hv.1⟩, by simp only; group⟩, h3⟩

theorem IwX_E_sumN_of_IwX (B : St_base) {u : Pl k} {t ξ} {A : G k m → ℂ} (h : IwahoriForms.IwX u t ξ A) (x : ℝ) : IwahoriForms.IwX u t ξ fun g => E m (sumOverUnipotentCosets A) g x := by
  intro κ hκ d h1 h2 y
  simp only [E, logNormDet_mul_finiteEmbedding_integralGL B hκ, sumOverUnipotentCosets, ← mul_assoc, h κ hκ d h1 h2, tsum_mul_left]

theorem auxiliary_property_of_function {h : 0 < m} {φ : G k m → ℂ} (hφ : IsCuspidalEigenform₂ h φ) : GodementJacquet.IsBoundedAutomorphicScalarFixed φ := by
  obtain ⟨c, -, z⟩ := hφ
  exact ⟨c.cont, c.bdd, fun γ g _ => c.inv γ g, z⟩

theorem cut_idx (B : St_base) {D : AuxiliaryPlaceData k} {t : D.u₂.adicCompletion k} {c r : ℝ≥0∞} (H : ∀ f : G k m → ℝ≥0∞, Measurable f → IsInvariantRationalUnipotentFromRow 0 f →
    (∀ κ ∈ KO D.u₂ m, ∀ g, f (g * finitePlaceEmbedding D.u₂ κ) = f g) → (∀ g, f g ≠ 0 → NK D.u₂ g) →
    c * ∫⁻ g, f g ∂qm k m 0 = r * ∫⁻ g, f g * (if gv D.u₂ g ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ D.u₂ m t) then 1 else 0) ∂qm k m 0) {A : G k m → ℂ} (hA : IsAdapted₂ D A) {ω : ℝ → ℝ≥0∞} (hω : Measurable ω) :
    c * ∫⁻ g, ‖A g‖ₑ ^ 2 * ω (lnd g) ∂qm k m 0 = r * ∫⁻ g, ‖unipotentSaturationCutoff D.u₂ t A g‖ₑ ^ 2 * ω (lnd g) ∂qm k m 0 := by
  rw [H (fun g => ‖A g‖ₑ ^ 2 * ω (lnd g)) ((hA.cont.measurable.enorm.pow_const 2).mul (hω.comp (B.om k m).lnd.1.measurable))
    (fun γ g hγ => by simp only [ne_invQ B hA.ne γ g hγ, logNormDet_rat_mul (B.om k m)]) (fun κ hκ g => by simp only [hA.t2.2 κ hκ, logNormDet_mul_finiteEmbedding_integralGL B hκ])
    (fun g hg => hA.t2.1 g fun h0 => hg (by simp [h0]))]
  congr 2
  funext g
  unfold unipotentSaturationCutoff
  split_ifs <;> simp

theorem main : ConverseTheoremPreliminaries.St_base → LocalSphericalIntegrals.LocalHaarMeasureProperties → ConverseTheoremPreliminaries.SimpleTypeAutomorphicCuspidal → ConverseTheoremPreliminaries.SliceMeasureIntegration → ConverseTheoremPreliminaries.UnfoldingNonnegative → ConverseTheoremPreliminaries.UnfoldingIntegrable → PoincareParseval.St_one → PoincareParseval.St_cut → PoincareParseval.UnipotentQuotientFiniteMeasure → PoincareParseval.St_par → PoincareParseval.St_prj → PoincareParseval.AdaptedWeightedL2Inequality := by
  intro B hμ hcu hs hL hN hone hcut hn hpar hprj k _ _ _ m hm D ι _ A₀ A ω₀ ω hD a0 a1 w0 w1 H
  obtain ⟨Ω₀, o0, s0⟩ := a0.cn
  choose Ω o1 s1 using fun i => (a1 i).cn
  have hΩ : IsCompact (Ω₀ ∪ ⋃ i, Ω i) := o0.union (isCompact_iUnion o1)
  obtain ⟨W, cW, hW⟩ := exists_compact_mem_nhds (1 : G k m)
  obtain ⟨t, ht, -, h1⟩ := hone k m D.u₂ _ ((hΩ.prod cW).image (f := fun p : G k m × G k m => p.1 * p.2⁻¹) (by fun_prop))
  obtain ⟨L₀, t0⟩ := ot B hcut hn hD hΩ hW ht h1 a0 fun g hg => by
    obtain ⟨y, hy, h⟩ := s0 g hg; exact ⟨y, hy, Or.inl h⟩
  choose L t1 using fun i => ot B hcut hn hD hΩ hW ht h1 (a1 i) fun g hg => by
    obtain ⟨y, hy, h⟩ := s1 i g hg; exact ⟨y, hy, Or.inr (Set.mem_iUnion.2 ⟨i, h⟩)⟩
  obtain ⟨c, r, c0, c1, hc⟩ := idx (m := m) B hμ D.u₂ ht
  rw [← ENNReal.mul_le_mul_iff_right c0 c1, Finset.mul_sum, cut_idx B hc a0 w0, Finset.sum_congr rfl fun i _ => cut_idx B hc (a1 i) (w1 i), ← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  rw [t0.nrm B hs hL hm w0, Finset.sum_congr rfl fun i _ => (t1 i).nrm B hs hL hm (w1 i)]
  obtain ⟨e, he, hp⟩ := hpar k m hm
  have hb : ∀ n j, GodementJacquet.IsBoundedAutomorphicScalarFixed (e n j) := fun n j => by
    rcases he n j with h | h
    · rw [h]; exact ⟨continuous_const, ⟨0, fun g => by simp⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩
    · exact auxiliary_property_of_function h
  have cu : 2 ≤ m → IsCuspidalFunction₂ (sumOverUnipotentCosets (unipotentSaturationCutoff D.u₂ t A₀)) := fun h2 => hcu k m D.u₀ D.δ D.ϖ _ hD.2.2.2.1 hD.2.2.2.2.1 t0.continuous_poincareSum (unipotentSum_invariant B t0.inv) fun u x g hx => by
    simp only [sumOverUnipotentCosets, ← mul_assoc, (hcut k m D A₀ t hD ht a0).2.2.2.1 h2 u x _ hx, tsum_mul_left]
  refine lintegral_norm_le_of_coeff_le (c₀ := fun n j x => ‖∫ g, E m (sumOverUnipotentCosets (unipotentSaturationCutoff D.u₂ t A₀)) g x * e n j g ∂mu0 k m‖ₑ ^ 2) (c := fun i n j x => ‖∫ g, E m (sumOverUnipotentCosets (unipotentSaturationCutoff D.u₂ t (A i))) g x * e n j g ∂mu0 k m‖ₑ ^ 2)
    (fun n j => (t0.continuous_unfolded_integral B hs hm (hb n j)).measurable.enorm.pow_const 2) (fun i n j => ((t1 i).continuous_unfolded_integral B hs hm (hb n j)).measurable.enorm.pow_const 2) w0 w1
    (fun x => (hp _ (t0.bz B hm x)).2 (t0.cu B hm cu x)) (fun i n x => (hp _ ((t1 i).bz B hm x)).1 n) fun n j => ?_
  rcases he n j with h | h
  · simp [h]
  obtain ⟨φ, h2, h3, h4⟩ := hprj k m hm D.u₁ D.t D.ξ _ hD.2.2.2.2.2 h
  simp only [fun x => h4 _ (t0.bz B hm x) (IwX_E_sumN_of_IwX B (hcut k m D A₀ t hD ht a0).2.2.2.2.1 x),
    fun i x => h4 _ ((t1 i).bz B hm x) (IwX_E_sumN_of_IwX B (hcut k m D (A i) t hD ht (a1 i)).2.2.2.2.1 x)]
  rcases h2 with h2 | h2
  · simp [h2]
  exact H t φ _ _ ht h2 h3 (t0.den B hs hN hm (auxiliary_property_of_function h2)) fun i => (t1 i).den B hs hN hm (auxiliary_property_of_function h2)

end GeneralLinearForms.Proofs₂.ParsevalPoincareSeries
