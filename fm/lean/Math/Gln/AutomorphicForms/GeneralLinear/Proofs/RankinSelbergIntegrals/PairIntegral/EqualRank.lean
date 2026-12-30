import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.EqualRankCore

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairIntegralEqualRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.L_c69

theorem prepared_of_norm_modulus_le {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {X : Dat k k} (hXι : X.ι = RingHom.id _) {η : (Ad k)ˣ →* ℂ}
    {S : Finset (Pl k)} {A : Sys k} {M M' : (Ad k)ˣ} {φ : AdelicBoundedContinuous k n} (h : IsPreparedCuspForm X η S A M φ) (hM' : IsModulus₂ S M')
    (hle : ∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) : IsPreparedCuspForm X η S A M' φ := by
  refine ⟨h.ch, h.mem, h.sm, hM', ?_⟩
  have := h.lev
  simp only [unitsMap_eq_id X.toExt hXι, MonoidHom.id_apply] at this ⊢
  exact lev_mono this hle

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → AdelicAnalysis.St_char → AdelicAnalysis.TrivialExtensionDatumExists → ReductionTheory.St_mat →
    MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientColumnMeanZero → MirabolicExpansion.CoefficientSatakeParameters → MirabolicExpansion.ProductOfCoefficientTowers → MirabolicExpansion.St_half → MirabolicExpansion.TowerCharacterTwist → MirabolicExpansion.St_base → ExistsPreparedData → RankinSelbergAuxiliaryStatement →
    TestVectorFamilyEqualRank → St_con1 → St_end → PairIntegrandLocalFactors → PairPeriodUnramifiedCharacter → St_tri → AdelicAnalysis.AllIdeleLogNormProperties → St_I1 := by
  intro hq1 hadl hbas hcmp hpsi hdif hchar hdat hmat hco1 _ hco3 _ htowP hhalf htowM hbase hprep hfit hfamA hcon1 hend hLocP
    hperP htri _ k _ _
  have := hadl k
  obtain ⟨X, hXι, hXc, _⟩ := hdat k
  obtain ⟨D, hD⟩ := hdif k
  have hfin : {v : Pl k | ‖pv v D.val‖ ≠ 1}.Finite := by
    refine (Filter.eventually_cofinite.1 ((hbas k).ae D.val)).subset fun v hv hle => hv (le_antisymm hle ?_)
    have h1 := hD.2.1 v
    have h2 : ‖pv v D.val‖ * ‖pv v (D⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    nlinarith [norm_nonneg (pv v D.val)]
  refine ⟨hfin.toFinset, fun f g S₁ a b hn hpa hpb => ?_⟩
  obtain ⟨n', pos', φg, cg⟩ := g
  change n' = f.n at hn
  subst hn
  obtain ⟨⟨t, ht1, htB⟩, _⟩ := hbase k f.n 1 D (S₁ : Set (Pl k)) one_ne_zero hD
  have hB : ∀ S : Finset (Pl k), S₁ ⊆ S → S ∩ hfin.toFinset ⊆ S₁ → Base 1 D (S : Set (Pl k)) t := by
    intro S hS hS0
    refine htB S (by exact_mod_cast hS) fun v hv hv1 => ?_
    rw [map_one, map_one, norm_one]
    by_contra hne
    exact hv1 (hS0 (Finset.mem_inter.2 ⟨hv, hfin.mem_toFinset.2 hne⟩))
  have hB1 := hB S₁ subset_rfl Finset.inter_subset_left
  obtain ⟨η, Mf, φ, hPf, hWf, haf⟩ := hprep k k X f S₁ a 1 D t one_ne_zero hD (parUp_self hpa) (by rw [placesOver_self₂]; exact hB1)
  obtain ⟨η', Mg, φ', hPg, hWg, hbg⟩ := hprep k k X ⟨f.n, pos', φg, cg⟩ S₁ b (-1) D t (neg_ne_zero.2 one_ne_zero) hD
    (parUp_self hpb) (by rw [placesOver_self₂]; exact base_neg hB1)
  rw [placesOver_self₂] at haf hbg
  have hmd := isModulus_mul hPf.md hPg.md
  refine core hq1 hbas hcmp hpsi hchar hmat hco1 hco3 htowP hhalf htowM hfit hfamA hcon1 hend hLocP hperP htri X hXι hXc D hD
    hfin.toFinset S₁ f.pos a b t ht1 hB η η' (Mf * Mg) φ φ' (prepared_of_norm_modulus_le hXι hPf hmd fun v => ?_) (prepared_of_norm_modulus_le hXι hPg hmd fun v => ?_)
    hWf hWg haf hbg
  · rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hPg.md.2.1 v)
  · rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hPf.md.2.1 v)

end GeneralLinearForms.Proofs₂.PairIntegralEqualRank
