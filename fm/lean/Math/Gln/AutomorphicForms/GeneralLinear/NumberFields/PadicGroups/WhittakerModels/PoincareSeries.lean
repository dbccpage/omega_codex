import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.PoincareSeriesLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology Pointwise

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

open SingleTermPoincareSeries GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top in
theorem s_poincare {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] (v : Pl K) : St_poincare v := by
  intro n hn e S
  have A := adelicAnalysis_aux_three_holds K n
  have M := reduction_theory_aux_two K n
  have : Infinite (Pl K) := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨u₀, h0⟩ := exists_ne v
  obtain ⟨u₁, h1⟩ := Infinite.exists_notMem_finset {v, u₀}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
  obtain ⟨J, χ, Jc, Jo, Jm, Jcu⟩ := exists_type u₀ n
  have χ1 : χ 1 = 1 := by
    have a := Jm 1 J.one_mem
    exact (mul_left_cancel₀ (norm_ne_zero_iff.1 (a.1.trans_ne one_ne_zero)) ((mul_one _).trans (by simpa only [mul_one] using a.2.2 1 J.one_mem))).symm
  obtain ⟨b, b1, -, bc, bI⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : G K n))) isClosed_empty (Set.disjoint_empty _)
  obtain ⟨Ω, Ωc, hΩ⟩ := exists_compact bc.isCompact Jc
  let Y : Set (G K n) := BoundedEntriesSet₂ 2 ∪ finitePlaceEmbedding v '' S
  have Yc : IsCompact (nm '' Y) := ((M.cpt 2).union (S.finite_toSet.image _).isCompact).image continuous_normalise
  obtain ⟨t, t0, ht⟩ := discrete ((Ωc.mul Yc.inv).mul (Ωc.mul Yc.inv).inv) u₁
  let O₁ := (Pairs.congr u₁ n t).comap (gv u₁)
  have o₁ : (O₁ : Set (G K n)) ∈ 𝓝 1 := ((Pairs.isOpen_Kl t0).preimage (A.cont.2.2 u₁)).mem_nhds O₁.one_mem
  let O : Subgroup (G K n) := (Pairs.congr v n e.1).comap (gv v) ⊓ (O₁ ⊓ (J.comap (gv u₀) ⊓ ⨅ w, ⨅ _ : w ≠ u₀, (KO w n).comap (gv w)))
  have hO (h) : h ∈ O ↔ gv v h ∈ e.grp n ∧ h ∈ O₁ ∧ gv u₀ h ∈ J ∧ ∀ w ≠ u₀, gv w h ∈ KO w n := by
    simp only [O, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]; rfl
  let ξ (h : G K n) : ℂ := if h ∈ O then χ (gv u₀ h) else 0
  have ξm (h y) (hy : y ∈ O) : ξ (h * y) = χ (gv u₀ y) * ξ h := by
    simp only [ξ, O.mul_mem_cancel_right hy]
    split_ifs with a
    · rw [map_mul, (Jm _ ((hO h).1 a).2.2.1).2.2 _ ((hO y).1 hy).2.2.1, mul_comm]
    · exact (mul_zero _).symm
  have ξc : Continuous ξ := ((IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    have c : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 1) := by simpa only [inv_mul_cancel] using (continuous_const_mul g⁻¹).tendsto g
    filter_upwards [c o₁, c M.nhd, c (((Pairs.isOpen_Kl e.2.1).preimage (A.cont.2.2 v)).mem_nhds ((hO 1).1 O.one_mem).1),
      c ((Jo.preimage (A.cont.2.2 u₀)).mem_nhds (by rw [Set.mem_preimage, map_one]; exact ⟨J.one_mem, χ1⟩))] with x a1 a2 a3 a4
    have := ξm g _ ((hO _).2 ⟨a3, a1, a4.1, fun w _ => M.ko _ _ a2 w⟩)
    rwa [mul_inv_cancel_left, a4.2, one_mul] at this).continuous
  let B (h : G K n) : ℂ := b (jE (glInfiniteComponent (nm h))) * ξ (nm h)
  have Bc : Continuous B := ((continuous_ofReal.comp (b.continuous.comp (A.cont.2.1.comp A.cont.1))).mul ξc).comp continuous_normalise
  have Bs (h) (a : B h ≠ 0) : nm h ∈ O ∧ nm h ∈ Ω := by
    have o : nm h ∈ O := by_contra fun o => a (by simp only [B, ξ, ite_eq_right o, mul_zero])
    exact ⟨o, hΩ _ (subset_tsupport _ fun z => a (by simp only [B, z, ofReal_zero, zero_mul])) ((hO _).1 o).2.2.1 ((hO _).1 o).2.2.2⟩
  have Bm (u) (x : GLv u n) (d : ‖x.val.det‖ = 1) (o : finitePlaceEmbedding u x ∈ O) (h) : B (h * finitePlaceEmbedding u x) = χ (gv u₀ (finitePlaceEmbedding u x)) * B h := by
    simp only [B, map_mul, nm_jFin_of_norm_det_eq_one d, (A.jF u x).1, ξm _ _ o, map_one, mul_one]; ring
  have j₁ (u) (hu : u₁ ≠ u) (x : GLv u n) : finitePlaceEmbedding u x ∈ O₁ := Subgroup.mem_comap.2 ((A.jF u x).2.2 _ hu ▸ one_mem _)
  have n₁ (h) : nm h ∈ O₁ ↔ h ∈ O₁ := by simp only [O₁, Subgroup.mem_comap, gv_nm_eq_gv]
  obtain ⟨Fc, Fi, Fo⟩ := series rat Bc (S := {h | nm h ∈ Ω * (nm '' Y)⁻¹ ∧ h ∈ O₁}) (V := Y ∩ O₁) (inter_mem (mem_of_superset M.nhd Set.subset_union_left) o₁)
    (fun γ h a a' => ht γ (by simpa [normalise_rat] using Set.mul_mem_mul a'.1 (Set.inv_mem_inv.2 a.1)) ((O₁.mul_mem_cancel_right a.2).1 a'.2))
    (fun h y hy a => ⟨by simpa using Set.mul_mem_mul (Bs _ a).2 (Set.inv_mem_inv.2 (Set.mem_image_of_mem nm hy.1)),
      (O₁.mul_mem_cancel_right hy.2).1 ((n₁ _).1 ((hO _).1 (Bs _ a).1).2.1)⟩) rfl
  have y1 : (1 : G K n) ∈ Y ∩ O₁ := ⟨Or.inl (mem_of_mem_nhds M.nhd), O₁.one_mem⟩
  have B1 : B 1 = 1 := by simp [B, ξ, χ1, b1 (Set.mem_singleton _)]
  refine ⟨_, ⟨Fc, ⟨1, fun g => ?_⟩, fun γ g _ => Fi γ g, fun x g => tsum_congr fun γ => ?_⟩, Jcu _ Fc (fun γ g _ => Fi γ g) fun x hx g => ?_, ?_, fun h => ⟨fun κ hκ => tsum_congr fun γ => ?_, fun g hg ng => ?_⟩⟩
  · obtain ⟨γ, -, a⟩ := Fo g
    rw [← mul_one g, a 1 y1, norm_mul, norm_real, Real.norm_of_nonneg (bI _).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (bI _).2).trans ?_
    simp only [ξ]
    split_ifs with o
    · exact (Jm _ ((hO _).1 o).2.2.1).1.le
    · simp
  · simp only [B, map_mul, show nm (blockScalarDiagonal n (zr K x)) = 1 from normalise_central hn x, map_one, one_mul]
  · rw [← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    rw [← mul_assoc, Bm u₀ x (Jm x hx).2.1 ((hO _).2 ⟨?_, j₁ _ h1.2 x, ?_, fun w hw => ?_⟩), (A.jF u₀ x).2.1]
    · rw [(A.jF u₀ x).2.2 v h0.symm]; exact (Pairs.congr v n e.1).one_mem
    · rwa [(A.jF u₀ x).2.1]
    · rw [(A.jF u₀ x).2.2 w hw]; exact one_mem _
  · obtain ⟨γ, a, a'⟩ := Fo 1
    have := a' 1 y1
    rw [a ⟨by simpa using Set.mul_mem_mul (Bs 1 (B1.trans_ne one_ne_zero)).2 (Set.inv_mem_inv.2 (Set.mem_image_of_mem nm y1.1)), O₁.one_mem⟩] at this
    simpa only [mul_one, map_one, B1] using this
  · rw [← mul_assoc, Bm v κ (Pairs.mem_integralGL_iff_norm_det_eq_one.1 hκ.1).2 ((hO _).2 ⟨?_, j₁ _ h1.1 κ, ?_, fun w hw => ?_⟩), (A.jF v κ).2.2 u₀ h0, χ1, one_mul]
    · rwa [(A.jF v κ).2.1]
    · rw [(A.jF v κ).2.2 u₀ h0]; exact one_mem _
    · by_cases a : w = v
      · subst a; rw [(A.jF w κ).2.1]; exact hκ.1
      · rw [(A.jF v κ).2.2 w a]; exact one_mem _
  · obtain ⟨γ, -, a⟩ := Fo h
    have a1 := a 1 y1
    simp only [mul_one] at a1
    rw [a _ ⟨Or.inr ⟨g, hg, rfl⟩, j₁ _ h1.1 g⟩, a1]
    refine by_contra fun z => ng ?_
    have k1 := ((hO _).1 (Bs _ (left_ne_zero_of_mul z)).1).1
    have k2 := ((hO _).1 (Bs _ (right_ne_zero_of_mul z)).1).1
    rw [gv_nm_eq_gv] at k1 k2
    rw [map_mul, (A.jF v g).2.1] at k2
    exact ((Pairs.congr v n e.1).mul_mem_cancel_left k1).1 k2

end GeneralLinearForms.LocalBijection
