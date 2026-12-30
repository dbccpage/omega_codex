import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Assembly.FirstVariable

namespace AbsoluteGrothendieck.DiscClassDeformation.Top
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation
noncomputable section

theorem sum_mem_HH {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)
    (O : Subring (PS m CC)) {ι : Type} (S : Finset ι) (φ : ι → Fin R → LeafSeriesFractionField m CC)
    (hφ : ∀ x ∈ S, φ x ∈ L.KernelPreservingRows (O : Set (PS m CC))) : ∑ x ∈ S, φ x ∈ L.KernelPreservingRows (O : Set (PS m CC)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp, fun z _ _ => ⟨0, O.zero_mem, by simp⟩⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hφ a (Finset.mem_insert_self _ _)
    have h2 := ih fun x hx => hφ x (Finset.mem_insert_of_mem hx)
    refine ⟨L.W1.add_mem h1.1 h2.1, fun z hz hd => ?_⟩
    obtain ⟨g1, a1, b1⟩ := h1.2 z hz hd
    obtain ⟨g2, a2, b2⟩ := h2.2 z hz hd
    refine ⟨g1 + g2, O.add_mem a1 a2, ?_⟩
    rw [map_add, ← b1, ← b2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [Pi.add_apply, add_mul]

theorem planeAssembly_holds (p : ℕ) [Fact p.Prime] : BaseExtensionLemmaOfParts p := by
  intro hB hSt hCh hSpl hTh hTr hIso hCls M CC _ _ _ _ io β b cnt L L0 μ r hL hL0 hb h1 h2 hT hμ hr
  classical
  have := charZero_of_padicComplex_ringHom io
  subst hL hL0
  obtain ⟨s1, -, ⟨Γ, l, sp⟩, q, v, γ, s3⟩ := exists_horizontalCoordinates_split_generators hSt hCh hSpl hTh M CC io 1 β _ r μ hT
    (fun j => by fin_cases j; simp) (h2 CC io β hT).1 hμ hr
  have hC := good_cond hμ hr
  have hT0 : M.Tan io ![β 0] ![1] := ⟨hT.1, rfl, fun i => by fin_cases i; exact hT.2.2 0⟩
  have hg0 : Gen ![β 0] ![r 0] := fun i => by fin_cases i; exact hr.1 0
  have t1 := hSt M CC io 0 _ _ ![r 0] hT0 (fun j => j.elim0) hg0
  have hC0 : Cond (M.lf io ![β 0] ![1]) μ ![r 0] := ⟨hμ, hC.2.1, fun i => i.elim0⟩
  obtain ⟨⟨v0, t3⟩, t4⟩ := hTr CC CC 1 0 _ _ _ (M.lf io β ![1, -(b : ℤ)]) (M.lf io ![β 0] ![1]) r ![r 0] μ
    (RingHom.id CC) (killSecondVar (CC := CC)).toRingHom s1 t1 hC hC0 rfl (fun _ => rfl) (fun _ => rfl)
    (MvPowerSeries.killCompl_X (e := firstVarEmbedding) 0) (fun c => MvPowerSeries.killCompl_C c) (restrictFirst_euler _)
    (fun g K hg => HLe_restrictFirst (hr.1 0).1.le hg) (fun i j => onL_eq_restrictFirst_onL io β _) (fun i => onL_eq_restrictFirst_onL io β _)
    (fun k i => onL_eq_restrictFirst_onL io β _) q v γ s3
  have hr0 := good_of_generators hTh t1 hC0 t3
  obtain ⟨hh, U, hD⟩ := id s1
  have bs := hB CC _ _ _ _ _ r hh U hD
  have hd := bs.2.2.2.1
  have cm : ∀ x, (M.lf io ![β 0] ![1]).mul μ x =
      Module.finrank (LeafSeriesFractionField 1 CC) ((M.lf io β ![1, -(b : ℤ)]).GrowthClassSpan r μ x) - 1 := fun x => by
    unfold LeafModule₂.mul
    rw [(hCls M CC io _ _ _ μ rfl h1 hT0 hμ ⟨_, hr0⟩).2.1 _ _ x (Classical.epsilon_spec ⟨_, hr0⟩) hr0]
    exact congrArg (· - 1) (t4 x)
  have th := (hTh CC _ _ _ _ _ r μ s1 hC).2 q v γ s3
  refine ⟨hr0, fun x => ⟨?_, baseSpace_le_classSpace hTh s1 hC s3 x, th.2.2.2.1 x, fun x' hx => Wc_eq_of_near hTh s1 hC s3 hx⟩,
    fun y hy x ψ => (hIso CC _ _ _ _ _ r μ s1 hC y (fun i => by fin_cases i; exact hy) x).1 ψ, fun XX hX => ?_⟩
  · have h3 : Module.finrank (LeafSeriesFractionField 1 CC) (M.lf io β ![1, -(b : ℤ)]).W0 = 1 := finrank_span_singleton hd
    have h4 := Submodule.finrank_mono (baseSpace_le_classSpace hTh s1 hC s3 x)
    rw [cm]
    omega
  have hX' : ∀ x, 0 < Module.finrank (LeafSeriesFractionField 1 CC) ((M.lf io β ![1, -(b : ℤ)]).GrowthClassSpan r μ x) - 1 →
      ∃ x0 ∈ XX, Near (β 0) μ x0 x := fun x hx => hX.2.2 x (by rwa [cm])
  refine ⟨(sup_classSpace_representatives_eq hB hTh s1 hC s3 XX hX').1, l + 1, fun ψ hψ => ?_⟩
  obtain ⟨φ, p1, p2⟩ := sp ψ hψ.1 0 (bs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ψ hψ)
  have ha := hD.rg.add
  let O := OpenSubgroupModule.CoboundaryClassNorm.holomorphicSubringOfExpAdd β r (fun i => (hr.1 i).1.le) (fun y z => (OpenSubgroupModule.GaussPointLeaf.expSeries_add y z).symm) ha
  have hO : (O : Set (PS 1 CC)) = HolomorphicFunctions β r := Set.ext fun _ => OpenSubgroupModule.CoboundaryClassNorm.mem_holomorphic_ring_iff_mem_Hl _ _ _ _
  have hs : sK 1 CC ≠ 0 := OpenSubgroupModule.CoboundaryClassNorm.fractionCoord_ne_zero
  have hH : ∀ c ∈ Γ, sK 1 CC ^ (l + 1) • φ c ∈ (M.lf io β ![1, -(b : ℤ)]).KernelPreservingRows (HolomorphicFunctions β r) := fun c hc => by
    refine bs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (Submodule.smul_mem _ _ (p1 c hc).1.1) fun i j => ?_
    obtain ⟨y, y1, y2⟩ := (p1 c hc).2 i j
    refine ⟨y, y1, ?_⟩
    have e : mn (M.lf io β ![1, -(b : ℤ)]) (sK 1 CC ^ (l + 1) • φ c) i j =
        sK 1 CC ^ (l + 1) * mn (M.lf io β ![1, -(b : ℤ)]) (φ c) i j := by
      simp only [mn, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, y2, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hs]
    congr 2
    push_cast
    ring
  refine ⟨fun x => ∑ c ∈ Γ.filter (fun c => Near (β 0) μ x c), sK 1 CC ^ (l + 1) • φ c, fun x _ => ⟨?_, ?_⟩, ?_⟩
  · refine Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ ?_
    rw [Wc_eq_of_near hTh s1 hC s3 (Finset.mem_filter.1 hc).2]
    exact Submodule.subset_span (p1 c (Finset.mem_filter.1 hc).1).1
  · rw [← hO]
    exact sum_mem_HH _ O _ _ fun c hc => hO ▸ hH c (Finset.mem_filter.1 hc).1
  · have e : sK 1 CC ^ (l + 1) • ψ - ∑ x ∈ XX, ∑ c ∈ Γ.filter (fun c => Near (β 0) μ x c), sK 1 CC ^ (l + 1) • φ c =
        sK 1 CC ^ (l + 1) • ((ψ - ∑ c ∈ Γ, φ c) +
          ∑ c ∈ Γ, (φ c - ∑ x ∈ XX, if Near (β 0) μ x c then φ c else 0)) := by
      simp only [Finset.sum_filter, Finset.sum_sub_distrib, sub_add_sub_cancel, smul_sub, Finset.smul_sum,
        smul_ite, smul_zero]
      rw [Finset.sum_comm]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ p2 (Submodule.sum_mem _ fun c hc => ?_))
    by_cases h0 : ∃ x0 ∈ XX, Near (β 0) μ x0 c
    · obtain ⟨x0, a1, a2⟩ := h0
      rw [Finset.sum_eq_single_of_mem x0 a1 fun x hx hne => if_neg fun hn : Near (β 0) μ x c => hne
        (hX.2.1 x hx x0 a1 (near_trans_of_additive₂ (ha 0) hn (near_symm_of_additive₂ (ha 0) a2))), if_pos a2, sub_self]
      exact Submodule.zero_mem _
    · rw [Finset.sum_eq_zero fun x hx => if_neg fun hn : Near (β 0) μ x c => h0 ⟨x, hx, hn⟩, sub_zero,
        ← le_W0 _ hd _ (baseSpace_le_classSpace hTh s1 hC s3 c) (by by_contra hne; exact h0 (hX' c (Nat.pos_of_ne_zero hne)))]
      exact Submodule.subset_span (p1 c hc).1

end
end AbsoluteGrothendieck.DiscClassDeformation.Top
