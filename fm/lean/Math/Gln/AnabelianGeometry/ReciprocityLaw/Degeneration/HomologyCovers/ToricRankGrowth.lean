import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.ToricRank
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.InertiaFrobenius
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingExists

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Filter Levels Roots Weights Weights.Filling

theorem Roots.exists_normal_filling {K : Type} [Field K] [NumberField K] {X : Extension K}
    (hX : X.IsHyperbolic) (R : OpenSubgroup X.E) : ∃ (Y : X.Level) (X' : Extension Y.L),
      Y.R.toSubgroup.Normal ∧ Y.R ≤ R ∧ Nonempty (Y.Filling X') ∧ X'.IsClosedSurface := by
  obtain ⟨g, n, hg, a, b, c, h, hc⟩ := hX.type
  simp only [IsSurfacePresentation, funext_iff] at h
  obtain ⟨Y, hY, -, hR⟩ := exists_normal_level
    ((R.isOpen.sdiff (Set.finite_range fun i => ((c i ^ 6 : X.Δ) : X.E)).isClosed).mem_nhds
      ⟨one_mem R, fun ⟨i, e⟩ => pow_six_ne_one (a := a) (b := b) (c := c) h hg i (Subtype.ext e)⟩)
  obtain ⟨X', ⟨F⟩⟩ := exists_filling hX Y
  refine ⟨Y, X', hY, fun x hx => (hR hx).1, ⟨F⟩, ?_⟩
  let U := Y.R.toSubgroup.subgroupOf X.Δ
  have hU : IsOpen (U : Set X.Δ) := Y.R.isOpen.preimage continuous_subtype_val
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  obtain ⟨g', m, a', b', y, hg', h', hy⟩ := exists_presentation (a := a) (b := b) (c := c) h hg hU
    fun i hi => (hR hi).2 ⟨i, rfl⟩
  have hcusp : cuspElements c U = {u | u.1.1 ∈ X.cuspidal} := by
    ext u
    refine ⟨fun ⟨i, d, hu⟩ => ⟨_, hc.ge ⟨i, d, rfl⟩, (coe_mem_cyc _ _).2 hu⟩, fun ⟨I, hI, hu⟩ => ?_⟩
    obtain ⟨i, d, rfl⟩ := hc.le hI
    exact ⟨i, d, (coe_mem_cyc _ _).1 hu⟩
  rw [hcusp] at hy
  obtain ⟨q, hq⟩ := exists_kill F y hy
  obtain ⟨z, hz⟩ := presentation_of_kill h' hq
  exact ⟨g', hg', _, _, z, hz, by simp [F.cuspGroups]⟩

theorem toricRankDrops_of (h : ClosedDualGraphs) : ToricRankDrops := by
  intro K _ _ X p hp Y₀ hX _
  obtain ⟨Y, X', hY, hle, ⟨F⟩, hX'⟩ := exists_normal_filling hX Y₀.R
  obtain ⟨N, hN⟩ := h _ X' hX'
  have hyp := hX'.isHyperbolic
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (N * (squares X'.Δ).relIndex X'.Δ) hp.out.one_lt
  have hS := isOpenIn_squares hyp
  have hS₁ := isOpenIn_homologyKernel hyp hS (pow_ne_zero j hp.out.ne_zero)
  obtain ⟨k, hk⟩ := exists_relIndex_homologyKernel hyp hS p j
  obtain ⟨Z, hZ⟩ := exists_geom_eq hS
  obtain ⟨Z₁, hZ₁⟩ := exists_geom_eq (isOpenIn_trans hS₁ hS)
  have hR : (pullback F Z).R ≤ Y₀.R := (preimage_le F Z).trans hle
  have hn := normal_pullback F Z hX hY fun α hα h => by
    rw [hZ, squares_eq]
    exact homologyKernel_le_comap hα h
  have hn₁ := normal_pullback F Z₁ hX hY fun α hα h => by
    rw [hZ₁, squares_eq]
    exact homologyKernel_le_comap hα (homologyKernel_le_comap hα h)
  refine ⟨pullback F Z, pullback F Z₁, k, hn, hn₁, fun x hx => ⟨hR hx.1, hx.2⟩, ?_,
    by rw [relIndex_pullback, hZ, hZ₁, hk], ?_, fun ℓ _ V₀ V V₁ ρ₀ ρ ρ₁ hρ₀ hρ hρ₁ => ?_⟩
  · rw [geom_pullback, geom_pullback, hZ, hZ₁]
    exact Subgroup.map_mono (Subgroup.comap_mono hS₁.le)
  · rw [geom_pullback, geom_pullback]
    rintro _ ⟨r, -, rfl⟩ hr
    exact ⟨r, show F.map r ∈ Z₁.geom from map_cuspidal F r hr ▸ one_mem _, rfl⟩
  filter_upwards [eventually_exists_frobenius Y <| hN.and <|
    (eventually_natCast_notMem hp.out.ne_zero).and <|
    (eventually_isTame (isOpenIn_geom Z) (hZ ▸ normal_squares) ℓ).and <|
    eventually_isTame (isOpenIn_geom Z₁) (hZ₁ ▸ normal_homologyKernel) ℓ] with u hu hW e he h0
  obtain ⟨w, r, d, ⟨hΓ, hpw, ht, ht₁⟩, hw, hr, hd, hrd⟩ := hu _ he
  obtain ⟨Γ, -, hE⟩ := hΓ ((fillingsInherit K X hX Y X' F).weights w ⟨u, hW, hw⟩)
  have rank := finrank_rootPart_pullback F hyp Γ hρ ht hr
  have rank₁ := finrank_rootPart_pullback F hyp Γ hρ₁ ht₁ hr
  rw [← rootPart_eq_of_proj hρ hd hrd, hZ] at rank
  rw [← rootPart_eq_of_proj hρ₁ hd hrd] at rank₁
  have hedge : Γ.edges ≠ 0 := fun h => h0 <| rootPart_eq_bot_of_le hρ₀ hρ hn hR <| by
    rw [← Submodule.finrank_eq_zero, rank, homs_eq_bot Γ F.cuspGroups h hS.le, finrank_bot]
  have lower := (Γ.cycles F.cuspGroups hedge ℓ ht.prime).trans rank.ge
  have upper := rank₁.trans_le
    (finrank_le_relIndex Γ hX' hpw ((Nat.mul_le_mul_right _ hE).trans_lt hj) hZ₁ ht₁)
  rw [hZ₁, hk] at upper
  zify at upper
  exact (sub_one_lt _).trans_le (upper.trans (le_mul_of_one_le_right (by positivity) (by omega)))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
