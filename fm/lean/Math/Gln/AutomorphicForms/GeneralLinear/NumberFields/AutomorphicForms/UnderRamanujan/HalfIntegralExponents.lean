import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.RationalAutomorphy

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.UnderRamanujan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.TemperedEverywhere_ends
variable [RamH]

open GeneralLinearForms.Proofs₂.ExactTransfers_c16_a Polynomial in
theorem primeInduction (hW : AllWeakTransfers) : PrimeInduction := fun k K _ _ _ _ _ _ N S₀ S' _ _ a b c d e f γ hp => by
  have adl := s_Ra_adelesLocallyCompact
  have up := numberFieldPlaces_aux_holds
  have := adl k
  have hO := places_over_level_properties.2.2.1 k K N S₀ S' ⟨a, b, d⟩ ⟨a, c, e⟩
  have hγ := S'.eventually_cofinite_notMem.mono hp
  obtain ⟨Y, hY⟩ := (hW k K).1 f S' γ hp
  obtain ⟨yU, -, yF⟩ := s_ExactTransfers_St_c1F k K f Y ⟨γ, hγ, hY⟩
  obtain ⟨S, -, -, sS, -⟩ := s_ExactTransfers_St_fin k Y (WhittakerExponentBound.ind K γ) yU hY
  refine ⟨S, fun v hv => ?_⟩
  have h : ∀ w : Pl K, w.under (𝓞 k) = v → w ∉ S' := fun w hw' h => hv (hw' ▸ (hO w).1 h)
  refine sS v _ (yF v γ fun w hw => ⟨Proofs₂.WeakLiftsWithoutProducts.e1 k K N S' ⟨a, c, e⟩ w (h w hw), hp w (h w hw)⟩) fun z hz => ?_
  obtain ⟨T, hT, -, -, e⟩ := s_GodementJacquet_St_fib k K v
  have hz' : z ∈ GodementJacquet.ind k γ v := hz
  rw [e γ] at hz'
  obtain ⟨w, hw, hz'⟩ := Multiset.mem_sum.1 hz'
  obtain ⟨y, hy, hz'⟩ := Multiset.mem_bind.1 hz'
  have hv := (hT w).1 hw
  rw [← hv, ← ht_pow up w z, (mem_nthRoots ((up k K).2.2 w).1).1 hz']
  simp [ht, unr K f w _ (hp w (h w hv)) y hy]

theorem halfIntegral_exponents_rat (h0 : LiftsAndProducts) (hw : WPr ℚ) (hW : AllWeakTransfers) (bc : AdelicTransferComparison.AllThreeTransfers) : HalfIntegralAtInfinity ℚ := by
  have hA := primeInduction hW
  have hL : PrimeBaseChange := fun k K _ _ _ _ _ _ N S S' _ _ a b c d e f α hα => (((bc k).2 K).2 f).imp fun Y hY w hw' =>
    hY w _ (hα _ fun h => hw' ((places_over_level_properties.2.2.1 k K N S S' ⟨a, b, d⟩ ⟨a, c, e⟩ w).2 h))
  have cS := s_WhittakerExponentBound_St_cS
  have hS := s_AdditiveExponents_weakProductExponentsAdd
  have mx := s_ExactTransfers_St_max
  have inU := s_ExactTransfers_St_inU
  have hl := exact_transfers_aux_one
  have hlR := s_ExactTransfers_St_hlR
  have aS := s_ExactTransfers_St_addS
  have tF := real_parameters_of_lifts_and_base_change
  obtain ⟨E, _, _, al, _, _, h2, h3⟩ := real_quadratic_extension_exists ℚ (by simp)
  obtain ⟨hi, hli⟩ := hW ℚ E
  intro f hf τ
  have hE : Eigen f := hf.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
  obtain ⟨g, -, hs, -, hg, mg⟩ := mx ℚ f hE
  obtain ⟨l, hl'⟩ := hg τ
  refine ⟨g, l, hs, hl', fun z hz => ?_⟩
  have ha : ∀ v, ∃ a, (∃ a, Sat v f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1) → Sat v f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1 := fun v => by
    by_cases h : ∃ a, Sat v f.φ a ∧ ∀ z ∈ a, ‖z‖ = 1
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using ha
  have h4 := hf.mono ha
  obtain ⟨L, l1, l2⟩ := (hl ℚ).2.2.2.1 g a (h4.mono fun v h => (mg f (hs.mono fun u ⟨b, p, r⟩ => ⟨b, r, p⟩)).1 v _ h.1)
  have e : l = L τ := l2 τ l hl'
  obtain ⟨L', ⟨Y, y1, y2⟩, l3⟩ := hlR ℚ E hli a L l1
  have h5 : ∀ᶠ w : Pl E in cofinite, Sat (w.under (𝓞 ℚ)) f.φ (a (w.under (𝓞 ℚ))) ∧ ∀ z ∈ a (w.under (𝓞 ℚ)), ‖z‖ = 1 := by
    have hf : {v | ¬ (Sat v f.φ (a v) ∧ ∀ z ∈ a v, ‖z‖ = 1)}.Finite := h4
    obtain ⟨N, S₁, S₂, h1, -, o, -⟩ := sets cS ℚ E hf.toFinset ∅
    exact S₂.eventually_cofinite_notMem.mono fun w hw => not_not.1 fun h => hw ((o w).2 (h1 (hf.mem_toFinset.2 h)))
  have hU : Y.Unitary := by
    have := (numberFieldPlaces_residueCard_holds E).2.1
    obtain ⟨w, h, y⟩ := (h5.and y1).exists
    refine unitary y fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_pow, h.2 u hu, one_pow]
  obtain ⟨b, b1, b2⟩ := y2 (ComplexEmbedding.lift E τ)
  rw [l3 hw (aS ℚ (hS ℚ)) hi, ComplexEmbedding.lift_comp_algebraMap, ← e] at b2
  obtain ⟨i, -, hi'⟩ := Multiset.mem_sum.1 (b2 ▸ hz)
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hi'
  rw [hU i, ofReal_zero, add_zero]
  obtain ⟨g₁, l₁, c1, c2, c3⟩ := tF h0 hA hL E h3 (Y.f i) ((h5.and y1).mono fun w ⟨h, c, d1, d2⟩ => ⟨c i, d1 i, fun x hx => by
    have : x ∈ res E a w := d2 ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map.2 ⟨x, hx, by simp [hU i]⟩⟩
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 this
    rw [norm_pow, h.2 u hu, one_pow]⟩) (ComplexEmbedding.lift E τ)
  exact c3 y (inU E _ g₁ _ _ _ c1 (b1 i) c2 ▸ hy)

end GeneralLinearForms.UnderRamanujan
