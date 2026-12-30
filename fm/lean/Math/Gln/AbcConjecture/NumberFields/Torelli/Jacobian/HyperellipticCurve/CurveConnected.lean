import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.ChartUnramified
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.ChartBranch

noncomputable section

namespace AbcNumberFields.Torelli.Abel.CurveConnected

open Complex Set Filter Topology OnePoint AbcNumberFields.Torelli.Abel.Sector AbcNumberFields.Torelli.Abel.OddHyperelliptic
  AbcNumberFields.Torelli.Abel.ChartAway AbcNumberFields.Torelli.Abel.ChartBranch

variable {g : ℕ}

theorem not_eventually_branchX_eq {r : ℂ} (hr : r ^ (2 * g + 1) = 1) :
    ¬ ∀ᶠ z in 𝓝 (0 : ℂ), branchX g r z = branchX g r 0 := by
  intro h
  have h' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z hz hz0
    have e1 := branchX_pow hr z
    rw [hz, branchX_pow hr 0] at e1
    have : z ^ 2 = 0 := by linear_combination -e1
    exact hz0 (pow_eq_zero_iff (by norm_num) |>.mp this)
  exact h'.exists.elim fun _ h => h

theorem nhds_le_map_coordX (p : affine g) : 𝓝 p.1.1 ≤ map coordX (𝓝 (p : Points g)) := by
  by_cases hy : p.1.2 = 0
  · have hr : p.1.1 ^ (2 * g + 1) = 1 := by
      have := eq_of_coord p
      rw [hy] at this
      linear_combination -this
    set e := chartBranch g p.1.1 hr
    have hr0 := ne_zero_of_pow_eq_one hr
    have hP : (p : Points g) ∈ e.source := by
      refine ⟨coe_ne_infty _, ?_, ?_⟩
      · rw [coordY_coe, hy]; norm_num
      · rw [coordX_coe, div_self hr0]
        exact ⟨one_mem_slitPlane, by simpa using div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * g + 1)⟩
    have hcongr : coordX =ᶠ[𝓝 (p : Points g)] fun Q => branchX g p.1.1 (e Q) := by
      filter_upwards [e.open_source.mem_nhds hP] with Q hQ
      conv_lhs => rw [← e.left_inv hQ]
      rfl
    have han : AnalyticAt ℂ (branchX g p.1.1) 0 :=
      analyticAt_coordX_symm hr (by rw [chartBranch_target]; simp)
    have he0 : e (p : Points g) = 0 := by
      show coordY (p : Points g) = 0
      rw [coordY_coe, hy]
    have hx0 : branchX g p.1.1 0 = p.1.1 := by simp [branchX]
    rw [map_congr hcongr, show (fun Q => branchX g p.1.1 (e Q)) = branchX g p.1.1 ∘ e from rfl,
      ← Filter.map_map, e.map_nhds_eq hP, he0]
    rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
    · exact absurd h (not_eventually_branchX_eq hr)
    · rwa [hx0] at h
  · set e := chartAway g p.1.2 hy
    have hP := mem_source_self hy p rfl
    have h := e.map_nhds_eq hP
    exact h.symm.le.trans (le_of_eq rfl)

theorem eq_empty_of_isClopen {V : Set (Points g)} (hV : IsClopen V)
    (hsub : ∀ P ∈ V, P ≠ ∞ ∧ ‖coordX P‖ ≤ 4) : V = ∅ := by
  set W : Set (affine g) := (↑) ⁻¹' V
  have hWc : IsClosed W := hV.isClosed.preimage continuous_coe
  have hWsub : W ⊆ {p : affine g | ‖p.1.1‖ ≤ 4} := fun p hp => by
    simpa [coordX_coe] using (hsub _ hp).2
  have hWcpt : IsCompact W := (isCompact_norm_le 4).of_isClosed_subset hWc hWsub
  set K : Set ℂ := (fun p : affine g => p.1.1) '' W
  have hKc : IsClosed K := (hWcpt.image continuous_fst).isClosed
  have hKo : IsOpen K := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p, hp, rfl⟩
    have hmem : coordX '' V ∈ 𝓝 p.1.1 := nhds_le_map_coordX p (image_mem_map (hV.isOpen.mem_nhds hp))
    refine mem_of_superset hmem ?_
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨q, rfl⟩ := ne_infty_iff_exists.mp (hsub Q hQ).1
    exact ⟨q, hQ, rfl⟩
  have hK : K = ∅ := by
    rcases isClopen_iff.mp ⟨hKc, hKo⟩ with h | h
    · exact h
    · exfalso
      have h5 : (5 : ℂ) ∈ K := h ▸ mem_univ _
      obtain ⟨p, hp, hp5⟩ := h5
      have : ‖p.1.1‖ ≤ 4 := hWsub hp
      rw [show p.1.1 = 5 from hp5] at this
      norm_num at this
  ext P
  simp only [mem_empty_iff_false, iff_false]
  intro hP
  obtain ⟨p, rfl⟩ := ne_infty_iff_exists.mp (hsub P hP).1
  have : p.1.1 ∈ K := ⟨p, hP, rfl⟩
  rw [hK] at this
  exact this

theorem connectedSpace_of_isPreconnected {U : Set (Points g)} (hU : IsPreconnected U)
    (hsub : ∀ P : Points g, P = ∞ ∨ 4 < ‖coordX P‖ → P ∈ U) : ConnectedSpace (Points g) := by
  have hinf : (∞ : Points g) ∈ U := hsub ∞ (Or.inl rfl)
  have key : ∀ V : Set (Points g), IsClopen V → ∞ ∉ V → V = ∅ := by
    intro V hV hV0
    have hdisj : U ⊆ Vᶜ := hU.subset_isClopen hV.compl ⟨∞, hinf, hV0⟩
    refine eq_empty_of_isClopen hV fun P hP => ?_
    refine ⟨fun h => hV0 (h ▸ hP), ?_⟩
    by_contra hlt
    exact hdisj (hsub P (Or.inr (not_le.mp hlt))) hP
  refine connectedSpace_iff_clopen.mpr ⟨⟨∞⟩, fun s hs => ?_⟩
  by_cases h : (∞ : Points g) ∈ s
  · right
    have := key sᶜ hs.compl (fun h' => h' h)
    simpa using this
  · left
    exact key s hs h

end AbcNumberFields.Torelli.Abel.CurveConnected
