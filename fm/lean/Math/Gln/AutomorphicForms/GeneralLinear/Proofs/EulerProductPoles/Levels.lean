import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders

noncomputable section
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical NNReal ENNReal

namespace GeneralLinearForms.Proofs₂.EulerProductLevels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.EulerProductPoles

theorem main : NumberFieldPlaces.St_q1 → ClosedFamilyHeightsConstant → St_lev := by
  intro hq1 hhts Θ F _ _ S C api c
  obtain ⟨h, hh⟩ := hhts Θ F S C api c
  have hq : ∀ v : Pl F, 2 ≤ q v := (hq1 F).1
  have hlogq : ∀ v : Pl F, 0 < Real.log (q v) := fun v => Real.log_pos (by linarith [hq v])
  have hcusp := C.cusp c
  obtain ⟨n, hn, hcard⟩ := api.card S _ hcusp
  have := (hq1 F).2.1
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset S
  have hne : C.sys c v₀ ≠ 0 := by
    intro h0
    have := hcard v₀ hv₀
    rw [h0] at this
    simp at this
    omega
  obtain ⟨z₁, hz₁⟩ := Multiset.exists_mem_of_ne_zero hne
  have hz₁h : Real.log ‖z₁‖ / Real.log (q v₀) ∈ h := by
    rw [← hh v₀ hv₀]; exact Multiset.mem_map_of_mem _ hz₁
  have hhne : h.toFinset.Nonempty := ⟨_, Multiset.mem_toFinset.2 hz₁h⟩
  set l := h.toFinset.max' hhne with hldef
  have hlmem : l ∈ h := Multiset.mem_toFinset.1 (Finset.max'_mem _ _)
  have hle : ∀ x ∈ h, x ≤ l := fun x hx => Finset.le_max' _ x (Multiset.mem_toFinset.2 hx)
  have hnorm : ∀ v ∉ S, ∀ z ∈ C.sys c v,
      ‖z‖ = q v ^ (Real.log ‖z‖ / Real.log (q v)) ∧ Real.log ‖z‖ / Real.log (q v) ∈ h := by
    intro v hv z hz
    have hz0 : z ≠ 0 := (api.nrm S _ hcusp v hv).2 z hz
    refine ⟨?_, ?_⟩
    · rw [Real.rpow_def_of_pos (by linarith [hq v]), mul_div_cancel₀ _ (hlogq v).ne',
        Real.exp_log (norm_pos_iff.2 hz0)]
    · rw [← hh v hv]; exact Multiset.mem_map_of_mem _ hz
  have hl0 : l ∈ (C.sys c v₀).map (fun z => Real.log ‖z‖ / Real.log (q v₀)) := by
    rw [hh v₀ hv₀]; exact hlmem
  obtain ⟨z₀, hz₀, hz₀l⟩ := Multiset.mem_map.1 hl0
  have glHeight_nonneg : 0 ≤ l := by
    have hu := (api.uni S _ hcusp v₀ hv₀).1
    have hin : z₀⁻¹ ∈ (C.sys c v₀).map conj := by
      rw [← hu]; exact Multiset.mem_map_of_mem _ hz₀
    obtain ⟨w, hw, hwc⟩ := Multiset.mem_map.1 hin
    have hwn : ‖w‖ = ‖z₀‖⁻¹ := by
      rw [← norm_inv, ← hwc, Complex.norm_conj]
    have := hle _ (hnorm v₀ hv₀ w hw).2
    rw [hwn, Real.log_inv, neg_div, hz₀l] at this
    linarith
  have hl_half : l < 1 / 2 := by
    have hu2 := (api.uni S _ hcusp v₀ hv₀).2 z₀ hz₀
    have hz0 : z₀ ≠ 0 := (api.nrm S _ hcusp v₀ hv₀).2 z₀ hz₀
    have := Real.log_lt_log (by positivity) hu2
    rw [Real.log_pow] at this
    rw [← hz₀l, div_lt_iff₀ (hlogq v₀)]
    push_cast at this
    linarith
  set G := h.toFinset.filter (· < l) with hG
  set η : ℝ := if H : G.Nonempty then l - G.max' H else 1 with hη
  have hηpos : 0 < η := by
    rw [hη]
    split_ifs with H
    · have := (Finset.mem_filter.1 (G.max'_mem H)).2
      linarith
    · norm_num
  have hgap : ∀ x ∈ h, x = l ∨ x ≤ l - η := by
    intro x hx
    rcases eq_or_lt_of_le (hle x hx) with h1 | h1
    · exact Or.inl h1
    · right
      have hxG : x ∈ G := Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hx, h1⟩
      have H : G.Nonempty := ⟨x, hxG⟩
      rw [hη, dif_pos H]
      have := G.le_max' x hxG
      linarith
  refine ⟨l, η, glHeight_nonneg, hl_half, hηpos, ?_, ?_⟩
  · intro v hv
    refine ⟨?_, ?_⟩
    · have hl' : l ∈ (C.sys c v).map (fun z => Real.log ‖z‖ / Real.log (q v)) := by
        rw [hh v hv]; exact hlmem
      obtain ⟨z, hz, hzl⟩ := Multiset.mem_map.1 hl'
      refine ⟨z, hz, ?_⟩
      rw [(hnorm v hv z hz).1, hzl]
    · rintro x ⟨z, hz, rfl⟩
      obtain ⟨e, hm⟩ := hnorm v hv z hz
      rw [e]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [hq v]) (hle _ hm)
  · intro v hv z hz
    obtain ⟨e, hm⟩ := hnorm v hv z hz
    rcases hgap _ hm with h1 | h1
    · left
      rw [e, h1]
    · right
      rw [e]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [hq v]) h1

end GeneralLinearForms.Proofs₂.EulerProductLevels
