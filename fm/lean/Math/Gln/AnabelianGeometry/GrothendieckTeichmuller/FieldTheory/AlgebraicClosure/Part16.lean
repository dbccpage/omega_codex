import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private theorem valuation_eq_one_of_mem_of_inv_mem₂₂ (V : ValuationSubring RatFuncClosure₂) {x : RatFuncClosure₂} (h0 : x ≠ 0) (h1 : x ∈ V)
    (h2 : x⁻¹ ∈ V) : V.valuation x = 1 := by
  refine le_antisymm ((V.valuation_le_one_iff x).2 h1) ?_
  have h := (V.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at h
  exact (inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h0))).1 h

private theorem valuation_sub_eq_one_of_ne₄ {V : ValuationSubring RatFuncClosure₂} (hV : Geo V) {b c : Qb}
    (h : V.valuation (tt - b) < 1) (hc : b ≠ c) : V.valuation (tt - c) = 1 := by
  have h1 : V.valuation ((b - c : Qb) : RatFuncClosure₂) = 1 :=
    valuation_eq_one_of_mem_of_inv_mem₂₂ V (fun e => sub_ne_zero.2 hc (Subtype.ext e)) (hV _) (hV (b - c)⁻¹)
  have e : tt - (c : RatFuncClosure₂) = (tt - b) + ((b - c : Qb) : RatFuncClosure₂) := by push_cast; ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (h1 ▸ h), h1]

private theorem mem_range_iff_eq_zero_or_one (z : ℂ) : z ∈ Set.range a01.1 ↔ z = 0 ∨ z = 1 := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [a01]
  · rintro (rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

theorem kernelOfInputs_holds : kernelOfInputs := by
  intro hX hAV hPI hCOF hTRN hVAL hCNJ hFIL hIN hIN0 J x π hπ
  let j : Qb →+* ℂ := J.comp (algebraMap Qb RatFuncClosure₂)
  have hJ : IsRingMapOverConstants j J := ⟨fun _ => rfl, fun v _ w _ => ⟨map_add J v w, map_mul J v w⟩⟩
  have hcl : IsClosed (InertiaOutsideCusps : Set GeometricGaloisGroup₂) := Subgroup.isClosed_topologicalClosure _
  apply le_antisymm
  · intro a ha
    have ha' : π a = 1 := ha
    by_contra hn
    have hU : {u : GeometricGaloisGroup₂ | a * u⁻¹ ∉ InertiaOutsideCusps} ∈ nhds (1 : GeometricGaloisGroup₂) :=
      (hcl.isOpen_compl.preimage (continuous_const.mul continuous_inv)).mem_nhds
        (by simpa using hn)
    obtain ⟨S', hS', hsub, hk⟩ := hCOF J _ hπ.1 _ hU
    obtain ⟨⟨x', π', hπ'⟩, hP'⟩ := hPI J S' hS'
    have hr := (hP' x' π' hπ').1
    let i : C(Lf S', Lf (Set.range a01.1)) :=
      ⟨fun z => ⟨z.1, fun h => z.2 (hsub h)⟩, continuous_subtype_val.subtype_mk _⟩
    have hi := ((hPI J _ hπ.1).2 x π hπ).2 S' x' π' i hπ' (fun _ => rfl) a
    have hm : ∀ g, π' g ∈ P x' x' := fun g => hr ▸ ⟨g, rfl⟩
    haveI := hTRN.1
    obtain ⟨n, hn1, hn2⟩ : π' a ∈ InertiaOutsideCusps.map π'.toMonoidHom := by
      refine hFIL _ S' i x' _ hS'.1 (fun _ => rfl)
        (hcl.isCompact.image π'.continuous).isClosed ?_ ?_ ?_ _ (hm a) (hi.trans ha')
      · rintro _ ⟨g, -, rfl⟩
        exact mem_Pi.2 (hm g)
      · rintro c hc _ ⟨g, hg, rfl⟩
        have hc' := mem_Pi.1 hc
        rw [← hr] at hc'
        obtain ⟨d, rfl⟩ := hc'
        exact ⟨d * g * d⁻¹, hCNJ.1.conj_mem g hg d, by rw [map_mul, map_mul, map_inv]; rfl⟩
      · intro b hb hb' z γ hγ
        have hbk : b ∈ Set.range j := by
          rw [(hAV.2.2.2.2.2.1 j).1]; exact hS'.2 hb
        obtain ⟨b, rfl⟩ := hbk
        rw [mem_range_iff_eq_zero_or_one, not_or] at hb'
        obtain ⟨V, hV, hv⟩ := hVAL.1 b
        obtain ⟨L, hL, hLt, hD⟩ := hVAL.2.2 j V b hV hv
        obtain ⟨ε, hε, he⟩ := hIN j J L S' x' π' b z γ hJ hL hπ' hLt hγ
        refine ⟨ε, hε, ?_⟩
        have h1 : ε * cls γ * ε⁻¹ ∈ π' '' Dec L := by
          rw [he]
          exact ⟨one, (hX.2 _ _ (ContinuousMonoidHom.id _) _ 1 1).2.2.2.1⟩
        obtain ⟨g, hg, e⟩ := h1
        refine ⟨g, ?_, e⟩
        have v0 := valuation_sub_eq_one_of_ne₄ (c := 0) hV hv (fun h => hb'.1 (by rw [h, map_zero]))
        have v1 := valuation_sub_eq_one_of_ne₄ (c := 1) hV hv (fun h => hb'.2 (by rw [h, map_one]))
        refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
          (Set.mem_biUnion (x := V) ⟨hV, by simpa using v0, ?_⟩ (hD ▸ hg)))
        rw [Valuation.map_sub_swap]; exact v1
    have hn3 : π' n = π' a := hn2
    have := hk x' π' hπ' (n⁻¹ * a) (by rw [map_mul, map_inv, hn3, inv_mul_cancel])
    exact this (by simpa using hn1)
  · refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      (isClosed_singleton.preimage π.continuous)
    intro a ha
    obtain ⟨V, ⟨hV, v0, v1⟩, ha⟩ := Set.mem_iUnion₂.1 ha
    change π a = 1
    rcases hVAL.2.1 V hV ((V.valuation_le_one_iff _).1 v0.le) with rfl | ⟨b, hv⟩
    · have : a = 1 := Subtype.ext (AlgEquiv.ext fun w => by
        by_contra h
        exact (ha w trivial).ne (valuation_eq_one_of_mem_of_inv_mem₂₂ ⊤ (sub_ne_zero.2 h) trivial trivial))
      rw [this, map_one]
    · obtain ⟨L, hL, hLt, hD⟩ := hVAL.2.2 j V b hV hv
      refine hIN0 j J L _ x π hJ hL hπ ?_ a (hD ▸ ha)
      rw [hLt, mem_range_iff_eq_zero_or_one]
      rintro (h | h)
      · obtain rfl : b = 0 := j.injective (by rw [h, map_zero])
        exact hv.ne (by simpa using v0)
      · obtain rfl : b = 1 := j.injective (by rw [h, map_one])
        rw [Valuation.map_sub_swap] at v1
        exact hv.ne v1

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
