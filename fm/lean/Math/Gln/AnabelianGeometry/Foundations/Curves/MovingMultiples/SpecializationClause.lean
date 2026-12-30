import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.UniqueSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.TranscendenceEquality
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem genericTupleSpecializesNonspecial_of (hFt : ExistsFunctionPoleOnlyAtInfinity) (hFb : NonspecialOfValueMatrixInvertible) (hFg : GenericValueMatrixInvertible) (hFi : GenericValuesAlgebraicIndependent)
    (hFk : RationalPointOfRationalValue) (hSx0 : PlaceDivisorThirteenthStatement) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) (hJ8L : J8L) (hPv : PlaceDivisorSecondStatement) : GenericTupleSpecializesNonspecial := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L P hL hk0 hP ι _ W n Q hW hQ hEq
  have h0 := c0_of p K k Ω hp hU
  obtain ⟨t, ht0, htinf, htV⟩ := hFt p K k Ω hp hU C hC
  obtain ⟨f, hf, hfi, hfdet⟩ := hFb p K k Ω hp hU C hC
  have hfg : ∀ a, f a ∈ C.F₀ ∧ ∀ V : C.CurvePlace₂, V ≠ C.inf → f a ∈ V.1 := fun a => ⟨(hf a).1, (hf a).2.2⟩
  have hGQ : ∀ i, (∀ j, Q i j ≠ C.inf) ∧ (Matrix.of fun j a => C.vl (Q i j) (f a)).det ≠ 0 :=
    fun i => hFg p K k Ω hp hU C hC f hfg hfi L (Q i) hL (hQ i)
  have hGP : ∀ j, P j ≠ C.inf := (hFg p K k Ω hp hU C hC f hfg hfi L P hL hP).1
  let S₀ : Finset Ω := (Finset.univ.image fun x : ι × Fin C.g => C.vl (Q x.1 x.2) t) ∪
    (Finset.univ.image fun x : ι × Fin C.g × Fin C.g => C.vl (Q x.1 x.2.1) (f x.2.2)) ∪
    (Finset.univ.image fun i : ι => (Matrix.of fun j a => C.vl (Q i j) (f a)).det)
  let S : Finset Ω := S₀.filter (· ≠ 0)
  have hS0 : (0 : Ω) ∉ S := by simp [S]
  have hconstInfinite : ((k0 K k Ω : IntermediateField K Ω) : Set Ω).Infinite := by
    have := h0.1.1
    exact Set.infinite_coe_iff.1 (inferInstance : Infinite (k0 K k Ω))
  obtain ⟨s, hsL, hst, hsS, hsv⟩ := hSx0 p K k Ω hp hU L (k0 K k Ω) C.g (fun j => C.vl (P j) t) S
    hL hk0 hconstInfinite (hFi p K k Ω hp hU C hC L P t hL hP ht0 htinf htV) hS0
  have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk0 hc)
  obtain ⟨u, rd, rp, hRj⟩ := hJR p K k Ω hp hU C hC s hsk
  have h8 := hJ8 p K k Ω hp hU C hC s u rd rp hsk hRj
  have h8L := hJ8L p K k Ω hp hU C hC s u rd rp hsk hRj
  have hw : ∀ a ∈ S₀, a ∈ s.w := by
    intro a ha
    by_cases h : a = 0
    · rw [h]; exact zero_mem _
    · obtain ⟨b, -, hb⟩ := hsS a (Finset.mem_filter.2 ⟨ha, h⟩)
      exact hb.1
  have hFL : ∀ x ∈ C.F₀, x ∈ C.FunctionSubfieldOver L := fun x hx => Subfield.subset_closure (Or.inl hx)
  have hred : ∀ (x : C.CurvePlace₂) (h : C.F), h ∈ C.F₀ → h ∈ x.1 → C.vl x h ∈ s.w →
      h ∈ (rp x).1 ∧ s.SpecializesTo₂ (C.vl x h) (C.vl (rp x) h) := by
    intro x h hh hx hv
    have H := h8L.2.2 L hL hsL h (hFL h hh) x
    exact ⟨H.1.2 ⟨hx, hv⟩, H.2 (H.1.2 ⟨hx, hv⟩)⟩
  have hbot : ∀ (L' : IntermediateField K Ω) (V : C.CurvePlace₂), C.IsRationalPointOver ⊥ V → C.IsRationalPointOver L' V := by
    intro L' V hV
    refine (hPv p K k Ω hp hU C hC L' V).2 fun g hg hgV => ?_
    exact (bot_le : (⊥ : IntermediateField K Ω) ≤ L') ((hPv p K k Ω hp hU C hC ⊥ V).1 hV g hg hgV)
  have hinf : rp C.inf = C.inf := h8.2.1 L C.inf hsL hL (hbot L _ hC.2.2.2.2.2.2.2.1)
  refine ⟨C.PlaceSumDivisor₂ (fun j => rp (P j)) - C.nInf C.g, pointSum_sub_nInf_mem_div0 hp hU C hC _, ?_, ?_⟩
  · intro V hV
    rcases Finset.mem_union.1 (Finsupp.support_sub hV) with h | h
    · have hex : ∃ j, V = rp (P j) := by
        unfold Cv.PlaceSumDivisor₂ at h
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
        exact ⟨j, Finset.mem_singleton.1 (Finsupp.support_single_subset hj)⟩
      obtain ⟨j, rfl⟩ := hex
      obtain ⟨c, hc, hcT⟩ := hst j
      obtain ⟨hm, hT⟩ := hred (P j) t ht0 (htV _ (hGP j)) hcT.1
      have he := eq_of_specializesTo s hT hcT
      exact hFk p K k Ω hp hU C hC (rp (P j)) t ht0 htinf hm (he ▸ hc)
    · have h2 : V ∈ (Finsupp.single C.inf (1 : ℤ)).support :=
        Finsupp.support_smul (by unfold Cv.nInf at h; exact h)
      rw [Finsupp.mem_support_single] at h2
      rw [h2.1]; exact hbot _ _ hC.2.2.2.2.2.2.2.1
  · intro i
    have hmd := h8L.1 _ (hEq i)
    rw [mapDomain_add_nsmul_EP_sub C rp (W i) (n i) (2 * (C.g : ℤ) - 1) P (Q i)
      (fun V hV => h8.2.1 L V hsL hL (hW i V hV)) hinf] at hmd
    have hne : ∀ j, rp (Q i j) ≠ C.inf := by
      intro j hj
      have hv : C.vl (Q i j) t ∈ s.w := hw _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)))
      have hm := (hred (Q i j) t ht0 (htV _ ((hGQ i).1 j)) hv).1
      rw [hj] at hm; exact htinf hm
    have hdet : (Matrix.of fun j a => C.vl (rp (Q i j)) (f a)).det ≠ 0 := by
      have hT := specializesTo_det₂ s (fun j a => C.vl (Q i j) (f a)) (fun j a => C.vl (rp (Q i j)) (f a))
        (fun j a => (hred (Q i j) (f a) (hf a).1 ((hf a).2.2 _ ((hGQ i).1 j)) (hw _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, j, a), Finset.mem_univ _, rfl⟩))))).2)
      obtain ⟨b, hb, hbT⟩ := hsS _ (Finset.mem_filter.2 ⟨(Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)), (hGQ i).2⟩)
      rw [eq_of_specializesTo s hT hbT]; exact hb
    have hℓ := hfdet (fun j => rp (Q i j)) hne hdet
    rw [← ell_add_principal C _ _ hmd] at hℓ
    convert hℓ using 2
    abel

end PadicSections.G.ThetaVarieties
