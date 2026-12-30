import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.ModifiedLift

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem liftWithPoleAtInfinityExists_of_derivationLiftExists (hRs : ResidueStatement) (hDe2 : DerivationStatementTwo) (hL0 : DerivationLiftExists) : LiftWithPoleAtInfinityExists := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ hd L D hD
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hF).2.1 W
  obtain ⟨δ₀, hδ₀⟩ := hL0 p K k Ω hp hU C hC Δ hd L D hD
  have hdrL : ∀ f ∈ C.FunctionSubfieldOver L, Δ.dr f ∈ C.FunctionSubfieldOver L := (hd.2.2.2 L).2
  have hF0L : ∀ f ∈ C.F₀, f ∈ C.FunctionSubfieldOver L := fun f hf => Subfield.subset_closure (Or.inl hf)
  have q4 := regularOfRegularOnParameter_holds p K k Ω hp hU C hC Δ hd L D hD
  have hGn := (gn_holds₃ p K k Ω hp hU C hC).1
  choose tP htP using hGn
  have htP0 : ∀ V, tP V ∈ C.F₀ := fun V => (htP V).1
  have htPu : ∀ V, B.IsUnif V (tP V - algebraMap Ω C.F (C.vl V (tP V))) := fun V => (htP V).2.2
  have hdt : ∀ V, Δ.dr (tP V) ≠ 0 := by
    intro V
    have := derivation_uniformizer_ne_zero₂ Δ (htPu V)
    rwa [map_sub, Derivation.map_algebraMap, sub_zero] at this
  have hdrb : ∀ (V : C.CurvePlace₂) (t u : C.F), B.IsUnif V t → u ∈ V.1 →
      V.1.valuation (Δ.dr u) ≤ V.1.valuation t ^ (-(Δ.K₀ V)) := by
    intro V t u ht hu
    have h1 := deriv_div_deriv_uniformizer_mem_place hDe2 hp hU hC Δ ht hu
    have hd0 := derivation_uniformizer_ne_zero₂ Δ ht
    have e : Δ.dr u = Δ.dr u / Δ.dr t * Δ.dr t := by field_simp
    rw [e, map_mul, Δ.hK V t ht]
    exact mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 h1)
  set N : ℕ := 2 * C.g + 1
  obtain ⟨n, s, hs, hsp⟩ := exists_spanning_family_riemannRochSpace hC L (C.nInf N) (ovr_lSp_nInf hC L N)
  have het := exists_isUnif_sub_placeValue hp hU hC N le_rfl s (fun i => (hs i).1) hsp
  have hsV : ∀ i (V : C.CurvePlace₂), V ≠ C.inf → s i ∈ V.1 := by
    intro i V hV
    obtain ⟨t, ht⟩ := hun V
    have := PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 (hs i).1 V t ht
    have e : C.nInf (N : ℤ) V = 0 := by simp [Cv.nInf, Ne.symm hV]
    rw [e, neg_zero, zpow_zero] at this
    exact (ValuationSubring.valuation_le_one_iff _ _).1 this
  have hpole : ∀ i, ∃ P : Finset C.CurvePlace₂, ∀ V ∉ P, δ₀ (s i) ∈ V.1 := by
    intro i
    by_cases h0 : δ₀ (s i) = 0
    · exact ⟨∅, fun V _ => by rw [h0]; exact V.1.zero_mem⟩
    · obtain ⟨E, hE⟩ := PadicSections.H.exists_divisor_of_ne_zero Ω C.F hF _ h0
      refine ⟨E.support, fun V hV => ?_⟩
      obtain ⟨t, ht⟩ := hun V
      have hE0 : E V = 0 := by simpa [Finsupp.mem_support_iff] using hV
      refine (ValuationSubring.valuation_le_one_iff _ _).1 ?_
      rw [hE V t ht, hE0, zpow_zero]
  choose P hP using hpole
  let S : Finset C.CurvePlace₂ := Δ.K₀.support ∪ Finset.univ.biUnion P
  let η : C.CurvePlace₂ → C.F := fun V => δ₀ (tP V) / Δ.dr (tP V)
  have hηL : ∀ V, η V ∈ C.FunctionSubfieldOver L := fun V =>
    Subfield.div_mem _ (hδ₀.1 _ (hF0L _ (htP0 V)) _ (hF0L _ (htP0 V))).1 (hdrL _ (hF0L _ (htP0 V)))
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_mittagLeffler_valuation_le hRs hp hU hC Δ (-Δ.K₀) S η
  have hw : ∀ i, δ₀ (s i) - ψ * Δ.dr (s i) ∈ PolesBoundedOffInfinity C 0 := by
    intro i V hV t ht
    rw [Finsupp.zero_apply, neg_zero, zpow_zero]
    have hsi := hsV i V hV
    by_cases hVS : V ∈ S
    · have hτ := htPu V
      have h1 : δ₀ (s i) - η V * Δ.dr (s i) ∈ V.1 := by
        refine q4 (fun f => δ₀ f - η V * Δ.dr f) (tP V) V (C.vl V (tP V))
          (lift_sub_mul_coordinateDerivation Δ hdrL hδ₀ (hηL V)) (hF0L _ (htP0 V)) hτ ?_ (s i) (hs i).2 hsi
        show δ₀ (tP V) - η V * Δ.dr (tP V) ∈ V.1
        rw [div_mul_cancel₀ _ (hdt V), sub_self]
        exact V.1.zero_mem
      have h2 : V.1.valuation ((η V - ψ) * Δ.dr (s i)) ≤ 1 := by
        rw [map_mul]
        have a := hψ1 V hVS hV _ hτ
        rw [Finsupp.neg_apply, neg_neg] at a
        have b := hdrb V _ (s i) hτ hsi
        calc _ ≤ V.1.valuation (tP V - algebraMap Ω C.F (C.vl V (tP V))) ^ (Δ.K₀ V) *
              V.1.valuation (tP V - algebraMap Ω C.F (C.vl V (tP V))) ^ (-(Δ.K₀ V)) :=
            mul_le_mul' a b
          _ = 1 := by rw [← zpow_add₀ (B.Voc_unif_ne_zero V hτ), add_neg_cancel, zpow_zero]
      have e : δ₀ (s i) - ψ * Δ.dr (s i) =
          (δ₀ (s i) - η V * Δ.dr (s i)) + (η V - ψ) * Δ.dr (s i) := by ring
      rw [e]
      exact (Valuation.map_add _ _ _).trans
        (max_le ((ValuationSubring.valuation_le_one_iff _ _).2 h1) h2)
    · have hK0 : Δ.K₀ V = 0 := by
        by_contra h'
        exact hVS (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h'))
      have hδs : δ₀ (s i) ∈ V.1 := hP i V (fun h =>
        hVS (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)))
      have hψV := hψ2 V hVS hV t ht
      rw [Finsupp.neg_apply, neg_neg, hK0, zpow_zero] at hψV
      have hdr := hdrb V t (s i) ht hsi
      rw [hK0, neg_zero, zpow_zero] at hdr
      refine (Valuation.map_sub _ _ _).trans (max_le
        ((ValuationSubring.valuation_le_one_iff _ _).2 hδs) ?_)
      rw [map_mul]
      calc _ ≤ (1 : _) * 1 := mul_le_mul' hψV hdr
        _ = 1 := one_mul 1
  obtain ⟨v', hv'L, hv'⟩ : ∃ v' ∈ C.FunctionSubfieldOver L, ∀ i, δ₀ (s i) - v' * Δ.dr (s i) ∈ PolesBoundedOffInfinity C 0 := by
    by_cases hr : ∃ i, Δ.dr (s i) ≠ 0
    · obtain ⟨ν₀, hν₀⟩ := hr
      exact linearDescentOfScalar_of_linear_descent placeDivisorFirstStatement_holds p K k Ω hp hU C hC L (PolesBoundedOffInfinity C 0) n (fun i => δ₀ (s i))
        (fun i => Δ.dr (s i)) ν₀ ψ (ovr_polesBoundedOffInfinity hF L 0 (zero_mem_rationallySpannedDivisors hU hC L))
        (fun i => (hδ₀.1 _ (hs i).2 _ (hs i).2).1) (fun i => hdrL _ (hs i).2) hν₀ hw
    · push Not at hr
      refine ⟨0, Subfield.zero_mem _, fun i => ?_⟩
      have := hw i
      rwa [hr i, mul_zero, sub_zero] at this ⊢
  set δ : C.F → C.F := fun f => δ₀ f - v' * Δ.dr f with hδdef
  have hδ : IsDerivationLiftToFunctions C L D δ := lift_sub_mul_coordinateDerivation Δ hdrL hδ₀ hv'L
  have hτL : tP C.inf ∈ C.FunctionSubfieldOver L := hF0L _ (htP0 C.inf)
  have hxL : δ (tP C.inf) / Δ.dr (tP C.inf) ∈ C.FunctionSubfieldOver L :=
    Subfield.div_mem _ (hδ.1 _ hτL _ hτL).1 (hdrL _ hτL)
  refine ⟨δ, δ (tP C.inf) / Δ.dr (tP C.inf), hxL, hδ, fun V f hf hfV => ?_⟩
  by_cases hV : V = C.inf
  · subst hV
    rw [Finsupp.single_eq_same]
    refine q4 (fun f => δ f - δ (tP C.inf) / Δ.dr (tP C.inf) * Δ.dr f) (tP C.inf) C.inf
      (C.vl C.inf (tP C.inf)) (lift_sub_mul_coordinateDerivation Δ hdrL hδ hxL) hτL (htPu C.inf) ?_ f hf hfV
    show δ (tP C.inf) - δ (tP C.inf) / Δ.dr (tP C.inf) * Δ.dr (tP C.inf) ∈ _
    rw [div_mul_cancel₀ _ (hdt C.inf), sub_self]
    exact Subring.zero_mem _
  · rw [Finsupp.single_apply, if_neg (Ne.symm hV), zero_mul, sub_zero]
    obtain ⟨i, hi⟩ := het V hV
    refine q4 δ (s i) V (C.vl V (s i)) hδ (hs i).2 hi ?_ f hf hfV
    obtain ⟨t, ht⟩ := hun V
    have := hv' i V hV t ht
    rw [Finsupp.zero_apply, neg_zero, zpow_zero] at this
    exact (ValuationSubring.valuation_le_one_iff _ _).1 this

end PadicSections.G.Mv
