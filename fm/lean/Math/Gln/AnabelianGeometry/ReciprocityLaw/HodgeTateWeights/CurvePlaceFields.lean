import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.CurvePlace
open Polynomial IntermediateField

theorem continuous_of_isOpen_preimage {G H I : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (f : G →* H) (U : I → Subgroup H) (hU : ∀ i, IsOpen (U i : Set H))
    (h1 : ∀ h, (∀ i, h ∈ U i) → h = 1) (hf : ∀ i, IsOpen (f ⁻¹' U i)) : Continuous f := by
  refine continuous_of_continuousAt_one f ?_
  rw [ContinuousAt, map_one]
  refine tendsto_nhds_of_unique_mapClusterPt fun h hh => h1 h fun i => ?_
  exact ((U i).isClosed_of_isOpen (hU i)).mem_of_mapClusterPt hh ((hf i).mem_nhds (by simp))

theorem mem_of_forall_open_normal {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (H : Subgroup G) [H.Normal]
    (hH : IsClosed (H : Set G)) {g : G}
    (h : ∀ U : Subgroup G, U.Normal → IsOpen (U : Set G) → H ≤ U → g ∈ U) : g ∈ H := by
  refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨H, hH⟩).ge (Subgroup.mem_sInf.2 ?_)
  rintro U ⟨hU, hHU⟩
  have := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := U.finiteIndex_of_finite_quotient
  exact U.normalCore_le (h _ inferInstance
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen hU)))
    (Subgroup.normal_le_normalCore.2 hHU))

variable {Ω : Type} [Field Ω]

theorem isAlgebraic_of_range (M : Type) {L : Type} [Field M] [Field L] [Algebra M Ω] [Algebra L Ω]
    [Algebra.IsAlgebraic M Ω] (h : ∀ m, IsAlgebraic L (algebraMap M Ω m)) :
    Algebra.IsAlgebraic L Ω := by
  let φ : M →+* algebraicClosure L Ω :=
    (algebraMap M Ω).codRestrict _ fun m => mem_algebraicClosure_iff.2 (h m)
  refine ⟨fun x => (isIntegral_trans (A := algebraicClosure L Ω) x ?_).isAlgebraic⟩
  exact (Algebra.IsIntegral.isIntegral (R := M) x).map_of_comp_eq φ (RingHom.id Ω) rfl

theorem mem_range_of_fixed (L : Type) [Field L] [CharZero L] [Algebra L Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic L Ω] {x : Ω} (h : ∀ s : Ω ≃ₐ[L] Ω, s x = x) : ∃ y, algebraMap L Ω y = x :=
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 h

theorem isAlgebraic_iff_mem_range (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    [Algebra.IsAlgebraic k κ] [Algebra k Ω] [Algebra κ Ω] [IsScalarTower k κ Ω] {x : Ω} :
    IsAlgebraic k x ↔ ∃ c, algebraMap κ Ω c = x := by
  refine ⟨fun h => ?_, ?_⟩
  · exact minpoly.mem_range_of_degree_eq_one κ x
      (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible h.isIntegral.tower_top))
  · rintro ⟨c, rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic c).algebraMap

theorem valuationSubring_eq_top (M : Type) [Field M] [Algebra M Ω] [Algebra.IsAlgebraic M Ω]
    {V : ValuationSubring Ω} (h : ∀ m, algebraMap M Ω m ∈ V) : V = ⊤ := by
  refine top_unique fun x _ => ?_
  have hx : IsIntegral V x := (Algebra.IsIntegral.isIntegral (R := M) x).map_of_comp_eq
    ((algebraMap M Ω).codRestrict V h) (RingHom.id Ω) rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  exact y.2

variable {κ : Type} [Field κ] [IsAlgClosed κ] [Algebra κ Ω] {V : ValuationSubring Ω}

theorem exists_residue (hd : Algebra.trdeg κ Ω = 1) (hV : V ≠ ⊤) (hκ : ∀ c, algebraMap κ Ω c ∈ V)
    {x : Ω} (hx : x ∈ V) : ∃ c, V.valuation (x - algebraMap κ Ω c) < 1 := by
  by_contra! h
  have h1 (c) : V.valuation (x - algebraMap κ Ω c) = 1 :=
    ((V.valuation_le_one_iff _).2 (sub_mem hx (hκ c))).antisymm (h c)
  have h2 {c : κ} (hc : c ≠ 0) : V.valuation (algebraMap κ Ω c) = 1 :=
    (V.valuation_eq_one_iff _).1 (hc.isUnit.map ((algebraMap κ Ω).codRestrict V hκ))
  have h3 {P : κ[X]} (hP : P ≠ 0) : V.valuation (aeval x P) = 1 := by
    rw [(IsAlgClosed.splits P).eq_prod_roots]
    simp [map_multiset_prod, h1, h2 (leadingCoeff_ne_zero.2 hP)]
  have h4 : Transcendental κ x := fun ⟨P, hP, h0⟩ => by simpa [h0] using h3 hP
  have h5 : AlgebraicIndependent κ fun _ : Unit => x := algebraicIndependent_unique_type_iff.2 h4
  have h6 := (h5.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [hd])).isAlgebraic_field
  rw [Set.range_const] at h6
  refine hV (valuationSubring_eq_top κ⟮x⟯ fun m => ?_)
  obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff κ _).1 m.2
  rw [IntermediateField.algebraMap_apply, e, ← V.valuation_le_one_iff]
  by_cases hP : P = 0
  · simp [hP]
  by_cases hQ : Q = 0
  · simp [hQ]
  simp [h3 hP, h3 hQ]

theorem valuation_sub_lt_one (hd : Algebra.trdeg κ Ω = 1) (hV : V ≠ ⊤)
    (hκ : ∀ c, algebraMap κ Ω c ∈ V) (s : Ω ≃ₐ[κ] Ω) (hs : ∀ z, z ∈ V ↔ s z ∈ V) {x : Ω}
    (hx : x ∈ V) : V.valuation (s x - x) < 1 := by
  obtain ⟨c, hc⟩ := exists_residue hd hV hκ hx
  have h : V.valuation (s (x - algebraMap κ Ω c)) < 1 := by
    rw [← V.mem_nonunits_iff, V.mem_nonunits_iff_or] at hc ⊢
    rwa [← map_inv₀, ← hs, map_eq_zero]
  rw [map_sub, s.commutes] at h
  rw [← sub_sub_sub_cancel_right _ _ (algebraMap κ Ω c)]
  exact V.valuation.map_sub_lt h hc

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.CurvePlace
