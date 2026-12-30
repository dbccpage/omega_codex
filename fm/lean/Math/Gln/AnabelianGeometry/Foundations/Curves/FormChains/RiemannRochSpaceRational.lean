import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.PowersSeparablyClosed

noncomputable section

open Classical

namespace PadicSections.G.RiemannRochSpaceRational

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.RationalPointsOfForm Polynomial

theorem curveValue_eq_of_valuation_sub_lt_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂) (f : C.F)
    (a : Ω) (ha : V.1.valuation (f - algebraMap Ω C.F a) < 1) : C.vl V f = a := by
  have hex : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1 := ⟨a, ha⟩
  have hvl : C.vl V f = Classical.choose hex := by
    unfold Cv.vl
    rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  rw [hvl]
  by_contra hne
  set a' := Classical.choose hex
  set c := algebraMap Ω C.F (a - a')
  have hc : V.1.valuation c < 1 := by
    have : c = (f - algebraMap Ω C.F a') - (f - algebraMap Ω C.F a) := by
      simp only [c, map_sub]
      ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hspec ha)
  have hne' : a - a' ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hinv : V.1.valuation c⁻¹ ≤ 1 := by
    rw [show c⁻¹ = algebraMap Ω C.F (a - a')⁻¹ from (map_inv₀ _ _).symm]
    exact (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h1 : V.1.valuation (c * c⁻¹) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hinv) hc
  have hc0 : c ≠ 0 := (_root_.map_ne_zero _).2 hne'
  rw [mul_inv_cancel₀ hc0, map_one] at h1
  exact lt_irrefl _ h1

theorem powerSubfield_add_le {p : ℕ} (hp : p.Prime) {k : Type} [Field k] [CharP k p] (L : Subfield k)
    (j s : ℕ) : Lpw p (j + s) L ≤ Lpw p j L := by
  intro c hc
  obtain ⟨e, heL, he⟩ := PadicSections.G.FrobeniusPowerSeparableRoot.exists_root_of_mem_powerSubfield hp L (j + s) hc
  refine Subfield.subset_closure ⟨e ^ p ^ s, L.pow_mem heL _, ?_⟩
  rw [← he, ← pow_mul, ← pow_add, add_comm]

theorem gc_of (hDn : CurveFormAuxiliaryA) (hJp : RationalSpanStatement) (hPv : PlaceDivisorSecondStatement) (hCf : CurveWithFormSecondClause) : PadicSections.G.GeneratorsFromValues.RiemannRochSpaceSpannedBySubfield := by
  intro p k Ω _ _ _ hp hU C hC hg L hL hAr F hF hFm s₀ S hSp V₀ hV₀S N j
  have : Fact p.Prime := ⟨hp⟩
  have hk : CharP k p := hU.1
  have : IsSepClosed L := hL.1
  set L' := Lpw p (j + s₀) L with hL'
  have : IsScalarTower L' k Ω := inferInstance
  have hUK : IsUniversalDomain p L' k Ω := by
    refine ⟨(RingHom.charP_iff L'.subtype L'.subtype_injective p).2 hk, ?_, hU.2.2.1, hU.2.2.2⟩
    refine ⟨hU.2.1.isAlgClosed, ⟨fun c => ?_⟩⟩
    obtain ⟨e, he⟩ := hL.2 c
    have hmem : c ^ p ^ (e + (j + s₀)) ∈ L' := by
      rw [pow_add, pow_mul]
      exact Subfield.subset_closure ⟨_, he, rfl⟩
    refine ⟨X ^ p ^ (e + (j + s₀)) - Polynomial.C ⟨_, hmem⟩, X_pow_sub_C_ne_zero (pow_pos hp.pos _) _, ?_⟩
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [sub_eq_zero]
    rfl
  have hsepK : IsSepClosed L' := PadicSections.G.FrobeniusPowerSepClosed.isSepClosed_powerSubfield hp L (j + s₀)
  have hFm' : IsFormOver₂ C (algebraMap L' k).fieldRange (F (j + s₀)) := by
    have : (algebraMap L' k).fieldRange = L' := Subfield.fieldRange_subtype L'
    rw [this]
    exact hFm _
  obtain ⟨v, hdn, -⟩ := hDn p L' k Ω hp hUK hU hsepK C hC (F (j + s₀)) hFm'
  set C' := Cv.dn L' C (F (j + s₀)) v with hC'
  set E' : IntermediateField L' Ω :=
    IntermediateField.adjoin L' (algebraMap k Ω '' (Lpw p j L : Set k)) with hE'
  have hPt : ∀ V ∈ S, C'.IsRationalPointOver E' V := by
    intro V hV
    rw [hPv p L' k Ω hp hUK C' hdn E' V]
    intro f hf hfV
    obtain ⟨a, haL, ha⟩ := ((hSp V hV).2 j).2 f hf hfV
    have hvl : C'.vl V f = algebraMap k Ω a := by
      apply curveValue_eq_of_valuation_sub_lt_one C' V f
      have : algebraMap Ω C'.F (algebraMap k Ω a) = algebraMap k C.F a :=
        (IsScalarTower.algebraMap_apply k Ω C.F a).symm
      rw [this]
      exact ha
    rw [hvl]
    exact IntermediateField.subset_adjoin _ _ ⟨a, haL, rfl⟩
  have hsupp : ∀ V ∈ ((N : ℤ) • C'.pnt V₀).support, C'.IsRationalPointOver E' V := by
    intro V hV
    have : V = V₀ := by
      have h1 := Finsupp.support_smul hV
      exact Finset.mem_singleton.1 (Finsupp.support_single_subset h1)
    rw [this]
    exact hPt V₀ hV₀S
  obtain ⟨hspanJ, hcoef, -⟩ := hJp p L' k Ω hp hUK C' hdn E' ((N : ℤ) • C'.pnt V₀) hsupp
  have hanti : Antitone F := antitone_nat_of_succ_le hF
  have hE'le : ∀ z ∈ E', algebraMap Ω C.F z ∈ F j := by
    intro z hz
    let M : IntermediateField L' Ω :=
      { (Lpw p j L).map (algebraMap k Ω) with
        algebraMap_mem' := fun x => ⟨(x : k), powerSubfield_add_le hp L j s₀ x.2, rfl⟩ }
    have hle : E' ≤ M := IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩)
    obtain ⟨a, ha, rfl⟩ := hle hz
    rw [← IsScalarTower.algebraMap_apply k Ω C.F]
    exact (hFm j).1 ⟨a, ha, rfl⟩
  refine ⟨C'.FunctionSubfieldOver E', ?_, hspanJ, ?_⟩
  · apply Subfield.closure_le.2
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact hanti (Nat.le_add_right j s₀) hz
    · exact hE'le w hw
  · intro V hV hVne f hf hfV
    obtain ⟨t, htF, ht⟩ := ((hSp V hV).2 j).1
    have htFL : t ∈ C'.FunctionSubfieldOver E' := Subfield.subset_closure (Or.inl htF)
    have hcf := (hCf p L' k Ω hp hUK C' hdn V t ht).2.2.2 f hfV
    have hmem := hcoef V t f 0 (hPt V hV) htFL ht hf
    rw [← hcf] at hmem
    exact Subfield.subset_closure (Or.inr ⟨_, hmem, rfl⟩)

end PadicSections.G.RiemannRochSpaceRational
