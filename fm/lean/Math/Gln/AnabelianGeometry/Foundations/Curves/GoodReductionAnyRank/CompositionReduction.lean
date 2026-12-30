import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.CompositionDefs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.QuotientValuationRing
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldIsomorphism.GoodReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.GroupHypothesisTransport

noncomputable section

namespace PadicSections
namespace G

open B

theorem goodReductionCompositionWithCounts_of_inertia_of_stable (hIn : InertiaConditionResidueCurve) (hKp : CompositeValuationPreserved) :
    GoodReductionCompositionWithCounts := by
  intro l n g k₁ L A _ _ _ _ _ _ S hC hG O O₁ h hkeep hInO hGR1 hRes
  obtain ⟨W₁, hW1, hW2, Lb, Ab, _, _, _, _, Sb, hCb, r₁, hs₁, hk₁, hr3₁, hr4₁, hr5₁, β₁, hb1₁, hb2₁⟩ := hGR1
  have hGb : HasCurveCyclicQuotientCounts (IsLocalRing.ResidueField O₁) Lb Ab l g Sb := by
    refine cyclicQuotientCountsTransfer_holds k₁ L A _ Lb Ab l n g S Sb hC hCb β₁ (fun i => ?_) hG
    obtain ⟨Wp, hWp⟩ := exists_towerPlace_comap_eq (k := k₁) (L := L) (A := A) (l := l) (Set.range S) (S i)
    have hov : twOverSet k₁ L {S i} _ Wp.1 := ⟨S i, Set.mem_singleton _, hWp⟩
    exact ⟨Wp, hov, hb2₁ i Wp hov⟩
  have hInb := hIn l n k₁ L A S O O₁ h W₁ hW1 hW2 Lb Ab Sb r₁ hk₁ hr3₁ β₁ hb1₁ hb2₁ hInO
  obtain ⟨W', hW1', hW2', Lc, Ac, _, _, _, _, Sc, hCc, r', hs', hk', hr3', hr4', hr5', β', hb1', hb2'⟩ :=
    hRes Lb Ab Sb hCb hGb hInb
  let Wc := CompositeValuationRing W₁ r₁ hk₁ W'
  have hle : Wc ≤ W₁ := compositeValuationRing_le W₁ r₁ hk₁ W'
  let r₁c : Wc →+* W' := (r₁.comp (ValuationSubring.inclusion Wc W₁ hle)).codRestrict W'
    (fun a => residue_mem_of_mem_compositeValuationRing W₁ r₁ hk₁ W' a)
  have r₁c_val : ∀ a : Wc, ((r₁c a : W') : twT _ Lb Ab l (Set.range Sb)) = r₁ ⟨a, hle a.2⟩ :=
    fun _ => rfl
  refine constantFieldChange_tail (g := g) Wc ?_ ?_ (ResidueValuationSubringResidueEquiv h) Sc hCc (r'.comp r₁c)
    ?_ ?_ ?_ ?_ ?_ (β₁.trans β') ?_ ?_
  · intro c
    constructor
    · rintro ⟨hm, hm'⟩
      have hc1 := (hW1 c).1 hm
      rw [hr3₁ c hc1 hm, hW1'] at hm'
      exact (residue_mem_residueValuationSubringOfLe_iff h ⟨c, hc1⟩).1 hm'
    · intro hc
      have hc1 := h hc
      have hm := (hW1 c).2 hc1
      refine ⟨hm, ?_⟩
      rw [hr3₁ c hc1 hm, hW1']
      exact (residue_mem_residueValuationSubringOfLe_iff h ⟨c, hc1⟩).2 hc
  · exact hKp l n k₁ L A S O O₁ h hkeep W₁ hW1 hW2 Lb Ab Sb r₁ hs₁ hk₁ hr3₁ hr4₁ hr5₁ W' hW1' hW2'
  · intro z
    obtain ⟨b, hb⟩ := hs' z
    obtain ⟨a, ha⟩ := hs₁ b
    have hm : (a : twT k₁ L A l (Set.range S)) ∈ Wc := ⟨a.2, by rw [ha]; exact b.2⟩
    refine ⟨⟨a, hm⟩, ?_⟩
    have e1 : r₁c ⟨a, hm⟩ = b := Subtype.ext ha
    show r' (r₁c _) = z
    rw [e1, hb]
  · intro a
    show r' (r₁c a) = 0 ↔ _
    rw [hk' (r₁c a), compositeValuationRing_valuation_lt_one_iff, r₁c_val]
  · intro c hc hm
    have hm1 := hle hm
    have hx := hr3₁ c (h hc) hm1
    have hR : IsLocalRing.residue O₁ ⟨c, h hc⟩ ∈ ResidueValuationSubringOfLe O O₁ h :=
      (residue_mem_residueValuationSubringOfLe_iff h _).2 hc
    have hmem := (hW1' _).2 hR
    have e1 : r₁c ⟨_, hm⟩ = ⟨_, hmem⟩ := Subtype.ext hx
    show r' (r₁c _) = _
    rw [e1, hr3' _ hR hmem, residueValuationSubringResidueEquiv_res]
    rfl
  · intro x hm
    obtain ⟨y, hy⟩ := hr4₁ x (hle hm)
    have hmem : algebraMap Lb _ y ∈ W' := by
      rw [← hy]; exact residue_mem_of_mem_compositeValuationRing W₁ r₁ hk₁ W' ⟨_, hm⟩
    obtain ⟨z, hz⟩ := hr4' y hmem
    refine ⟨z, ?_⟩
    have e1 : r₁c ⟨_, hm⟩ = ⟨_, hmem⟩ := Subtype.ext hy
    show r' (r₁c _) = _
    rw [e1, hz]
  · intro z
    obtain ⟨y, hmem, hz⟩ := hr5' z
    obtain ⟨x, hx1, hy⟩ := hr5₁ y
    have hm : algebraMap L _ x ∈ Wc := ⟨hx1, by rw [hy]; exact hmem⟩
    refine ⟨x, hm, ?_⟩
    have e1 : r₁c ⟨_, hm⟩ = ⟨_, hmem⟩ := Subtype.ext hy
    show r' (r₁c _) = _
    rw [e1, hz]
  · intro σ a hm
    have hm1 := hle hm
    have hx := hb1₁ σ ⟨a, hle a.2⟩ hm1
    have hmem : β₁ σ (r₁c a) ∈ W' := by
      rw [r₁c_val, ← hx]; exact residue_mem_of_mem_compositeValuationRing W₁ r₁ hk₁ W' ⟨_, hm⟩
    have e1 : r₁c ⟨σ a, hm⟩ = ⟨_, hmem⟩ := Subtype.ext hx
    show r' (r₁c _) = β' (β₁ σ) (r' (r₁c a))
    rw [e1, hb1' (β₁ σ) (r₁c a) hmem]
  · intro i Wp hWp
    obtain ⟨Wq, hq, hst⟩ := hb2₁ i Wp hWp
    obtain ⟨Wr, hr, hst'⟩ := hb2' i Wq hq
    refine ⟨Wr, hr, ?_⟩
    rw [← hst', ← hst, Subgroup.map_map]
    rfl

end G
end PadicSections
