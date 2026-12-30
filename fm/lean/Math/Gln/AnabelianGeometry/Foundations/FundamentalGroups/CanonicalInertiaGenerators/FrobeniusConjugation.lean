import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionBaseChange.RelationPowers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.ValuationComparison
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Powers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.PlacePushforward

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation ValuationSubringComparison

theorem canonicalGeneratorPowConj_holds : CanonicalGeneratorPowConj := by
  intro k _ l n Q a hk hl hl0 hPt hQ ph h1 h2 z x W hW si si2 hcan hconj
  have := hk
  have hf : ∀ r : RatFunc k, ∃ y : RatFunc k,
      ph (algebraMap (RatFunc k) (MarkedLineTower l a) r) = algebraMap (RatFunc k) (MarkedLineTower l a) y :=
    PuncturedLineFrobeniusOrbits.CoverDatumTransport.keepsL ph h1 (fun c => ⟨c ^ Q, h2 c⟩)
  have hb := FrobeniusRelationPowers.keeps_symm ph Q hQ h1 h2
  have hcs : ∀ c : k, ∃ c' : k, ph.symm (algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) c)) =
      algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) c') := by
    intro c
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hQ
    refine ⟨c', ?_⟩
    rw [RingEquiv.symm_apply_eq, ← hc']
    exact (h2 c').symm
  obtain ⟨V, hVS, hV⟩ := hW
  refine ⟨fun m => CanonicalGeneratorPowers.pow_can m (z m) W si (hcan m) Q, PlaceImageUnderTowerAut.push ph hcs W, ?_,
    fun m => PlaceImageUnderTowerAut.conj_can ph Q hf hb h2 hcs W V hV si si2 hconj m (z m) (hcan m)⟩
  let V2 : HPlace k (RatFunc k) :=
    ⟨(PlaceImageUnderTowerAut.push ph hcs W).1.comap (algebraMap (RatFunc k) (MarkedLineTower l a)),
      fun c => (PlaceImageUnderTowerAut.push ph hcs W).2.2 c, fun h => V.2.2 (by
        rw [eq_top_iff]
        intro r _
        rw [← hV, ValuationSubring.mem_comap]
        obtain ⟨y, hy⟩ := hf r
        have : y ∈ (PlaceImageUnderTowerAut.push ph hcs W).1.comap (algebraMap (RatFunc k) (MarkedLineTower l a)) := by
          rw [h]; exact ValuationSubring.mem_top _
        rw [ValuationSubring.mem_comap, PlaceImageUnderTowerAut.push_val, ValuationSubring.mem_comap] at this
        change ph.symm _ ∈ W.1 at this
        rw [← hy, RingEquiv.symm_apply_apply] at this
        exact this)⟩
  refine ⟨V2, ?_, rfl⟩
  cases x with
  | none =>
    change 1 < ((PlaceImageUnderTowerAut.push ph hcs W).1.comap (algebraMap (RatFunc k) (MarkedLineTower l a))).valuation RatFunc.X
    rw [← not_le, ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
      PlaceImageUnderTowerAut.push_val, ValuationSubring.mem_comap]
    change ph.symm _ ∉ W.1
    have e : ph.symm (algebraMap (RatFunc k) (MarkedLineTower l a) RatFunc.X) = algebraMap (RatFunc k) (MarkedLineTower l a) RatFunc.X := by
      rw [RingEquiv.symm_apply_eq]; exact h1.symm
    rw [e]
    have hx := hVS
    change 1 < V.1.valuation RatFunc.X at hx
    rw [← not_le, ValuationSubring.valuation_le_one_iff, ← hV, ValuationSubring.mem_comap] at hx
    exact hx
  | some c =>
    change ((PlaceImageUnderTowerAut.push ph hcs W).1.comap (algebraMap (RatFunc k) (MarkedLineTower l a))).valuation
      (RatFunc.X - algebraMap k (RatFunc k) (c ^ Q)) < 1
    rw [valuation_comap_lt_one_iff₂₀, PlaceImageUnderTowerAut.push_val, valuation_comap_lt_one_iff₂₀]
    change W.1.valuation (ph.symm _) < 1
    have e : ph.symm (algebraMap (RatFunc k) (MarkedLineTower l a) (RatFunc.X - algebraMap k (RatFunc k) (c ^ Q))) =
        algebraMap (RatFunc k) (MarkedLineTower l a) (RatFunc.X - algebraMap k (RatFunc k) c) := by
      rw [RingEquiv.symm_apply_eq]
      simp only [map_sub]
      rw [show ph (algebraMap (RatFunc k) (MarkedLineTower l a) RatFunc.X) = algebraMap (RatFunc k) (MarkedLineTower l a) RatFunc.X
        from h1, show ph (algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) c)) =
        algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) (c ^ Q)) from h2 c]
    rw [e]
    have hx := hVS
    change V.1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1 at hx
    rw [← hV, valuation_comap_lt_one_iff₂₀] at hx
    exact hx

end G
end PadicSections
