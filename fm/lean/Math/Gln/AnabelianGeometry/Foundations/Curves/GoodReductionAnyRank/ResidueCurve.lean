import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.CompositionDefs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.QuotientValuationRing

noncomputable section

namespace PadicSections
namespace G

open B

theorem inertiaCondition_residue_curve_holds : InertiaConditionResidueCurve := by
  intro l n k₁ L A _ _ _ _ _ S O O₁ h W₁ hW1 hW2 Lb Ab _ _ _ _ Sb r₁ hk hr3 be hb1 hb2 hInO w' hw' σ' hσk hσi
  obtain ⟨σ, rfl⟩ := be.surjective σ'
  have hkeep1 : ∀ (τ : towerGaloisGroup₂ k₁ L A l (Set.range S)) y, τ y ∈ W₁ ↔ y ∈ W₁ := by
    intro τ y
    have e0 := hW2 τ.toRingEquiv
      ⟨fun x => ⟨x, τ.commutes x⟩, fun c => ⟨c, τ.commutes _, Iff.rfl⟩⟩
      ⟨fun x => ⟨x, τ.symm.commutes x⟩, fun c => ⟨c, τ.symm.commutes _, Iff.rfl⟩⟩
    have e1 := SetLike.ext_iff.1 e0 y
    rw [ValuationSubring.mem_comap] at e1
    exact e1
  let w := CompositeValuationRing W₁ r₁ hk w'
  have hwk : ∀ y, σ y ∈ w ↔ y ∈ w := by
    intro y
    by_cases hy : y ∈ W₁
    · have hy' := (hkeep1 σ y).2 hy
      rw [mem_compositeValuationRing_iff W₁ r₁ hk w' _ hy', mem_compositeValuationRing_iff W₁ r₁ hk w' _ hy,
        hb1 σ ⟨y, hy⟩ hy', hσk]
    · have hy' : σ y ∉ W₁ := fun h' => hy ((hkeep1 σ y).1 h')
      exact ⟨fun ⟨h1, _⟩ => absurd h1 hy', fun ⟨h1, _⟩ => absurd h1 hy⟩
  have hwi : ∀ y ∈ w, w.valuation (σ y - y) < 1 := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hy' : σ y ∈ w := (hwk y).2 ⟨hy1, hy2⟩
    have hd : σ y - y ∈ w := sub_mem hy' ⟨hy1, hy2⟩
    have e0 := compositeValuationRing_valuation_lt_one_iff W₁ r₁ hk w' ⟨σ y - y, hd⟩
    refine e0.2 ?_
    have hσ1 := (hkeep1 σ y).2 hy1
    have e2 : (⟨σ y - y, compositeValuationRing_le W₁ r₁ hk w' hd⟩ : W₁) = ⟨σ y, hσ1⟩ - ⟨y, hy1⟩ :=
      Subtype.ext rfl
    show w'.valuation (r₁ ⟨σ y - y, _⟩) < 1
    rw [e2, map_sub, hb1 σ ⟨y, hy1⟩ hσ1]
    exact hσi _ hy2
  have hwO : ∀ c : k₁, algebraMap L _ (algebraMap k₁ L c) ∈ w ↔ c ∈ O := by
    intro c
    constructor
    · rintro ⟨hm, hm'⟩
      have hc1 := (hW1 c).1 hm
      rw [hr3 c hc1 hm, hw'] at hm'
      exact (residue_mem_residueValuationSubringOfLe_iff h ⟨c, hc1⟩).1 hm'
    · intro hc
      have hc1 := h hc
      have hm := (hW1 c).2 hc1
      refine ⟨hm, ?_⟩
      rw [hr3 c hc1 hm, hw']
      exact (residue_mem_residueValuationSubringOfLe_iff h ⟨c, hc1⟩).2 hc
  rcases hInO w hwO σ hwk hwi with h1 | ⟨W, ⟨V, ⟨i, rfl⟩, hV⟩, hσW⟩
  · left; rw [h1, map_one]
  · have hov : twOverSet k₁ L {S i} _ W.1 := ⟨S i, Set.mem_singleton _, hV⟩
    obtain ⟨Wq, hq, hst⟩ := hb2 i W hov
    right
    refine ⟨Wq, ?_, ?_⟩
    · obtain ⟨V', hV', hVe⟩ := hq
      rw [Set.mem_singleton_iff] at hV'
      subst hV'
      exact ⟨Sb i, ⟨i, rfl⟩, hVe⟩
    · rw [← hst]; exact ⟨σ, hσW, rfl⟩

end G
end PadicSections
