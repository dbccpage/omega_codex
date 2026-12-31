import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.FrobeniusConjugation

noncomputable section

namespace PadicSections
namespace G
namespace Fin0SqCan

open B HR GenusZeroSpecialisation ValuationSubringComparison

theorem conj_can {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S)
    (hf : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y)
    (hb : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (hcs) (W : towerPlace k L A l S) (V : HPlace k L) (hV : W.1.comap (algebraMap L _) = V.1)
    (si si2 : towerGaloisGroup₂ k L A l S) (hc : twIsConj ph si si2) (m : ℕ) (ze ze' : k)
    (hze : ph (algebraMap L _ (algebraMap k L ze)) = algebraMap L _ (algebraMap k L ze'))
    (h : FrattiniFrame.IsCanonicalGeneratorAtLevel l m ze W si) : FrattiniFrame.IsCanonicalGeneratorAtLevel l m ze' (PlaceImageUnderTowerAut.push ph hcs W) si2 := by
  choose ψ' hψ' using hb
  choose ψ hψ using hf
  have hinj : Function.Injective (algebraMap L (twT k L A l S)) := (algebraMap L _).injective
  have hψψ : ∀ r, ψ' (ψ r) = r := fun r => hinj (by rw [← hψ', ← hψ, RingEquiv.symm_apply_apply])
  have h1 : ψ' 1 = 1 := hinj (by rw [← hψ', map_one, map_one])
  refine ⟨fun x => ?_, ?_⟩
  · rw [PlaceImageUnderTowerAut.push_val, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    change ph.symm (si2 x) ∈ W.1 ↔ ph.symm x ∈ W.1
    rw [hc x, RingEquiv.symm_apply_apply]
    exact h.1 _
  intro V2 hV2 t2 ht2 m' y hy hv
  have K : ∀ a b : L, V2.1.valuation a ≤ V2.1.valuation b ↔
      V.1.valuation (ψ' a) ≤ V.1.valuation (ψ' b) := by
    intro a b
    rw [← hV2, PlaceImageUnderTowerAut.push_val, tr, tr, ← hV, tr]
    change W.1.valuation (ph.symm _) ≤ W.1.valuation (ph.symm _) ↔ _
    rw [hψ', hψ']
  have lt1 : ∀ a : L, V2.1.valuation a < 1 ↔ V.1.valuation (ψ' a) < 1 := by
    intro a
    have := K 1 a
    rw [map_one, h1, map_one] at this
    rw [← not_le, ← not_le, this]
  have ht' : IsUnif V (ψ' t2) := by
    refine ⟨(lt1 t2).1 ht2.1, fun a' ha' => ?_⟩
    have := (K (ψ a') t2).1 (ht2.2 (ψ a') ((lt1 _).2 (by rwa [hψψ])))
    rwa [hψψ] at this
  have hy' : ph.symm y ≠ 0 := (map_ne_zero ph.symm).2 hy
  have hv' : W.1.valuation ((ph.symm y) ^ (l ^ m) * algebraMap L _ (ψ' t2) ^ (-m')) = 1 := by
    rw [PlaceImageUnderTowerAut.push_val, valuation_comap_eq_one_iff₆] at hv
    change W.1.valuation (ph.symm _) = 1 at hv
    rwa [map_mul, map_pow, map_zpow₀, hψ'] at hv
  have key := h.2 V hV (ψ' t2) ht' m' (ph.symm y) hy' hv'
  rw [PlaceImageUnderTowerAut.push_val, valuation_comap_lt_one_iff₂₀]
  change W.1.valuation (ph.symm _) < 1
  have hz : ph.symm (algebraMap L _ (algebraMap k L ze')) = algebraMap L _ (algebraMap k L ze) := by
    rw [RingEquiv.symm_apply_eq, hze]
  rw [map_sub, map_div₀, map_zpow₀, hz]
  have e : ph.symm (si2 y) = si (ph.symm y) := by rw [hc y, RingEquiv.symm_apply_apply]
  rw [e]
  exact key

theorem push_over {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k} (ph : MarkedLineTower l a ≃+* MarkedLineTower l a)
    (h1 : FixesLineCoordinate l a ph)
    (hf : ∀ r : RatFunc k, ∃ y : RatFunc k,
      ph (algebraMap (RatFunc k) (MarkedLineTower l a) r) = algebraMap (RatFunc k) (MarkedLineTower l a) y)
    (hcs : ∀ c : k, ∃ c' : k, ph.symm (algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) c)) =
      algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) c'))
    (c : k) (hc : ph (cM l a c) = cM l a c)
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) (hW : GenusZeroSpecialisation.Over l a (some c) W) :
    GenusZeroSpecialisation.Over l a (some c) (PlaceImageUnderTowerAut.push ph hcs W) := by
  obtain ⟨V, hVS, hV⟩ := hW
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
  change ((PlaceImageUnderTowerAut.push ph hcs W).1.comap (algebraMap (RatFunc k) (MarkedLineTower l a))).valuation
    (RatFunc.X - algebraMap k (RatFunc k) c) < 1
  rw [valuation_comap_lt_one_iff₂₀, PlaceImageUnderTowerAut.push_val, valuation_comap_lt_one_iff₂₀]
  change W.1.valuation (ph.symm _) < 1
  have e : ph.symm (algebraMap (RatFunc k) (MarkedLineTower l a) (RatFunc.X - algebraMap k (RatFunc k) c)) =
      algebraMap (RatFunc k) (MarkedLineTower l a) (RatFunc.X - algebraMap k (RatFunc k) c) := by
    rw [RingEquiv.symm_apply_eq]
    simp only [map_sub]
    rw [show ph (algebraMap (RatFunc k) (MarkedLineTower l a) RatFunc.X) = algebraMap (RatFunc k) (MarkedLineTower l a) RatFunc.X
      from h1, show ph (algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) c)) =
      algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) c) from hc]
  rw [e]
  have hx := hVS
  change V.1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1 at hx
  rw [← hV, valuation_comap_lt_one_iff₂₀] at hx
  exact hx

end Fin0SqCan
end G
end PadicSections
