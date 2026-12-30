import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.ValuationComparison

noncomputable section

namespace PadicSections
namespace G
namespace PlaceImageUnderTowerAut

open B ValuationSubringComparison

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {l : ℕ} {S : Set (HPlace k L)}

def push (ph : twT k L A l S ≃+* twT k L A l S)
    (hcs : ∀ c : k, ∃ c' : k, ph.symm (algebraMap L _ (algebraMap k L c)) =
      algebraMap L _ (algebraMap k L c')) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap ph.symm.toRingHom, fun h => W.2.1 (by
      rw [eq_top_iff]
      intro x _
      have : ph x ∈ W.1.comap ph.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      simpa using this),
    fun c => by
      obtain ⟨c', h⟩ := hcs c
      rw [ValuationSubring.mem_comap]
      change ph.symm _ ∈ W.1
      rw [h]; exact W.2.2 c'⟩

theorem push_val (ph : twT k L A l S ≃+* twT k L A l S) (hcs) (W : towerPlace k L A l S) :
    (push ph hcs W).1 = W.1.comap ph.symm.toRingHom := rfl

theorem conj_can (ph : twT k L A l S ≃+* twT k L A l S) (Q : ℕ)
    (hf : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y)
    (hb : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (hQ : ∀ c : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L (c ^ Q)))
    (hcs) (W : towerPlace k L A l S) (V : HPlace k L) (hV : W.1.comap (algebraMap L _) = V.1)
    (si si2 : towerGaloisGroup₂ k L A l S) (hc : twIsConj ph si si2) (m : ℕ) (ze : k)
    (h : FrattiniFrame.IsCanonicalGeneratorAtLevel l m ze W si) : FrattiniFrame.IsCanonicalGeneratorAtLevel l m (ze ^ Q) (push ph hcs W) si2 := by
  choose ψ' hψ' using hb
  choose ψ hψ using hf
  have hinj : Function.Injective (algebraMap L (twT k L A l S)) := (algebraMap L _).injective
  have hψψ : ∀ r, ψ' (ψ r) = r := fun r => hinj (by rw [← hψ', ← hψ, RingEquiv.symm_apply_apply])
  have h1 : ψ' 1 = 1 := hinj (by rw [← hψ', map_one, map_one])
  refine ⟨fun x => ?_, ?_⟩
  · rw [push_val, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    change ph.symm (si2 x) ∈ W.1 ↔ ph.symm x ∈ W.1
    rw [hc x, RingEquiv.symm_apply_apply]
    exact h.1 _
  intro V2 hV2 t2 ht2 m' y hy hv
  have K : ∀ a b : L, V2.1.valuation a ≤ V2.1.valuation b ↔ V.1.valuation (ψ' a) ≤ V.1.valuation (ψ' b) := by
    intro a b
    rw [← hV2, push_val, tr, tr, ← hV, tr]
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
    rw [push_val, valuation_comap_eq_one_iff₆] at hv
    change W.1.valuation (ph.symm _) = 1 at hv
    rwa [map_mul, map_pow, map_zpow₀, hψ'] at hv
  have key := h.2 V hV (ψ' t2) ht' m' (ph.symm y) hy' hv'
  rw [push_val, valuation_comap_lt_one_iff₂₀]
  change W.1.valuation (ph.symm _) < 1
  have hz : ph.symm (algebraMap L _ (algebraMap k L (ze ^ Q))) = algebraMap L _ (algebraMap k L ze) := by
    rw [RingEquiv.symm_apply_eq, hQ]
  rw [map_sub, map_div₀, map_zpow₀, hz]
  have e : ph.symm (si2 y) = si (ph.symm y) := by rw [hc y, RingEquiv.symm_apply_apply]
  rw [e]
  exact key

end PlaceImageUnderTowerAut
end G
end PadicSections
