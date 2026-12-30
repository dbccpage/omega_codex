import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Uniformizer

namespace PadicSections
namespace G

open PadicSections.B

theorem comap_valuation_isEquiv {E T : Type} [Field E] [Field T] (ι : E →+* T) (W : ValuationSubring T) :
    (W.comap ι).valuation.IsEquiv (W.valuation.comap ι) := by
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
  ext x
  rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, Valuation.comap_apply,
    ValuationSubring.valuation_le_one_iff]

theorem comap_valuation_lt_one_iff₁₆ {E T : Type} [Field E] [Field T] (ι : E →+* T) (W : ValuationSubring T)
    (a : E) : (W.comap ι).valuation a < 1 ↔ W.valuation (ι a) < 1 := by
  exact (Valuation.isEquiv_iff_val_lt_one.1 (comap_valuation_isEquiv ι W)).trans Iff.rfl

theorem valuation_comap_eq_zpow_iff {E T : Type} [Field E] [Field T] (ι : E →+* T) (W : ValuationSubring T)
    (a b : E) (j : ℤ) :
    (W.comap ι).valuation a = (W.comap ι).valuation b ^ j ↔ W.valuation (ι a) = W.valuation (ι b) ^ j := by
  rw [← map_zpow₀, (comap_valuation_isEquiv ι W).eq_iff, Valuation.comap_apply, Valuation.comap_apply,
    map_zpow₀, map_zpow₀]

theorem exists_uniformizer_layer_in_overfield {k L T : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra L T]
    [IsAlgClosed k] (hL : IsFunField k L) (W : ValuationSubring T) (hW : W ≠ ⊤)
    (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W) (V : HPlace k L)
    (hV : W.comap (algebraMap L T) = V.1) {t : L} (ht : IsUnif V t) (K : IntermediateField L T)
    [FiniteDimensional L K] [IsGalois L K] :
    ∃ π : T, π ∈ K ∧ π ≠ 0 ∧ W.valuation π < 1 ∧
      (∀ y ∈ K, y ≠ 0 → ∃ j : ℤ, W.valuation y = W.valuation π ^ j) ∧
      W.valuation (algebraMap L T t) =
        W.valuation π ^ Nat.card (valuationDecompositionGroup (F' := L) (W.comap (algebraMap K T))) ∧
      (∀ w ∈ K, w ∈ W → ∃ c : k, W.valuation (w - algebraMap L T (algebraMap k L c)) < 1) := by
  letI : Algebra k K := ((algebraMap L K).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set ι : K →+* T := algebraMap K T
  have hι : ∀ x : L, ι (algebraMap L K x) = algebraMap L T x := fun x =>
    (IsScalarTower.algebraMap_apply L K T x).symm
  have hkK : ∀ c : k, algebraMap k K c ∈ W.comap ι := fun c => by
    rw [ValuationSubring.mem_comap]
    exact (hι _) ▸ hk c
  have hVK : (W.comap ι).comap (algebraMap L K) = V.1 := by
    rw [← hV]; ext x
    simp only [ValuationSubring.mem_comap, hι]
  have hWK : W.comap ι ≠ ⊤ := by
    intro h
    apply V.2.2
    rw [← hVK, h]
    ext x; simp
  obtain ⟨π, hπ0, hπ1, hval, ht', hres⟩ := exists_uniformizer_pow_card_decomposition hL (W.comap ι) hWK hkK V hVK ht
  refine ⟨ι π, π.2, ?_, ?_, fun y hy hy0 => ?_, ?_, fun w hw hwW => ?_⟩
  · exact (map_ne_zero ι).2 hπ0
  · exact (comap_valuation_lt_one_iff₁₆ ι W π).1 hπ1
  · have hy0' : (⟨y, hy⟩ : K) ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
    obtain ⟨j, hj⟩ := hval _ hy0'
    exact ⟨j, (valuation_comap_eq_zpow_iff ι W _ _ j).1 hj⟩
  · have := (valuation_comap_eq_zpow_iff ι W (algebraMap L K t) π
      (Nat.card (valuationDecompositionGroup (F' := L) (W.comap ι)) : ℤ)).1 (by rw [zpow_natCast]; exact ht')
    rw [hι, zpow_natCast] at this
    exact this
  · obtain ⟨c, hc⟩ := hres ⟨w, hw⟩ (by rw [ValuationSubring.mem_comap]; exact hwW)
    refine ⟨c, ?_⟩
    have := (comap_valuation_lt_one_iff₁₆ ι W _).1 hc
    rw [map_sub] at this
    exact this

end G
end PadicSections
