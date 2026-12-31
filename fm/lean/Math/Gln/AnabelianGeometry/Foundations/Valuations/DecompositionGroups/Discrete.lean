import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.DiscreteStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.NonconstantHasPlace

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open RamifiedWittVectors

theorem comap_valuation_le_iff₃ {E L : Type} [Field E] [Field L] [Algebra E L] (w : ValuationSubring L) {x y : E}
    (hy : y ≠ 0) : (w.comap (algebraMap E L)).valuation x ≤ (w.comap (algebraMap E L)).valuation y ↔
      w.valuation (algebraMap E L x) ≤ w.valuation (algebraMap E L y) := by
  have hy' : algebraMap E L y ≠ 0 := (map_ne_zero _).2 hy
  have h1 : (w.comap (algebraMap E L)).valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h2 : w.valuation (algebraMap E L y) ≠ 0 := (Valuation.ne_zero_iff _).2 hy'
  rw [← div_le_one₀ (zero_lt_iff.2 h1), ← div_le_one₀ (zero_lt_iff.2 h2), ← map_div₀, ← map_div₀,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← map_div₀]
  rfl

theorem comap_valuation_eq_iff₃ {E L : Type} [Field E] [Field L] [Algebra E L] (w : ValuationSubring L) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) : (w.comap (algebraMap E L)).valuation x = (w.comap (algebraMap E L)).valuation y ↔
      w.valuation (algebraMap E L x) = w.valuation (algebraMap E L y) := by
  rw [le_antisymm_iff, le_antisymm_iff, comap_valuation_le_iff₃ w hy, comap_valuation_le_iff₃ w hx]

theorem exists_uniformizer_of_finiteDimensional {p : ℕ} [Fact p.Prime] {ka K : Type} [Field ka] [Finite ka] [Field K] [CharP K p]
    [Algebra ka K] (hK : B.IsFunField ka K) (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤)
    (F : IntermediateField K (HE.Cl K)) (hF : FiniteDimensional K F) : ∃ u, IsUniformiserOfSubfield F.toSubfield w u := by
  have : CharP ka p := (algebraMap ka K).charP (algebraMap ka K).injective p
  obtain ⟨k, _, _, _, _, hkF⟩ := FiniteExtensionFunctionField.funField p ka K hK F hF
  have : Algebra.IsAlgebraic F (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) F
  have hvt : w.comap (algebraMap F (HE.Cl K)) ≠ ⊤ := fun h => hw (valuationSubring_eq_top_of_comap_eq_top₄ (E := F) w h)
  obtain ⟨t, ht1, ht0, htm⟩ := Hzk.exists_valuation_eq_zpow₃ hkF _ hvt
  have ht0' : t ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  refine ⟨(t : HE.Cl K), t.2, by simpa using ht0', ?_, ?_⟩
  · have h := mt (comap_valuation_le_iff₃ w (x := (1 : F)) ht0').2
    simp only [map_one, not_le] at h
    exact h ht1
  · intro x hx hx0
    let xF : F := ⟨x, hx⟩
    have hxF : xF ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    obtain ⟨m, hm⟩ := htm xF hxF
    refine ⟨m, ?_⟩
    rw [← map_zpow₀] at hm
    have := (comap_valuation_eq_iff₃ w hxF (zpow_ne_zero m ht0')).1 hm
    simpa [xF, map_zpow₀] using this

end AffineCurveCorrespondences
end G
end PadicSections
