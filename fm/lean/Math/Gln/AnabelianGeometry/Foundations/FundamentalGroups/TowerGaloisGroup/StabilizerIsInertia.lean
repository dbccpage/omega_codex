import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.AlgebraicResidues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.PlacesAndDivisors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_comap_lt_one_iff₁₆ {K E : Type} [Field K] [Field E] (f : K →+* E)
    (W : ValuationSubring E) (y : K) :
    (W.comap f).valuation y < 1 ↔ W.valuation (f y) < 1 := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hy' : f y ≠ 0 := (_root_.map_ne_zero f).2 hy
    rw [valuation_lt_one_iff_inv_notMem₁₀ _ hy, valuation_lt_one_iff_inv_notMem₁₀ _ hy', ValuationSubring.mem_comap, map_inv₀]

theorem valuation_map_lt_one_of_stabilizes {E F : Type} [Field E] [Field F] [Algebra F E] (W : ValuationSubring E)
    (σ : E ≃ₐ[F] E) (hσ : ∀ a, σ a ∈ W ↔ a ∈ W) {x : E} (hx : W.valuation x < 1) :
    W.valuation (σ x) < 1 := by
  by_cases h0 : x = 0
  · subst h0; simp
  · have h0' : σ x ≠ 0 := (_root_.map_ne_zero σ).2 h0
    rw [valuation_lt_one_iff_inv_notMem₁₀ _ h0] at hx
    rw [valuation_lt_one_iff_inv_notMem₁₀ _ h0', ← map_inv₀, hσ]
    exact hx

theorem stabilizerEqInertia_holds : StabilizerEqInertia := by
  intro k L A _ _ _ _ _ l S hB W
  have : IsAlgClosed k := hB.1
  have : Algebra.IsAlgebraic L A := hB.2.2.2.1
  have : Algebra.IsAlgebraic L (twT k L A l S) :=
    ⟨fun a => IntermediateField.isAlgebraic_iff.2 (Algebra.IsAlgebraic.isAlgebraic _)⟩
  set f := algebraMap L (twT k L A l S)
  let V0 : HPlace k L := ⟨W.1.comap f, fun c => W.2.2 c, comap_ne_top_of_isAlgebraic₂ W.1 W.2.1⟩
  have hdeg : V0.deg = 1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hB.2.1 V0
  ext σ
  constructor
  · intro hσ
    refine ⟨hσ, fun a ha => ?_⟩
    have hres : ∀ x : L, W.1.valuation (f x) ≤ 1 →
        ∃ c : k, W.1.valuation (f x - f (algebraMap k L c)) < 1 := by
      intro x hx
      have hx' : x ∈ V0.1 := (W.1.valuation_le_one_iff _).1 hx
      obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_deg_one₂ V0 hdeg hx'
      refine ⟨c, ?_⟩
      have := (valuation_comap_lt_one_iff₁₆ f W.1 _).1 hc
      rwa [map_sub] at this
    obtain ⟨c, hc⟩ := towersResA_main (k := k) W.1 W.2.2 hres a
      (Algebra.IsAlgebraic.isAlgebraic a) ha
    have h1 := valuation_map_lt_one_of_stabilizes W.1 σ hσ hc
    have hcc : σ (f (algebraMap k L c)) = f (algebraMap k L c) := σ.commutes _
    rw [map_sub, hcc] at h1
    have h2 : σ a - a = (σ a - f (algebraMap k L c)) - (a - f (algebraMap k L c)) := by ring
    rw [h2]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hc)
  · intro hσ
    exact hσ.1

end G
end PadicSections

end
