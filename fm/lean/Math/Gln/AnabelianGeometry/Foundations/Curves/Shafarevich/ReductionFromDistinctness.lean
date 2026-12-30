import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.UnitAlmostEverywhere
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.NoDefect
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.RankOneClosure
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.DistinctReductionsStatement

namespace PadicSections.G.ReductionWithoutDefect
open _root_.PadicSections.B _root_.PadicSections.V _root_.PadicSections.K IsLocalRing PadicSections.G.ShafarevichCurves

theorem existsDeckMaps_of_placesReduceApart (hA : PlacesReduceApart) : AuxiliaryStatementTwo := by
  classical
  intro K _ _ L _ _ T D f V V'
  obtain ⟨Z1, hZ1⟩ : ∃ Z1 : Finset (AlgebraicClosure K), ∀ u : ValuationSubring (AlgebraicClosure K),
      (∀ z ∈ Z1, z ∈ u) → ∀ (Fb : Type) [Field Fb] [Algebra (ResidueField u) Fb]
      (G : GoodRed (AlgebraicClosure K) u L Fb), D.x ∈ G.A → (∀ i, D.om i ∈ G.A) →
      LinearIndependent (ResidueField u) (fun a : ℕ × Fin (D.m + 1) => G.red D.x ^ a.1 * G.red (D.om a.2)) →
      (f ≠ 0 → f ∈ G.A ∧ G.A.valuation f = 1) := by
    by_cases hf : f = 0
    · exact ⟨∅, fun u _ Fb _ _ G _ _ _ h => absurd hf h⟩
    · obtain ⟨Z, hZ⟩ := unit_ae D f hf
      exact ⟨Z, fun u hu Fb _ _ G hx hom hli _ => hZ u hu Fb G hx hom hli⟩
  obtain ⟨Z2, hZ2⟩ := hA K L T D V V'
  obtain ⟨Z3, hZ3⟩ : ∃ Z3 : Finset (AlgebraicClosure K), ∀ u : ValuationSubring (AlgebraicClosure K), u ≠ ⊤ →
      (∀ z ∈ Z3, z ∈ u) → ∀ (Fb : Type) (_ : Field Fb) (_ : Algebra (ResidueField u) Fb)
      (G : GoodRed (AlgebraicClosure K) u L Fb), IsReductionOfMulTable D G → Transcendental (AlgebraicClosure K) f →
      G.NoDefectBy f := by
    by_cases hc : IsFunField (AlgebraicClosure K) L ∧ Transcendental (AlgebraicClosure K) f
    · obtain ⟨hF, hft⟩ := hc
      have hf0 : f ≠ 0 := fun h => hft (by rw [h]; exact isAlgebraic_zero)
      obtain ⟨Df, hDf⟩ := (exists_isUnif_and_exists_isDivOf₂ hF).2 f hf0
      obtain ⟨Zu, hZu⟩ := unit_ae D f hf0
      let zp : HPlace (AlgebraicClosure K) L × HPlace (AlgebraicClosure K) L → Finset (AlgebraicClosure K) :=
        fun p => (hA K L T D p.1 p.2).choose
      refine ⟨Zu ∪ (Df.support ×ˢ Df.support).biUnion zp, ?_⟩
      intro u hu hZ Fb _ _ G hMd _
      have hU := hZu u (fun z hz => hZ z (Finset.mem_union_left _ hz)) Fb G hMd.2.1.1 hMd.2.2.1
        hMd.2.2.2.2.1
      refine noDefectBy_of_redAt_injective (closedRk1_of_ne_top u hu) G (noDefect_of_by G hMd.2.1) f hft hU.1 hU.2 Df hDf ?_
      intro V1 h1 V2 h2 W hW1 hW2
      exact (hA K L T D V1 V2).choose_spec u hu (fun z hz => hZ z (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨(V1, V2), Finset.mem_product.2 ⟨h1, h2⟩, hz⟩))) Fb _ _ G hMd W hW1 hW2
    · exact ⟨∅, fun u _ _ Fb _ _ G _ hft => absurd ⟨G.fun_F, hft⟩ hc⟩
  refine ⟨Z1 ∪ Z2 ∪ Z3, fun u hu hZ Fb _ _ G hMd => ⟨?_, ?_, ?_⟩⟩
  · intro hf
    exact (hZ1 u (fun z hz => hZ z (by simp [hz])) Fb G hMd.2.1.1 hMd.2.2.1 hMd.2.2.2.2.1 hf).2
  · exact hZ2 u hu (fun z hz => hZ z (by simp [hz])) Fb _ _ G hMd
  · exact hZ3 u hu (fun z hz => hZ z (by simp [hz])) Fb _ _ G hMd

end PadicSections.G.ReductionWithoutDefect
