import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cocycle.Differences
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem co_A_mul (hP : PolynomialFunctionStatement p) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {R : ℕ} {b : Fin R → (⊤ : Subgroup F)}
    {μ : F → List (Fin R) → ℤ_[p]} (hPr : ProP p F) (hF : IsFreeProPBasis p ⊤ R b) (hM : IsMagnusSeries₂ p b μ)
    (t t' : MulAut F) (ht : Continuous t) (w w'' : List (Fin R)) :
    AA p b μ (t * t') w w'' = ∑ w' : W0 R w.length, AA p b μ t w w'.1 * AA p b μ t' w'.1 w'' := by
  have hexp : ∀ y, μ (t y) w = ∑ w' : W0 R w.length, AA p b μ t w w'.1 * μ y w'.1 := by
    intro y
    have e := (hP.2 F R b μ hPr hF hM).2 ℤ_[p] (RingHom.id _) continuous_id w.length
      (fun y => μ (t y) w) ((hM.1 w).comp ht) ?_ y
    · rw [e]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [co_dif_hom t _ (fun z => μ z w), mul_comm]
      rfl
    · intro w' hw'
      rw [co_dif_hom t _ (fun z => μ z w)]
      exact co_A_lt p hP.1 hM t w w' hw'
  have e1 : AA p b μ (t * t') w w'' = dif ((bw b w'').map t') (fun y => μ (t y) w) := by
    rw [co_dif_hom t _ (fun z => μ z w), List.map_map]
    rfl
  rw [e1, funext hexp, co_dif_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [co_dif_smul]
  rfl
end
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
