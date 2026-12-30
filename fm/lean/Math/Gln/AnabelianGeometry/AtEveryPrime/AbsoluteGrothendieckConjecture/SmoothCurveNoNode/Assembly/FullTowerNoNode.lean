import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Assembly.FullTowerNoNode
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Main

namespace AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tower_field_trdeg_eq_one_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) : Algebra.trdeg (Qb p) T.KK = 1 := by
  have : Algebra.IsAlgebraic (RatFunc (Qb p)) T.KK := ⟨fun z => by
    obtain ⟨V, h1, h2⟩ := (GA.gal_main_atEveryPrime (p := p) X A T ⊤ isOpen_univ).2.2.2.2.1 z
    have := (GA.gal_main_atEveryPrime (p := p) X A T V h1).1
    exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨z, h2⟩ : T.M V))⟩
  exact trdeg_eq_one_of_isAlgebraic_ratFunc

theorem no_node_of_contains_full_tower_atEveryPrime : Fin_Cut_atEveryPrime p := by
  rintro X A T T' θ hF hθ ⟨O, d, hd, hc⟩
  let O1 : Place (Qb p) T.KK := ⟨O.1.comap θ.toRingHom, fun s => by
    show θ _ ∈ O.1
    rw [θ.commutes]
    exact O.2.1 s, fun e => O.2.2 (valuationSubring_eq_top_of_trdeg_eq_one θ (tower_field_trdeg_eq_one_atEveryPrime T) (tower_field_trdeg_eq_one_atEveryPrime T') O.1 fun z => by
      have : z ∈ O.1.comap θ.toRingHom := by
        rw [e]
        exact ValuationSubring.mem_top _
      exact this)⟩
  have hm : T.MapsPlaceTo₃ d O1 O1 := ⟨show SemidirectProduct.inl d ∈ T.E from hF.1 ▸ Subgroup.mem_top _, fun z => by
    show θ z ∈ O.1 ↔ θ (T.a d z) ∈ O.1
    rw [hθ d hd.1]
    exact hd.2 _⟩
  rcases hF.2.2.2 O1 with h1 | ⟨c, t, h1⟩
  · exact hc ⟨⟨0, X.hyp.2.1.1⟩, 1, by rw [h1 d hm]; exact Subgroup.one_mem _⟩
  · exact hc ⟨c, t, (h1 d).1 hm⟩

end

end AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
