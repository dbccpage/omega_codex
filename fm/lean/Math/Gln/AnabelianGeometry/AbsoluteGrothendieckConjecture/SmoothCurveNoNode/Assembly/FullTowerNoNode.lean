import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NormalisesCuspGroup

namespace AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section

theorem trdeg_eq_one_of_isAlgebraic_ratFunc {k L : Type} [Field k] [Field L] [Algebra (RatFunc k) L] [Algebra k L]
    [IsScalarTower k (RatFunc k) L] [Algebra.IsAlgebraic (RatFunc k) L] : Algebra.trdeg k L = 1 := by
  have : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial k))
  rw [← trdeg_add_eq k (RatFunc k) (A := L), ← trdeg_add_eq k (Polynomial k) (A := RatFunc k),
    Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero, add_zero, add_zero]

theorem valuationSubring_eq_top_of_trdeg_eq_one {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (θ : K →ₐ[k] L)
    (h1 : Algebra.trdeg k K = 1) (h2 : Algebra.trdeg k L = 1) (O : ValuationSubring L) (h : ∀ z : K, θ z ∈ O) :
    O = ⊤ := by
  let _ : Algebra K L := θ.toRingHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun c => (θ.commutes c).symm
  have h3 := trdeg_add_eq k K (A := L)
  rw [h1, h2, add_comm] at h3
  have : Algebra.IsAlgebraic K L := trdeg_eq_zero_iff.1 (Cardinal.add_one_inj.1 (h3.trans (zero_add 1).symm))
  let _ : Algebra K O := (θ.toRingHom.codRestrict O.toSubring h).toAlgebra
  have : IsScalarTower K O L := IsScalarTower.of_algebraMap_eq fun c => rfl
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := L)).1
    (Algebra.IsIntegral.isIntegral (R := K) z).tower_top
  exact y.2

variable {p : ℕ} [Fact p.Prime]

theorem tower_field_trdeg_eq_one {X : Ctx p} {A : Arith X} (T : Pre0 A) : Algebra.trdeg (Qb p) T.KK = 1 := by
  have : Algebra.IsAlgebraic (RatFunc (Qb p)) T.KK := ⟨fun z => by
    obtain ⟨V, h1, h2⟩ := (GA.gal_main (p := p) X A T ⊤ isOpen_univ).2.2.2.2.1 z
    have := (GA.gal_main (p := p) X A T V h1).1
    exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨z, h2⟩ : T.M V))⟩
  exact trdeg_eq_one_of_isAlgebraic_ratFunc

theorem no_node_of_contains_full_tower : Fin_Cut p := by
  rintro X A T T' θ hF hθ ⟨O, d, hd, hc⟩
  let O1 : Place (Qb p) T.KK := ⟨O.1.comap θ.toRingHom, fun s => by
    show θ _ ∈ O.1
    rw [θ.commutes]
    exact O.2.1 s, fun e => O.2.2 (valuationSubring_eq_top_of_trdeg_eq_one θ (tower_field_trdeg_eq_one T) (tower_field_trdeg_eq_one T') O.1 fun z => by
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
