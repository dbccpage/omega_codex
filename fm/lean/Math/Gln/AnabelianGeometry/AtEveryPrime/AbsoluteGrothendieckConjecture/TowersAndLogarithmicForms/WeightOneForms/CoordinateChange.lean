import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.CoordinateChange
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem om_logFormPullbackAt_cxT_atEveryPrime (hP : Pnt_Cut_atEveryPrime p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (x' : T.KK)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) (hx' : Dx x' ≠ 0) (Q : Set X.F) {h m : ℕ}
    (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK)
    (hD : LogFormPullbackAt p x' T.a Q c P a g) : LogFormPullbackAt p T.x T.a Q c P a (fun i => g i * Dx x') := by
  refine logFormPullbackAt_coordinate_change T.x x' (Dx x') T.a Q c P a g ?_ hD
  intro n G io hs hx L x0 F hL D hxL hD1
  obtain ⟨-, hP2⟩ := hP X A T
  obtain ⟨-, hP3⟩ := hP2 n G io hs hx
  obtain ⟨-, hB, -, -⟩ := hP3 L x0 F hL D hxL hD1
  obtain ⟨L', x1, F', hL', D', hLL, hB', hD', hag⟩ := hB {x'}
  have hxL' : io T.x ∈ L' := hLL hxL
  obtain ⟨⟨k0, hk0⟩, -, -, hch⟩ := hP3 L' x1 F' hL' D' hxL' hD'
  have hx'L : io x' ∈ L' := hB' x' (Finset.mem_singleton_self _)
  refine ⟨L', x1, F', hL', D', hx'L, fun hC => ?_, hD', fun k => ?_⟩
  · have e := hch Dx hDx x' hx'L k0
    have h0 : D' k0 (io x') = 0 := (hD' k0).2.2.2.1 _ hC
    rw [h0] at e
    have : io (Dx x') = 0 := by
      rcases mul_eq_zero.1 e.symm with h | h
      · exact h
      · exact absurd h hk0
    exact hx' ((map_eq_zero io).1 this)
  · rw [hch Dx hDx x' hx'L k, hag k _ hxL]

end

end AbsoluteGrothendieck.CrossedProductTowers.OM
