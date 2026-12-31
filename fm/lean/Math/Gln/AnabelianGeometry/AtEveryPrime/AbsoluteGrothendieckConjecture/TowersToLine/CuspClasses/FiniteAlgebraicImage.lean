import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FiniteAlgebraicImage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormKillingGenerator


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem mem_WW_zero_of_om_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (hnb : ∀ (O : Place (Qb p) T.KK) (d : X.F), T.MapsPlaceTo₃ d O O → d = 1)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) [FiniteDimensional (RatFunc (Qb p)) (T.M V)] {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {g : T.M V} (hg : T.IsFormOfHomomorphism V w g) : g ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V)) := by
  refine mem_WW_zero_of_div_dx_mem g fun b t ht => ?_
  obtain ⟨O, hO⟩ := valuationRingExtends_holds _ _ (algebraMap (T.M V) T.KK) b.1
  let O' : Place (Qb p) T.KK := ⟨O, fun c => by
    have := b.2.1 c
    rw [← hO] at this
    exact this, fun h1 => b.2.2 (by rw [← hO, h1]; rfl)⟩
  obtain ⟨ν, hν, -⟩ := ((h.gal X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O').2
  have h1 : ν = 1 := hnb O' ν ((hν.1 ν).mp (self_cyc ν)).2
  refine (value_at_generator_eq_zero_iff_regular₂_atEveryPrime h.gal h.om T hV hw hg (O := O') hO hν ht).2.1.mp ?_
  have h2 := hw.2.1 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h2
  rw [h1]
  exact left_eq_add.mp h2

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
