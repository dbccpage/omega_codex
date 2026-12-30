import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.OneCusp.GeneratorUnitPower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGeneratorsUnit

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.En
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GM

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_unit_pow_eq_canonicalCuspGenerator_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (hG : GaloisTheoryStatementAtEveryPrime p) (T : PreAtEveryPrime A) (hF : T.Full) (hn : X.n = 1)
    (hx : ∀ c, X.x c ≠ 1) : ∃ la : ℤ_[p]ˣ, ∀ c, IsPadicPower₃ p (X.x c) la (CoordinateOnTheLine.canonicalCuspGeneratorAtEveryPrime hG T.toPre0AtEveryPrime hF c) := by
  let c0 : Fin X.n := ⟨0, by omega⟩
  obtain ⟨e, he, he1, -⟩ := A.marked c0
  obtain ⟨h, hh⟩ := CoordinateOnTheLine.exists_apply_ofAdd_eq_of_mem_cyc_atEveryPrime he he1 ((CoordinateOnTheLine.canonicalCuspGenerator_stab_atEveryPrime hG T.toPre0AtEveryPrime hF c0 _).1 (CoordinateOnTheLine.self_mem_cyc₅ _))
  have hu : IsUnit h := isUnit_of_mem_cyc_padic_pow e he (he1 ▸ hx c0) h (by
    rw [he1, hh]
    exact (CoordinateOnTheLine.canonicalCuspGenerator_stab_atEveryPrime hG T.toPre0AtEveryPrime hF c0 _).2 (CoordinateOnTheLine.self_mem_cyc₅ _))
  refine ⟨hu.unit, fun c => ?_⟩
  obtain rfl : c = c0 := Fin.ext (by have := c.2; show c.1 = 0; omega)
  exact ⟨e, he, he1, by rw [IsUnit.unit_spec]; exact hh⟩

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.En
