import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Conclusion.FreeSystem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.ActionOnFunctionField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.MarkedGroup

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.En
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GM
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isUnit_of_mem_cyc_padic_pow {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (hx : e (Multiplicative.ofAdd 1) ≠ 1) (h : ℤ_[p])
    (hm : e (Multiplicative.ofAdd 1) ∈ Cyc (e (Multiplicative.ofAdd h))) : IsUnit h := by
  obtain ⟨a, ha⟩ := exists_padicHom_eq_of_mem_procyclic (e.comp (GmDat.padicMulLeftHom h)) (he.comp (GmDat.continuous_padicMulLeftHom h))
    (e (Multiplicative.ofAdd h)) (by
      show e (Multiplicative.ofAdd (h * 1)) = _
      rw [mul_one]) hm
  have h1 : e (Multiplicative.ofAdd (h * a)) = e (Multiplicative.ofAdd 1) := ha
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (h * a) with hu | ⟨u, hu⟩
  · exact isUnit_of_mul_isUnit_left hu
  · have h2 := padicHom_eq_of_apply_one_eq (e.comp (GmDat.padicMulLeftHom (u : ℤ_[p]))) 1 (he.comp (GmDat.continuous_padicMulLeftHom _)) continuous_const (by
      show e (Multiplicative.ofAdd ((u : ℤ_[p]) * 1)) = 1
      rw [mul_one, hu, ofAdd_sub, map_div, h1, div_self']) ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
    have h3 : e (Multiplicative.ofAdd ((u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))) = 1 := h2
    rw [Units.mul_inv] at h3
    exact (hx h3).elim

theorem exists_unit_pow_eq_canonicalCuspGenerator {X : Ctx p} {A : Arith X} (hG : GaloisTheoryStatement p) (T : Pre A) (hF : T.Full) (hn : X.n = 1)
    (hx : ∀ c, X.x c ≠ 1) : ∃ la : ℤ_[p]ˣ, ∀ c, IsPadicPower₃ p (X.x c) la (CoordinateOnTheLine.canonicalCuspGenerator hG T.toPre0 hF c) := by
  let c0 : Fin X.n := ⟨0, by omega⟩
  obtain ⟨e, he, he1, -⟩ := A.marked c0
  obtain ⟨h, hh⟩ := CoordinateOnTheLine.exists_apply_ofAdd_eq_of_mem_cyc he he1 ((CoordinateOnTheLine.canonicalCuspGenerator_stab hG T.toPre0 hF c0 _).1 (CoordinateOnTheLine.self_mem_cyc₅ _))
  have hu : IsUnit h := isUnit_of_mem_cyc_padic_pow e he (he1 ▸ hx c0) h (by
    rw [he1, hh]
    exact (CoordinateOnTheLine.canonicalCuspGenerator_stab hG T.toPre0 hF c0 _).2 (CoordinateOnTheLine.self_mem_cyc₅ _))
  refine ⟨hu.unit, fun c => ?_⟩
  obtain rfl : c = c0 := Fin.ext (by have := c.2; show c.1 = 0; omega)
  exact ⟨e, he, he1, by rw [IsUnit.unit_spec]; exact hh⟩

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.En
