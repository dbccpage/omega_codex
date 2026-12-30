import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Multiplicative MulAut
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem mul_inv_mem_inner_of_one {a b : Multiplicative ℤ_[p] →* MulAut Y.Q} (ca : Continuous fun z : Multiplicative ℤ_[p] × Y.Q => a z.1 z.2) (cb : Continuous fun z : Multiplicative ℤ_[p] × Y.Q => b z.1 z.2) (h : a (.ofAdd 1) * (b (.ofAdd 1))⁻¹ ∈ In Y) (z) : a z * (b z)⁻¹ ∈ In Y := by
  have key : ∀ z : ℤ_[p], ∃ x, ∀ y, a (ofAdd z) y = x * b (ofAdd z) y * x⁻¹ := fun z => PadicInt.denseRange_natCast.induction_on z (by
    convert isClosedMap_fst_of_compactSpace (⋂ y, {w : ℤ_[p] × Y.Q | a (ofAdd w.1) y = w.2 * b (ofAdd w.1) y * w.2⁻¹}) (isClosed_iInter fun y => ?_) using 1
    · ext e; simp
    exact isClosed_eq (ca.comp ((continuous_ofAdd.comp continuous_fst).prodMk continuous_const))
      ((continuous_snd.mul (cb.comp ((continuous_ofAdd.comp continuous_fst).prodMk continuous_const))).mul continuous_snd.inv)) fun n => by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n i =>
      obtain ⟨x, i⟩ := i
      obtain ⟨c, hc⟩ := h
      refine ⟨x * b (ofAdd (n : ℤ_[p])) c, fun y => ?_⟩
      have h1 : a (ofAdd 1) y = c * b (ofAdd 1) y * c⁻¹ := by simpa using (DFunLike.congr_fun hc (b (ofAdd 1) y)).symm
      rw [Nat.cast_succ, ofAdd_add, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, h1, i]
      simp [mul_assoc]
  obtain ⟨x, e⟩ := key z.toAdd
  exact ⟨x, MulEquiv.ext fun y => by simpa using (e ((b z)⁻¹ y)).symm⟩
end ProPGrothendieck.SO.A.B
