import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ExponentCalculus.PlaceValues

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace ExtendedPointFrobenius

open SupportedGroupRingBracket BracketAtFixedPoints UnitMultisetProductFrobeniusPow PointwiseUnitMultisets PointExtensionValues

theorem div_mul_geom_sum_eq_pow_sub_one_div {p d q j : ℕ} (hp : 1 ≤ p) (hq : 0 < q) (hdv : q ∣ p ^ d - 1) :
    (p ^ d - 1) / q * ∑ i ∈ Finset.range j, (p ^ d) ^ i = (p ^ (d * j) - 1) / q := by
  have g := geo (p ^ d) j (Nat.one_le_pow _ _ hp)
  rw [← pow_mul] at g
  obtain ⟨c, hc⟩ := hdv
  rw [← g, hc, Nat.mul_div_cancel_left c hq, mul_assoc, Nat.mul_div_cancel_left _ hq]

variable (X : ExponentCalculusContext p l n π)

theorem ext_left {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (jj : ℕ)
    (y : Fin 1 → CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1) (idx : Fin (X.r₀ + N)) :
    (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t jj y).2 (Fin.castSucc idx) = t.2 idx := by
  show Fin.append t.2 y (Fin.cast (Nat.add_assoc X.r₀ N 1).symm (Fin.castSucc idx)) = t.2 idx
  rw [show Fin.cast (Nat.add_assoc X.r₀ N 1).symm (Fin.castSucc idx) = Fin.castAdd 1 idx from Fin.ext rfl,
    Fin.append_left]

theorem ext_last {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (jj : ℕ)
    (y : Fin 1 → CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1) :
    (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t jj y).2 (Fin.last (X.r₀ + N)) = y 0 := by
  show Fin.append t.2 y (Fin.cast (Nat.add_assoc X.r₀ N 1).symm (Fin.last (X.r₀ + N))) = y 0
  rw [show Fin.cast (Nat.add_assoc X.r₀ N 1).symm (Fin.last (X.r₀ + N)) = Fin.natAdd (X.r₀ + N) (0 : Fin 1)
    from Fin.ext rfl, Fin.append_right]

theorem ext_pre {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (jj : ℕ)
    (y : Fin 1 → CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1) (idx : Fin X.r₀) :
    (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t jj y).2 (Fin.castAdd (N + 1) idx) = t.2 (Fin.castAdd N idx) := by
  show Fin.append t.2 y (Fin.cast (Nat.add_assoc X.r₀ N 1).symm (Fin.castAdd (N + 1) idx)) = t.2 (Fin.castAdd N idx)
  rw [show Fin.cast (Nat.add_assoc X.r₀ N 1).symm (Fin.castAdd (N + 1) idx) = Fin.castAdd 1 (Fin.castAdd N idx)
    from Fin.ext rfl, Fin.append_left]

theorem pre_ext {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (jj : ℕ)
    (y : Fin 1 → CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1) :
    pre X (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t jj y) = ⟨⟨(pre X t).1.1, (pre X t).1.2.1 * jj, (pre X t).1.2.2⟩, (pre X t).2⟩ :=
  Sigma.ext rfl (heq_of_eq (funext fun idx => ext_pre X t jj y idx))

theorem ext_fr {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N))
    (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (y : Fin 1 → CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1)
    (idx : Fin (X.r₀ + (N + 1))) :
    (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 (phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t y)).2 idx = frA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1 t.1.2.1 ((extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y).2 idx) := by
  show Fin.append t.2 (phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t y) (Fin.cast (Nat.add_assoc X.r₀ N 1).symm idx) =
    frA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1 t.1.2.1 (Fin.append t.2 y (Fin.cast (Nat.add_assoc X.r₀ N 1).symm idx))
  generalize Fin.cast (Nat.add_assoc X.r₀ N 1).symm idx = z
  induction z using Fin.addCases with
  | left a => rw [Fin.append_left, Fin.append_left]; exact (ht.2 a).symm
  | right b => rw [Fin.append_right, Fin.append_right]; rfl

theorem definableValue_frobenius_iterate (hB : ExponentCalculusHypotheses X) {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N))
    (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (y : Fin 1 → CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1)
    (ta : (s : {s // s ∈ X.PL}) → (Fin (X.r₀ + (N + 1)) → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p)
    (hta : ta ∈ DXf X.C X.PL X.ze X.m X.b (X.r₀ + (N + 1))) (i : ℕ) :
    ta (tsub X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 ((phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ i) y)))
        (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 ((phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ i) y))) =
      ta (tsub X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) ^
        (p ^ (t.1.2.1 * i)) := by
  induction i with
  | zero => rw [pow_zero, mul_zero, pow_zero, pow_one]; rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have h := frobenius_definableValue_eq_pow (curveFamilyPointData_hyp2_of_HB X hB) (memberFrobeniusRelations_of_HB X hB) (witnessPlacesFrobeniusBijection_of_HB X hB) t.1.1 t.1.2.1 ht.1.1
      (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 ((phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ i) y)).2 (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 (phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ((phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ i) y))).2
      (ext_fr X t ht _) ta hta
    refine h.trans ?_
    have ih' : ta ⟨t.1.1.s, t.1.1.hs⟩
        (fun idx => plH X.C X.PL X.Gla X.m X.b t.1.1 ((extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 ((phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ i) y)).2 idx)) =
        ta (tsub X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) ^
          (p ^ (t.1.2.1 * i)) := ih
    rw [ih', ← pow_mul, ← pow_add, Nat.mul_succ]

end ExtendedPointFrobenius
end HR
end G
end PadicSections
