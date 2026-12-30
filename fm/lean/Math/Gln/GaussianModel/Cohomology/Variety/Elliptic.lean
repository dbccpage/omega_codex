import Gln.GaussianModel.Cohomology.Variety.ZeroCycles
import Gln.GaussianModel.Cohomology.Variety.Conormal

noncomputable section
namespace GaussianCohomology.Cubic
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace

variable {k : Type} [Field k] (W : WeierstrassCurve k) {R : Type} [OpField R] [Algebra k R]

theorem chi_origin : chi (ord R (origin W).sheaf) = 1 := by
  rw [chi_ord (origin W).over.on.coherent, Point.euler_sheaf (isMax_origin W), degree_origin]; simp

theorem twist_origin (g : (cubic W).G) : twist g (ord R (origin W).sheaf) = ord R (origin W).sheaf := (twist_ord ..).trans (ord_twist_point (isMax_origin W) g)

variable [W.IsElliptic]

theorem chi_one : chi (1 : ClassSpace (cubic W) R) = 0 := (chi_ord (M := (cubic W).O) .of_finite).trans (Int.cast_eq_zero.2 (euler W 0))

theorem twist_one : twist (X := cubic W) (1 : ℤ) 1 = 1 + (3 : ℝ) • ord R (origin W).sheaf := by
  have e := (isAdditive_ord R).quot_span (coord W 2) (injOn_z W)
  obtain ⟨c, h⟩ := Submodule.mem_span_singleton.1 <| Set.mem_of_eq_of_mem e.symm <|
    (isAdditive_ord R).mem (Mod.onUniv _) (ℝ ∙ ord R (origin W).sheaf).toAddSubgroup fun x s g => by
      obtain rfl := eq_origin W ((Jacobian.on_quot (I := .span {(coord W 2).val}) subset_rfl).supp s (Ideal.mem_span_singleton_self _))
      exact Set.mem_of_eq_of_mem (ord_twist_point (isMax_origin W) g) (Submodule.mem_span_singleton_self (R := ℝ) _)
  replace h := congrArg (twist (coord W 2).deg) h
  rw [← twist_ord, ord_O, map_sub, twist_twist, add_neg_cancel, twist_zero, map_smul, twist_origin] at h
  obtain rfl : c = 3 := by
    have := congrArg chi h
    rw [map_smul, map_sub, chi_origin, chi_one, chi_twist_one, show (cubic W).O.euler (coord W 2).deg = 3 from euler W 1] at this
    simpa using this
  exact eq_add_of_sub_eq' h.symm

theorem origin_mul_origin : ord R (origin W).sheaf * ord R (origin W).sheaf = 0 := by
  have := twist_origin (R := R) W (1 : ℤ)
  rw [twist_eq_mul, twist_one] at this
  simpa [add_mul] using this

theorem push_diagonal_origin : push ((Map.id (cubic W)).pair (.id _)) (ord R (origin W).sheaf) = ord R (origin W).sheaf ⊠ ord R (origin W).sheaf :=
  push_diagonal_rational _

theorem pull_push_diagonal : pull ((Map.id (cubic W)).pair (.id _)) (push ((Map.id (cubic W)).pair (.id _)) (1 : ClassSpace (cubic W) R)) = 0 := by
  have b := (pureDim W).bundle_diagConormal
  rw [pull_push_diagonal_one (pureDim W), (isAdditive_ord R).eulerClass_eq_sum b (Nat.lt_add_one 1), Finset.sum_range_succ, Finset.sum_range_one,
    ord_congr (Mod.wedgeZero _), ord_congr (Mod.wedgeOne _), diagConormal_eq W (isAdditive_ord R)]
  simp

theorem diagonal_mul_diagonal : push ((Map.id (cubic W)).pair (.id _)) (1 : ClassSpace (cubic W) R) * push ((Map.id (cubic W)).pair (.id _)) 1 = 0 := by
  rw [← push_pull_eq_mul, pull_push_diagonal, map_zero]

end GaussianCohomology.Cubic
