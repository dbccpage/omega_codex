import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.ZeroWeight
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace Polynomial
variable {p : ℕ} [Fact p.Prime] {X : FrAtEveryPrime p}

open Classical in
def subgroupCharFunctionAtEveryPrime (V : Subgroup X.Q) : X.F := fun q => if q ∈ V then 1 else 0

theorem isLocallyConstant_subgroupCharFunction_atEveryPrime {V : Subgroup X.Q} (o : IsOpen (V : Set X.Q)) : IsLocallyConstant (subgroupCharFunctionAtEveryPrime V) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  by_cases m : x ∈ V
  · exact ⟨V, o, m, fun y n => by simp [subgroupCharFunctionAtEveryPrime, m, show y ∈ V from n]⟩
  · exact ⟨(V : Set X.Q)ᶜ, (V.isClosed_of_isOpen o).isOpen_compl, m, fun y n => by simp [subgroupCharFunctionAtEveryPrime, m, show y ∉ V from n]⟩

theorem degreeBelow_subgroupCharFunction_atEveryPrime {V : Subgroup X.Q} (o : IsOpen (V : Set X.Q)) (c : ℕ) : IsKilledByAugmentationPowerAtEveryPrime V (c + 1) (subgroupCharFunctionAtEveryPrime V) := by
  refine polynomialOnSubgroup_mono_atEveryPrime (c := 1) ⟨(isLocallyConstant_subgroupCharFunction_atEveryPrime o).continuous, fun l u v => ?_⟩ le_rfl (by omega)
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 u
  funext y
  have k : x * y ∈ V ↔ y ∈ V := V.mul_mem_cancel_left (v x (by simp))
  show subgroupCharFunctionAtEveryPrime V (x * y) - subgroupCharFunctionAtEveryPrime V y = 0
  unfold subgroupCharFunctionAtEveryPrime
  by_cases n : y ∈ V
  · rw [if_pos n, if_pos (k.2 n), sub_self]
  · rw [if_neg n, if_neg (mt k.1 n), sub_self]

theorem eq_zero_of_isZeroExtendedHom_of_isOpen_atEveryPrime {O V : Subgroup X.Q} (o : IsOpen (O : Set X.Q)) {f : X.F} (h : IsZeroExtendedHom V f) (e : ∀ x ∈ O, f x = 0) : f = 0 := by
  funext x
  by_cases m : x ∈ V
  · have := O.quotient_finite_of_isOpen o
    obtain ⟨n, a, -, b⟩ := O.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite x
    have k (n : ℕ) : f (x ^ n) = n * f x := by
      induction n with
      | zero => simpa using e 1 O.one_mem
      | succ n i => rw [pow_succ, h.2.2 _ (V.pow_mem m n) x m, i]; push_cast; ring
    simpa [k, a.ne'] using e _ b
  · exact h.2.1 x m

end ProPGrothendieck.SurfaceGroupOuterActions.C
