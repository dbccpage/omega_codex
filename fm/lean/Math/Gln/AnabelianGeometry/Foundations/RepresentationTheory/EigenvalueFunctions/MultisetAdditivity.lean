import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Statements

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open Polynomial PadicSections.G.LambdaSeriesRank

noncomputable section

variable {F : Type} [Field F]

theorem dRoots_zero (d : ℕ) : dRoots d (0 : MonoidAlgebra ℤ Fˣ) = 0 := by
  simp [dRoots]

theorem dRoots_add (d : ℕ) (s t : MonoidAlgebra ℤ Fˣ) :
    dRoots d (s + t) = dRoots d s + dRoots d t := by
  unfold dRoots
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem dRoots_of (d : ℕ) (a : Fˣ) :
    dRoots d (MonoidAlgebra.of ℤ Fˣ a) = dRootsOne d a := by
  unfold dRoots
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
    one_smul]

theorem groupRing_rank_zero : rank (0 : MonoidAlgebra ℤ Fˣ) = 0 := by
  simp [rank]

theorem groupRing_rank_add (s t : MonoidAlgebra ℤ Fˣ) : rank (s + t) = rank s + rank t := by
  unfold rank
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem groupRing_rank_of (a : Fˣ) : rank (MonoidAlgebra.of ℤ Fˣ a) = 1 := by
  unfold rank
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]

theorem rank_zsmul (m : ℤ) (s : MonoidAlgebra ℤ Fˣ) : rank (m • s) = m * rank s := by
  unfold rank
  rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index (fun _ => rfl), Finsupp.mul_sum]

theorem groupRing_effective_zero : Eff (0 : MonoidAlgebra ℤ Fˣ) := fun _ => by simp

theorem eff_add {s t : MonoidAlgebra ℤ Fˣ} (hs : Eff s) (ht : Eff t) : Eff (s + t) :=
  fun a => by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_nonneg (hs a) (ht a)

theorem groupRing_effective_of (a : Fˣ) : Eff (MonoidAlgebra.of ℤ Fˣ a) := fun b => by
  classical
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem eff_zsmul {m : ℤ} (hm : 0 ≤ m) {s : MonoidAlgebra ℤ Fˣ} (hs : Eff s) :
    Eff (m • s) := fun a => by
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]; exact mul_nonneg hm (hs a)

open Classical in
theorem ofMultisetUnits_cons_dite (b : F) (m : Multiset F) :
    ofMultisetUnits (b ::ₘ m) = (if h : b = 0 then 0 else MonoidAlgebra.of ℤ Fˣ (Units.mk0 b h)) + ofMultisetUnits m := by
  simp only [ofMultisetUnits, Multiset.map_cons, Multiset.sum_cons]

theorem ofMultisetUnits_zero : ofMultisetUnits (0 : Multiset F) = 0 := by
  simp [ofMultisetUnits]

theorem ofMultisetUnits_add (m m' : Multiset F) : ofMultisetUnits (m + m') = ofMultisetUnits m + ofMultisetUnits m' := by
  simp only [ofMultisetUnits, Multiset.map_add, Multiset.sum_add]

end

end VirtualEigenvalueFunctions₂
end G
end PadicSections
