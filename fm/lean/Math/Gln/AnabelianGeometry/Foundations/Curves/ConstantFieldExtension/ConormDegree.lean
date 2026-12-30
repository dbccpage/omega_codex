import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.GenusStatements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SplittingOfPlaces

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.B

theorem conormExistsSameDegree_holds : ConormExistsSameDegree := by
  intro ka K ka' K' _ _ _ _ _ _ _ _ _ m bl hK hC hm D
  have hF := constantExtension_card_places_above_eq_gcd ka K ka' K' m bl hK hC hm
  have hpos : ∀ x : HPlace ka K, 0 < Nat.gcd m x.deg := fun x => Nat.gcd_pos_of_pos_left _ (by omega)
  have hfin : ∀ x : HPlace ka K, {y | bl y = x}.Finite := fun x =>
    Set.finite_of_ncard_pos (by rw [(hF x).1]; exact hpos x)
  let S : Finset (HPlace ka' K') := D.support.biUnion fun x => (hfin x).toFinset
  have hS : ∀ y, D (bl y) ≠ 0 → y ∈ S := by
    intro y hy
    rw [Finset.mem_biUnion]
    exact ⟨bl y, Finsupp.mem_support_iff.2 hy, (Set.Finite.mem_toFinset _).2 rfl⟩
  refine ⟨Finsupp.onFinset S (fun y => D (bl y)) hS, fun y => rfl, ?_⟩
  unfold HDiv.deg
  rw [Finsupp.onFinset_sum _ (fun _ => zero_mul _)]
  rw [Finset.sum_biUnion]
  · unfold Finsupp.sum
    apply Finset.sum_congr rfl
    intro x _
    have exists_place_above₆ : ∀ y ∈ (hfin x).toFinset, D (bl y) * ((y.deg : ℕ) : ℤ) =
        D x * ((x.deg / Nat.gcd m x.deg : ℕ) : ℤ) := by
      intro y hy
      have hyx : bl y = x := by simpa using hy
      have h1 := ((hF x).2 y hyx).1
      have h2 : y.deg = x.deg / Nat.gcd m x.deg := (Nat.div_eq_of_eq_mul_left (hpos x) h1.symm).symm
      rw [hyx, h2]
    rw [Finset.sum_congr rfl exists_place_above₆, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ (hfin x),
      (hF x).1, nsmul_eq_mul]
    have h3 : Nat.gcd m x.deg * (x.deg / Nat.gcd m x.deg) = x.deg :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h4 : ((Nat.gcd m x.deg : ℕ) : ℤ) * ((x.deg / Nat.gcd m x.deg : ℕ) : ℤ) = (x.deg : ℤ) := by
      exact_mod_cast h3
    rw [mul_left_comm, h4]
  · intro x _ x' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    have e1 : bl y = x := by simpa using hy
    have e2 : bl y = x' := by simpa using hy'
    exact hne (e1.symm.trans e2)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
