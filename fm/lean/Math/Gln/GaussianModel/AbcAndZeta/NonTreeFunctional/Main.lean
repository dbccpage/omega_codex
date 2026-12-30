import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexReduction.Main
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Diagonalization.DiagonalArgument

open Finset Circuit
open Fintype (card)

namespace PlaneNet

open Weight Tensor

variable {O : Type} [NormedDomain O]

open Filter in
theorem reducesVertices_of_not_hasNonTreeFunctional (h : ¬HasNonTreeFunctional O) {g : ℕ}
    (hg : 2 ≤ g) :
    ∀ᶠ t in atTop, ∀ l : ℕ, ReducesVertices (g ^ l) t (16 ^ l * t) := by
  obtain ⟨t₀, round⟩ := eventually_atTop.1 (eventually_reducesVertices_mul h hg)
  filter_upwards [eventually_gt_atTop t₀] with t large l
  induction l with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    exact fun V => ⟨0, by omega, ![], fun I _ e 𝒟 _ => ⟨𝒟, fun x => by simp; positivity⟩⟩
  | succ l ih =>
    have wide : t ≤ 16 ^ l * t := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ' 16, mul_assoc]
    exact round _ (by omega) ih

variable (O) in
theorem hasNonTreeFunctional : HasNonTreeFunctional O := by
  by_contra h
  obtain ⟨g, hg, not_shrinks⟩ := exists_not_reducesVertices
  exact not_shrinks (reducesVertices_of_not_hasNonTreeFunctional h hg)

end PlaneNet
