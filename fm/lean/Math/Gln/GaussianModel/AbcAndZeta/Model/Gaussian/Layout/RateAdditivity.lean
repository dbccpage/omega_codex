import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Layout.TwistedProduct

open Tensor Real Filter Gaussian Layout TopologicalSpace NonemptyCompacts
open Fintype (card)

namespace Tensor.GeodesicFunctional

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] (F : GeodesicFunctional K)
  [F.IsHomogeneous] (S T : NonemptyCompacts Plane)

variable {S T} in
theorem ghzRateOn_submodular {I} (left : I ≤ S) (right : I ≤ T) :
    F.ghzRateOn (S ⊔ T) + F.ghzRateOn I ≤ F.ghzRateOn S + F.ghzRateOn T := by
  let bit (S) := constOn S (⊥ : Setoid Bool)
  have le := calc (bit (S ⊔ T)).size F 1
    _ ≤ ((bit S).refineByFibres id T).size F 1 :=
        size_le_of_partitionAt F fun _ _ _ ⟨old, new⟩ mem => mem.elim old new
    _ ≤ (bit S).size F 1 * exp ((F.ghzRateOn T - F.ghzRateOn I) * log (card Bool)) :=
        size_refineByFibres_le_mul_exp_sub F (fun _ mem _ _ known => known (left mem)) right
  simpa [bit, size_constOn, ← exp_add, ← add_mul, log_pos, ← add_sub_assoc,
    le_sub_iff_add_le] using le

theorem add_ghzRateOn_le_of_concave {Q : NonemptyCompacts Plane}
    (second : ∀ S, F.ghzRateOn (S + Q + Q) + F.ghzRateOn S ≤ 2 * F.ghzRateOn (S + Q)) :
    F.ghzRateOn S + F.ghzRateOn Q ≤ F.ghzRateOn (S + Q) := by
  set V := F.ghzRateOn
  have steps (n : ℕ) (S) : V (S + (n : ℝ) • Q) ≤ V S + n * (V (S + Q) - V S) := by
    induction n generalizing S with
    | zero => simp [Q.zero_smul]
    | succ n ih =>
      have split : S + (1 + n : ℝ) • Q ≤ S + Q + (n : ℝ) • Q := by
        grw [add_smul_le, one_smul, add_assoc]
      rw [n.cast_succ, add_comm _ (1 : ℝ)]
      linear_combination F.ghzRateOn_mono split + ih (S + Q) + (n : ℝ) * second S
  obtain ⟨p, hp⟩ := S.nonempty
  refine le_sub_iff_add_le'.1 (le_of_forall_nat_mul_le_add (c := V S) fun n => ?_)
  grw [← F.ghzRateOn_smul_add Q n.cast_nonneg p, singleton_le_iff.2 hp, add_comm]
  linarith [steps n S]

theorem ghzRateOn_add : F.ghzRateOn (S + T) = F.ghzRateOn S + F.ghzRateOn T := by
  set V := F.ghzRateOn
  refine (F.ghzRateOn_add_le S T).antisymm ?_
  induction T using induction_of_isClosed generalizing S with
  | closed => simpa only [Set.ofPred_forall] using
      isClosed_iInter fun S => isClosed_le (by fun_prop) (by fun_prop)
  | point => simp
  | union T hT T' hT' =>
    set Q := T ⊔ T'
    refine F.add_ghzRateOn_le_of_concave S fun S => ?_
    have submodular : V (S + Q + Q) + V (S + T + T') ≤ V (S + Q + T) + V (S + Q + T') := by
      rw [add_sup (S + Q)]
      refine F.ghzRateOn_submodular (add_right_comm S T _ ▸ ?_) ?_ <;> gcongr <;> simp [Q]
    linarith [hT S, hT' (S + T), F.ghzRateOn_add_le (S + Q) T, F.ghzRateOn_add_le (S + Q) T']

variable {S T} in
theorem ghzRateOn_smul_add_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F.ghzRateOn (a • S + b • T) = a * F.ghzRateOn S + b * F.ghzRateOn T := by
  rw [ghzRateOn_add, F.ghzRateOn_smul _ ha, F.ghzRateOn_smul _ hb]

variable {S T} in
theorem _root_.Gaussian.Layout.size_refineByFibres_le_of_convex {Ω M : Type} [Fintype Ω] [Fintype M]
    [Nonempty M] {L : Layout Ω} {μ : Ω → K} {c : Ω → M} (convex : Convex ℝ (S ∪ T : Set Plane))
    (knows : ∀ p ∈ S, p ∈ T → L.partitionAt p ≤ .ker c) : (L.refineByFibres c T).size F μ ≤
      L.size F μ * exp ((F.ghzRateOn (S ⊔ T) - F.ghzRateOn S) * log (card M)) := by
  obtain ⟨I, left, right, sum_le : S + T ≤ S ⊔ T + I⟩ := exists_add_le_sup_add convex
  have rates : F.ghzRateOn T - F.ghzRateOn I ≤ F.ghzRateOn (S ⊔ T) - F.ghzRateOn S := by
    linarith [F.ghzRateOn_mono sum_le, F.ghzRateOn_add S T, F.ghzRateOn_add (S ⊔ T) I]
  grw [size_refineByFibres_le_mul_exp_sub F (fun p hp => knows p (left hp) (right hp)) right, rates]
  exact size_nonneg ..

end Tensor.GeodesicFunctional
