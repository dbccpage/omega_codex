import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.MagnusDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Idempotent

namespace AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {V : Type} {h : ℕ} (μ : V → List (Fin h) → ℤ_[p])

theorem rk_H_add (r r' : Fin h → ℂ_[p]) : rk_H p μ (r + r') = rk_H p μ r + rk_H p μ r' := by
  funext v
  simp [rk_H, add_mul, Finset.sum_add_distrib]

theorem rk_H_sub (r r' : Fin h → ℂ_[p]) : rk_H p μ (r - r') = rk_H p μ r - rk_H p μ r' := by
  funext v
  simp [rk_H, sub_mul, Finset.sum_sub_distrib]

theorem rk_H_smul (t : ℂ_[p]) (r : Fin h → ℂ_[p]) : rk_H p μ (t • r) = t • rk_H p μ r := by
  funext v
  simp [rk_H, Finset.mul_sum, mul_assoc]

variable [Group V] [TopologicalSpace V] {b : Fin h → (⊤ : Subgroup V)} {μ} (hμ : IsMagnusSeries₂ p b μ)
include hμ

theorem rk_m1 (u v : V) (a : Fin h) : μ (u * v) [a] = μ u [a] + μ v [a] := by
  rw [hμ.2.2.1]
  simp [wordSeriesMul, Finset.sum_range_succ, hμ.2.1]
  ring

theorem rk_m2 (u v : V) (a a' : Fin h) : μ (u * v) [a, a'] = μ u [a, a'] + μ u [a] * μ v [a'] + μ v [a, a'] := by
  rw [hμ.2.2.1]
  simp [wordSeriesMul, Finset.sum_range_succ, hμ.2.1]
  ring

theorem rk_H_b (r : Fin h → ℂ_[p]) (i : Fin h) : rk_H p μ r (b i) = r i := by
  simp only [rk_H, hμ.2.2.2, wordSeriesOnePlusX]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem rk_H_hom (r : Fin h → ℂ_[p]) : isContinuousHomToCp p ⊤ fun v : (⊤ : Subgroup V) => rk_H p μ r v := by
  have hc : Continuous (rk_H p μ r) := continuous_finsetSum _ fun j _ => continuous_const.mul
    ((rankOneBaseCp p).ι_cont.comp (hμ.1 _))
  refine ⟨hc.comp continuous_subtype_val, fun u v => ?_⟩
  simp [rk_H, rk_m1 p hμ, mul_add, Finset.sum_add_distrib]

theorem rk_Q_cont (y κ : Fin h → ℂ_[p]) : Continuous (rk_Q p μ y κ) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_const.mul
    ((rankOneBaseCp p).ι_cont.comp (hμ.1 _))

theorem rk_Q_mul (y κ : Fin h → ℂ_[p]) (u v : V) :
    rk_Q p μ y κ (u * v) = rk_Q p μ y κ u + rk_Q p μ y κ v + rk_H p μ y u * rk_H p μ κ v := by
  simp only [rk_Q, rk_H, rk_m2 p hμ, map_add, map_mul, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rk_uniq [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    (hb : IsFreeProPBasis p (⊤ : Subgroup V) h b) (φ : (⊤ : Subgroup V) → ℂ_[p]) (hφ : isContinuousHomToCp p ⊤ φ)
    (v : (⊤ : Subgroup V)) : φ v = rk_H p μ (fun i => φ (b i)) v := by
  have hZ : ∀ ψ : (⊤ : Subgroup V) → ℂ_[p], isContinuousHomToCp p ⊤ ψ → ψ ∈ crossedHomSubmodule p ⊤ (1 : (⊤ : Subgroup V) →* ℂ_[p]ˣ) :=
    fun ψ hψ => ⟨hψ.1, fun u w => by rw [hψ.2]; simp⟩
  exact congrFun (((free_basis_exists_homs p V ⊤ h b (by simp) hb).2.2 1 (isPPowerOrderChar_one p) fun i => φ (b i)).unique
    ⟨hZ φ hφ, fun _ => rfl⟩ ⟨hZ _ (rk_H_hom p hμ _), fun i => rk_H_b p hμ _ i⟩) v
end
end AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
