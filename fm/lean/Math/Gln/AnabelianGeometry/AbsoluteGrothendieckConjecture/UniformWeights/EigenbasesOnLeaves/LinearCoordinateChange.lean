import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SemisimpleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.Main

namespace AbsoluteGrothendieck.UniformWeights.LC
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine AbsoluteGrothendieck.OpenSubgroupModule.Kos2 AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries
open AbsoluteGrothendieck.L0 (form shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
variable {m n : ℕ} (io : ℂ_[p] →+* CC) (lam : Fin (m + 1) → Fin (n + 1) → CC)

theorem lc_hs : HasSubst (fun i : Fin (m + 1) => (∑ a, C (lam i a) * X a : PS n CC)) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp

def lc_S : PS m ℂ_[p] →+* PS n CC :=
  (substAlgHom (R := CC) (lc_hs lam)).toRingHom.comp (MvPowerSeries.map io)

theorem lc_S_apply (g : PS m ℂ_[p]) :
    lc_S io lam g = subst (fun i : Fin (m + 1) => (∑ a, C (lam i a) * X a : PS n CC)) (MvPowerSeries.map io g) := by
  simp [lc_S, coe_substAlgHom]

theorem lc_S_C (c : ℂ_[p]) : lc_S io lam (C c) = C (io c) := by
  rw [lc_S_apply, map_C, subst_C]

theorem lc_S_X (i : Fin (m + 1)) : lc_S io lam (X i) = ∑ a, C (lam i a) * X a := by
  rw [lc_S_apply, map_X, subst_X (lc_hs lam)]

theorem lc_S_pderiv (g : PS m ℂ_[p]) (k : Fin (n + 1)) :
    pderiv (R := CC) k (lc_S io lam g) = ∑ i, lc_S io lam (pderiv (R := ℂ_[p]) i g) * C (lam i k) := by
  rw [lc_S_apply, AbsoluteGrothendieck.W71.Sn.pderiv_subst_chain_rule₂ (lc_hs lam)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mvPowerSeries_pderiv_map₃, pderiv_linearForm₂, lc_S_apply]

theorem lc_S_J {j : ℕ} {g : PS m ℂ_[p]} (hg : g ∈ k1_J m ℂ_[p] j) : lc_S io lam g ∈ k1_J n CC j := by
  rw [k1_J_mem, ← k1_ord_iff, lc_S_apply]
  refine le_trans ?_ (le_order_subst (lc_hs lam) _)
  refine le_trans ((nat_le_order (k1_J_mem.mp hg)).trans (le_order_map io))
    (le_mul_of_one_le_left' (le_iInf fun l => ?_))
  rw [one_le_order_iff_constCoeff_eq_zero]
  simp

theorem lc_S_ex (y : Fin (m + 1) → ℂ_[p]) : lc_S io lam (ex y) = ex fun a => ∑ i, lam i a * io (y i) := by
  have := charZero_leafField io
  refine eq_expSeries_of_pderiv_eq _ ?_ fun k => ?_
  · have h1 : ex y - 1 ∈ k1_J m ℂ_[p] 1 := k1_J_one.mpr (by rw [map_sub, constantCoeff_expSeries₃, map_one, sub_self])
    have h2 := k1_J_one.mp (lc_S_J io lam h1)
    rwa [map_sub, map_one, map_sub, map_one, sub_eq_zero] at h2
  · rw [lc_S_pderiv, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_ex, map_mul, lc_S_C, map_mul]
    ring

theorem coordChange_euler_comm (w : Fin (m + 1) → ℤ) (w' : Fin (n + 1) → ℤ) (hw : ∀ i a, w i ≠ w' a → lam i a = 0)
    (g : PS m ℂ_[p]) : lc_S io lam (WeightedEulerOperator w g) = WeightedEulerOperator w' (lc_S io lam g) := by
  rw [euler_eq_sum_pderiv, euler_eq_sum_pderiv, map_sum]
  simp only [lc_S_pderiv, map_mul, lc_S_C, lc_S_X, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w i = w' a
  · rw [map_intCast io, h]
    ring
  · rw [hw i a h, map_zero]
    ring

theorem coordChange_onL {h : ℕ} (β : Fin (m + 1) → (Fin h → ℤ_[p]) → ℂ_[p]) (β' : Fin (n + 1) → (Fin h → ℤ_[p]) → CC)
    (hβ : ∀ a l, β' a (Pi.single l 1) = ∑ i, lam i a * io (β i (Pi.single l 1))) (g : padicComplexPowerSeries p h) :
    lc_S io lam (onL (RingHom.id _) β g) = onL io β' g := by
  have hm : HasSubst (fun l : Fin h => MvPowerSeries.map io ((ex fun i => β i (Pi.single l 1) : PS m ℂ_[p]) - 1)) :=
    hasSubst_of_constantCoeff_zero fun _ => by
      rw [constantCoeff_map, map_sub, constantCoeff_expSeries₃, map_one, sub_self, map_zero]
  rw [lc_S_apply]
  unfold onL
  rw [map_subst (onL_hs β), subst_comp_subst_apply hm (lc_hs lam), MvPowerSeries.map_id]
  congr 1
  funext l
  rw [← lc_S_apply, map_sub, map_one, lc_S_ex]
  simp only [hβ]

end
end AbsoluteGrothendieck.UniformWeights.LC
