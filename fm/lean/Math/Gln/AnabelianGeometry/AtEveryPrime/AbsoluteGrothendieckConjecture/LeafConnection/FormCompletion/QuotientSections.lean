import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.QuotientSections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ThickLeaves.Defs

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}
variable (M : DatAtEveryPrime p)

theorem ex_ac_coe_atEveryPrime (σ : padicInertiaSubgroup p) (a : Fin M.h → ℤ_[p]) :
    (fun j => (acZ p M.act σ a j : ℚ_[p])) = M.act σ fun j => (a j : ℚ_[p]) := by
  have ha : (fun j => (a j : ℚ_[p])) = ∑ m, (a m : ℚ_[p]) • (Pi.single m 1 : Fin M.h → ℚ_[p]) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [ha, map_sum]
  funext j
  simp only [acZ, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PadicInt.coe_sum, PadicInt.coe_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := M.lat σ (Pi.single i 1) (fun l => by by_cases hl : l = i <;> simp [Pi.single_apply, hl]) j
  have h2 : openActionMatrixEntry p M.act σ i j = ⟨M.act σ (Pi.single i 1) j, h1⟩ := dif_pos h1
  rw [h2]

theorem ex_ac_one_atEveryPrime (a : Fin M.h → ℤ_[p]) : acZ p M.act 1 a = a := by
  funext j
  have := congrFun (ex_ac_coe_atEveryPrime M 1 a) j
  simp only [OpenInertiaAction.fn, dif_pos M.act.G.one_mem] at this
  rw [show (⟨1, M.act.G.one_mem⟩ : M.act.G) = 1 from rfl, map_one] at this
  exact Subtype.ext this

theorem ex_ac_mul_atEveryPrime {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ M.act.G) (hτ : τ ∈ M.act.G) (a : Fin M.h → ℤ_[p]) :
    acZ p M.act (σ * τ) a = acZ p M.act σ (acZ p M.act τ a) := by
  funext j
  have h1 := congrFun (ex_ac_coe_atEveryPrime M (σ * τ) a) j
  have h2 := congrFun (ex_ac_coe_atEveryPrime M σ (acZ p M.act τ a)) j
  rw [ex_ac_coe_atEveryPrime M τ a] at h2
  refine Subtype.ext (h1.trans (Eq.trans ?_ h2.symm))
  simp only [OpenInertiaAction.fn, dif_pos hσ, dif_pos hτ, dif_pos (M.act.G.mul_mem hσ hτ)]
  rw [show (⟨σ * τ, M.act.G.mul_mem hσ hτ⟩ : M.act.G) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ from rfl, map_mul]
  rfl

theorem ex_ac_cont_atEveryPrime {H : Subgroup (padicInertiaSubgroup p)} (hH : H ≤ M.act.G) (a : Fin M.h → ℤ_[p]) :
    Continuous fun σ : H => acZ p M.act σ a := by
  refine continuous_pi fun j => continuous_induced_rng.2 ?_
  have h1 := (continuous_apply j).comp ((M.cont fun j => (a j : ℚ_[p])).comp 
    (show Continuous fun σ : H => (⟨σ, hH σ.2⟩ : M.act.G) from continuous_subtype_val.subtype_mk _))
  refine h1.congr fun σ => ?_
  exact (congrFun (ex_ac_coe_atEveryPrime M σ a) j).symm

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
