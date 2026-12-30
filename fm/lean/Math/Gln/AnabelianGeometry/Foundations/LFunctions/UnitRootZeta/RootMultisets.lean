import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.UnitRootZeta.StableRankFactorization
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Main
import Gln.AnabelianGeometry.Foundations.Families.ExponentCalculus.WeightZeta
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.Value
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.FixedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.RootPowerSums
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.Valuations
import Gln.AnabelianGeometry.Foundations.PlacesAndClosedSubgroups.NonUnits

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HR

theorem ofMultisetUnits_cons (m : Multiset Qb) (a : Qb) :
    VirtualEigenvalueFunctions₂.ofMultisetUnits (a ::ₘ m) = (if h : a = 0 then 0 else MonoidAlgebra.single (Units.mk0 a h) (1 : ℤ)) +
      VirtualEigenvalueFunctions₂.ofMultisetUnits m := by
  unfold VirtualEigenvalueFunctions₂.ofMultisetUnits; rw [Multiset.map_cons, Multiset.sum_cons]; rfl

theorem sumZ_groupRingPowerMap_ofMultisetUnits (m : Multiset Qb) (j : ℕ) (hj : 1 ≤ j) :
    groupRingSumHom (groupRingPowerMap j (VirtualEigenvalueFunctions₂.ofMultisetUnits m)) = (m.map (· ^ j)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [VirtualEigenvalueFunctions₂.ofMultisetUnits]
  | cons a m ih =>
    rw [ofMultisetUnits_cons, map_add, map_add, ih, Multiset.map_cons, Multiset.sum_cons]
    split_ifs with h
    · subst h; simp [zero_pow (Nat.one_le_iff_ne_zero.mp hj)]
    · congr 1
      simp [groupRingPowerMap, groupRingSumHom, MonoidAlgebra.mapDomain_single]

theorem mem_of_mem_support_ofMultisetUnits (m : Multiset Qb) :
    ∀ y ∈ (VirtualEigenvalueFunctions₂.ofMultisetUnits m).coeff.support, (y : Qb) ∈ m := by
  induction m using Multiset.induction_on with
  | empty => simp [VirtualEigenvalueFunctions₂.ofMultisetUnits]
  | cons a m ih =>
    intro y hy
    rw [ofMultisetUnits_cons, MonoidAlgebra.coeff_add] at hy
    rcases Finset.mem_union.mp (Finsupp.support_add hy) with h | h
    · split_ifs at h with ha
      · simp at h
      · rw [MonoidAlgebra.coeff_single] at h
        have := Finsupp.support_single_subset h
        rw [Finset.mem_singleton] at this
        rw [this]; simp
    · exact Multiset.mem_cons_of_mem (ih y h)

theorem exists_unitRoot_residue_multiset (PP : ValuationSubring Qb) (m : Multiset Qb) :
    ∃ M : Multiset (IsLocalRing.ResidueField PP)ˣ,
      uMap PP (VirtualEigenvalueFunctions₂.ofMultisetUnits m) = (M.map fun r => MonoidAlgebra.single r (1 : ℤ)).sum ∧
      Multiset.card M = Multiset.card (m.filter fun a => PP.valuation a = 1) := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, by simp [VirtualEigenvalueFunctions₂.ofMultisetUnits, CcGEightB.u_zero], by simp⟩
  | cons a m ih =>
    obtain ⟨M, hM, hc⟩ := ih
    rw [ofMultisetUnits_cons, CcGEightB.u_add]
    split_ifs with h
    · refine ⟨M, by rw [CcGEightB.u_zero, zero_add, hM], ?_⟩
      rw [Multiset.filter_cons_of_neg _ (by simp [h]), hc]
    · by_cases hv : PP.valuation a = 1
      · have hv' : PP.valuation ((Units.mk0 a h : Qbˣ) : Qb) = 1 := by simpa using hv
        refine ⟨unitResidue₂ PP (Units.mk0 a h) hv' ::ₘ M, ?_, ?_⟩
        · rw [CcGEightCntA.u_single_unit PP _ hv', hM, Multiset.map_cons, Multiset.sum_cons]
        · rw [Multiset.filter_cons_of_pos (p := fun a => PP.valuation a = 1) m hv, Multiset.card_cons,
            Multiset.card_cons, hc]
      · have hv' : PP.valuation ((Units.mk0 a h : Qbˣ) : Qb) ≠ 1 := by simpa using hv
        refine ⟨M, by rw [CcGEightB.u_single_nonunit PP _ hv', zero_add, hM], ?_⟩
        rw [Multiset.filter_cons_of_neg (p := fun a => PP.valuation a = 1) m hv, hc]

end FunctionFieldLFunctionRoots
end G
end PadicSections
