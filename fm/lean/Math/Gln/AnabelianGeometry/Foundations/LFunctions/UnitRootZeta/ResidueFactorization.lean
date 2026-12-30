import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.UnitRootZeta.RootMultisets

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HR PadicSections.B

theorem placeFrobeniusPerm_pow_apply {k N : Type} [Field k] [Field N] [Algebra k N] (s : ConstantPreservingAut₃ k N) (j : ℕ)
    (x : HPlace k N) : (placeFrobeniusPerm s ^ j) x = (HPlace.push s)^[j] x := by
  rw [Equiv.Perm.coe_pow]; rfl

theorem placeFrobeniusPerm_pow_eq_fixed_iff {k N : Type} [Field k] [Field N] [Algebra k N] (s : ConstantPreservingAut₃ k N) (x0 : HPlace k N)
    (hx0 : HPlace.push s x0 = x0) (i : ℕ) (x : HPlace k N) :
    (placeFrobeniusPerm s ^ i) x = x0 ↔ x = x0 := by
  have h0 : (placeFrobeniusPerm s ^ i) x0 = x0 := by
    rw [placeFrobeniusPerm_pow_apply]; exact Function.iterate_fixed hx0 i
  conv_lhs => rw [← h0]
  exact (placeFrobeniusPerm s ^ i).injective.eq_iff

theorem zeta_off_place_residue_eq_prod_unitRoots (PP : ValuationSubring Qb) {k N : Type} [Field k] [Field N] [Algebra k N]
    (s : ConstantPreservingAut₃ k N) (x0 : HPlace k N) (hx0 : HPlace.push s x0 = x0) (j : ℕ) (hj : 1 ≤ j)
    (x : HPlace k N) :
    (∀ y ∈ (if x = x0 then (0 : UnitsGroupRing₂) else 1).coeff.support, (y : Qb) ∈ PP) ∧
    (∀ i : ℕ, 1 ≤ i → (if x = x0 then (0 : UnitsGroupRing₂) else 1) = groupRingPowerMap i (if x = x0 then (0 : UnitsGroupRing₂) else 1)) ∧
    (if placeFrobeniusPerm s x = x0 then (0 : UnitsGroupRing₂) else 1) = (if x = x0 then (0 : UnitsGroupRing₂) else 1) ∧
    uMap PP (if x = x0 then (0 : UnitsGroupRing₂) else 1) = ∑ _ν : Unit, unitGroupRingBracket (∏ i ∈ Finset.range j,
      (fun (_ : Unit) (P : HPlace k N) => if P = x0 then (0 : IsLocalRing.ResidueField PP) else 1)
        _ν ((placeFrobeniusPerm s ^ i) x)) := by
  refine ⟨fun y hy => ?_, fun i _ => ?_, ?_, ?_⟩
  · split_ifs at hy
    · simp at hy
    · rw [show (1 : UnitsGroupRing₂) = MonoidAlgebra.single 1 1 from rfl, MonoidAlgebra.coeff_single] at hy
      have := Finsupp.support_single_subset hy
      rw [Finset.mem_singleton] at this
      rw [this]; simp
  · split_ifs <;> simp
  · have := placeFrobeniusPerm_pow_eq_fixed_iff s x0 hx0 1 x
    rw [pow_one] at this
    simp only [this]
  · rw [Fintype.sum_unique]
    by_cases hx : x = x0
    · subst hx
      rw [if_pos rfl, CcGEightB.u_zero, Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 hj)]
      · simp [unitGroupRingBracket]
      · simp
    · rw [if_neg hx, Finset.prod_eq_one]
      · have h1 : PP.valuation ((1 : Qbˣ) : Qb) = 1 := by simp
        rw [show (1 : UnitsGroupRing₂) = MonoidAlgebra.single 1 1 from rfl, CcGEightCntA.u_single_unit PP 1 h1]
        unfold unitGroupRingBracket
        rw [dif_pos one_ne_zero]
        congr 1
        ext
        simp only [unitResidue₂, Units.coe_map, Units.val_mk0]
        rw [← map_one (IsLocalRing.residue PP)]
        congr 1
      · intro i _
        simp only
        rw [if_neg]
        exact fun h => hx ((placeFrobeniusPerm_pow_eq_fixed_iff s x0 hx0 i x).1 h)

end FunctionFieldLFunctionRoots
end G
end PadicSections
