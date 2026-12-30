import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.UnitRootZeta.FixedPlaceCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.CyclotomicFiniteField
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.RootOfUnityLiftUnique
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HR PadicSections.B

theorem coe_prod_one_sub_C_mul_X_powerSeries {F : Type} [Field F] (A : Multiset F) (hA : ∀ a ∈ A, a ≠ 0) :
    ((A.map fun a => (1 - Polynomial.C a * Polynomial.X : Polynomial F)).prod).natDegree =
      Multiset.card A ∧
    (((A.map fun a => (1 - Polynomial.C a * Polynomial.X : Polynomial F)).prod : Polynomial F) :
      PowerSeries F) = (A.map fun a => (1 - PowerSeries.C a * PowerSeries.X : PowerSeries F)).prod := by
  constructor
  · rw [Polynomial.natDegree_multiset_prod]
    · rw [Multiset.map_map]
      have : ∀ a ∈ A, (Polynomial.natDegree ∘ fun a => (1 - Polynomial.C a * Polynomial.X : Polynomial F)) a
          = 1 := fun a ha => by
        simp only [Function.comp]
        rw [show (1 - Polynomial.C a * Polynomial.X : Polynomial F) =
          Polynomial.C (-a) * Polynomial.X + Polynomial.C 1 by simp; ring]
        exact Polynomial.natDegree_linear (neg_ne_zero.mpr (hA a ha))
      rw [Multiset.map_congr rfl this]; simp
    · intro h0
      obtain ⟨a, -, h⟩ := Multiset.mem_map.mp h0
      have := congrArg (fun q : Polynomial F => q.coeff 0) h
      simp at this
  · rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp

theorem card_eq_of_prod_one_sub_C_mul_X_eq {F : Type} [Field F] (A B : Multiset F) (hA : ∀ a ∈ A, a ≠ 0)
    (hB : ∀ b ∈ B, b ≠ 0)
    (h : (A.map fun a => (1 - PowerSeries.C a * PowerSeries.X : PowerSeries F)).prod =
      (B.map fun b => (1 - PowerSeries.C b * PowerSeries.X : PowerSeries F)).prod) :
    Multiset.card A = Multiset.card B := by
  obtain ⟨dA, eA⟩ := coe_prod_one_sub_C_mul_X_powerSeries A hA
  obtain ⟨dB, eB⟩ := coe_prod_one_sub_C_mul_X_powerSeries B hB
  rw [← eA, ← eB] at h
  rw [← dA, ← dB, Polynomial.coe_inj.mp h]

theorem stableRankEqUnitRootCount_holds : StableRankEqUnitRootCount := by
  intro p k N _ _ _ g d s P x0 hD T hT
  have hp : p.Prime := hD.1
  have : Fact p.Prime := ⟨hp⟩
  have : IsAlgClosed k := hD.2.1
  have : CharP k p := hD.2.2.1
  obtain ⟨PP, hPP⟩ := existsQbarValuationSubringOverPrime_holds p hp
  refine ⟨PP, hPP, ?_⟩
  obtain ⟨α, hα, hzk⟩ := zeta_off_place_eq_prod_stableRank hD T hT
  obtain ⟨M, hM, hzr⟩ := zeta_off_place_residueField_eq_prod hD PP hPP
  have : IsAlgClosed (IsLocalRing.ResidueField PP) := isAlgClosed_residueField_algebraicClosure_rat PP
  have : CharP (IsLocalRing.ResidueField PP) p := charP_residueField_of_valuation_lt_one PP hp hPP
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  letI : Algebra (ZMod p) (IsLocalRing.ResidueField PP) := ZMod.algebra _ p
  obtain ⟨io, -⟩ := CyclotomicRootsField.ext p hp hD.2.2.2.1 (algebraMap (ZMod p) k)
    (algebraMap (ZMod p) (IsLocalRing.ResidueField PP))
  have hfin : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(placeFrobeniusPerm s ^ j)).Finite := by
    intro j hj
    have hset : Function.fixedPoints ⇑(placeFrobeniusPerm s ^ j) =
        {V : HPlace k N | (HPlace.push s)^[j] V = V} := by
      ext V; simp [Function.mem_fixedPoints, Function.IsFixedPt, placeFrobeniusPerm_pow_apply]
    rw [hset]; exact (hD.2.2.2.2.2.2.2.2.2.2.2.1 j hj).1
  have hmap := (weightZetaRules_holds k (HPlace k N) (placeFrobeniusPerm s) hfin).2.2.2.2.1 (IsLocalRing.ResidueField PP) io
    (fun P => if P = x0 then (0 : k) else 1)
  have hw : (io ∘ fun P => if P = x0 then (0 : k) else 1) =
      fun P => if P = x0 then (0 : IsLocalRing.ResidueField PP) else 1 := by
    funext P; simp only [Function.comp]; split_ifs <;> simp
  rw [hzk, hw, hzr, map_multiset_prod, Multiset.map_map] at hmap
  have hA : ∀ a ∈ (α.map fun a : kˣ => io (a : k)), a ≠ 0 := by
    intro a ha
    obtain ⟨u, -, rfl⟩ := Multiset.mem_map.mp ha
    exact (map_ne_zero io).mpr u.ne_zero
  have hB : ∀ b ∈ (M.map fun r : (IsLocalRing.ResidueField PP)ˣ => (r : IsLocalRing.ResidueField PP)),
      b ≠ 0 := by
    intro b hb
    obtain ⟨u, -, rfl⟩ := Multiset.mem_map.mp hb
    exact u.ne_zero
  have hc := card_eq_of_prod_one_sub_C_mul_X_eq _ _ hA hB (by
    rw [Multiset.map_map, Multiset.map_map]
    convert hmap using 2
    · simp [Function.comp, PowerSeries.map_C, PowerSeries.map_X]
    · rfl)
  rw [Multiset.card_map, Multiset.card_map] at hc
  rw [← hM, ← hc, hα]

end FunctionFieldLFunctionRoots
end G
end PadicSections
