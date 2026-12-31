import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial

theorem teichmullerRingMapToPrimeField_holds : TeichmullerRingMapToPrimeField := by
  intro k _ p _ om Q hQ l hl hlQ
  classical
  have : Fact l.Prime := ⟨hl⟩
  have hQ1 : 0 < Q - 1 := by omega
  have : NeZero (Q - 1) := ⟨by omega⟩
  have h1 : om.om 1 = 1 := by
    have hm := om.mul 1 1
    rw [one_mul] at hm
    by_contra hne
    have h0 : om.om 1 = 0 := by
      have : om.om 1 * (om.om 1 - 1) = 0 := by rw [mul_sub, ← hm, mul_one, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hne
    have := om.sep 0 1 (by rw [om.zero, h0, sub_self, norm_zero]; exact one_pos)
    exact zero_ne_one this
  have hpow : ∀ (x : AlgebraicClosure k) (n : ℕ), om.om (x ^ n) = om.om x ^ n := by
    intro x n
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, om.mul, ih, pow_succ]
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := rootsOfUnity (Q - 1) (AlgebraicClosure k))
  have hgU : ((g : (AlgebraicClosure k)ˣ)) ^ (Q - 1) = 1 := (mem_rootsOfUnity _ _).mp g.2
  have hgp : ((g : (AlgebraicClosure k)ˣ) : AlgebraicClosure k) ^ (Q - 1) = 1 := by
    have := congrArg Units.val hgU
    simpa using this
  set ζ : PadicAlgCl p := om.om ((g : (AlgebraicClosure k)ˣ) : AlgebraicClosure k) with hζ
  have hζp : ζ ^ (Q - 1) = 1 := by rw [hζ, ← hpow, hgp, h1]
  have hprim : IsPrimitiveRoot ζ (orderOf ζ) := IsPrimitiveRoot.orderOf ζ
  have hd : orderOf ζ ∣ Q - 1 := orderOf_dvd_of_pow_eq_one hζp
  have hdpos : 0 < orderOf ζ := Nat.pos_of_dvd_of_pos hd hQ1
  have hint : IsIntegral ℤ ζ := hprim.isIntegral hdpos
  have hmin : cyclotomic (orderOf ζ) ℤ = minpoly ℤ ζ := cyclotomic_eq_minpoly hprim hdpos
  have hle : ∀ y ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q), y ∈ Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p)) := by
    intro y hy
    have hsub : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) ≤ (Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p))).toSubring := by
      rw [Subring.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      by_cases hx0 : x = 0
      · rw [hx0, om.zero]; exact Subalgebra.zero_mem _
      · have hx1 : x ^ (Q - 1) = 1 := by
          have hx' : x ^ (Q - 1) * x = 1 * x := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ Q), one_mul]; exact hx
          exact mul_right_cancel₀ hx0 hx'
        have hu : Units.mk0 x hx0 ∈ rootsOfUnity (Q - 1) (AlgebraicClosure k) := by
          rw [mem_rootsOfUnity]; ext; simpa using hx1
        obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp (hg ⟨_, hu⟩)
        have hxn : x = ((g : (AlgebraicClosure k)ˣ) : AlgebraicClosure k) ^ n := by
          have := congrArg (fun z : rootsOfUnity (Q - 1) (AlgebraicClosure k) => ((z : (AlgebraicClosure k)ˣ) : AlgebraicClosure k)) hn
          simpa using this.symm
        rw [hxn, hpow]
        exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) n
    exact hsub hy
  have hdl : Q - 1 ∣ l - 1 := (Nat.modEq_iff_dvd' hl.one_lt.le).mp hlQ.symm
  have hdl' : orderOf ζ ∣ l - 1 := hd.trans hdl
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod l)ˣ)
  have hucard : Nat.card (ZMod l)ˣ = l - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hup : IsPrimitiveRoot ((u : ZMod l)) (l - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, ← hucard, ← hu]; exact IsPrimitiveRoot.orderOf u
  obtain ⟨e, he⟩ := hdl'
  have hl1 : 0 < l - 1 := by have := hl.two_le; omega
  have hr : IsPrimitiveRoot ((u : ZMod l) ^ e) (orderOf ζ) := hup.pow hl1 (by rw [he, mul_comm])
  have : NeZero ((orderOf ζ : ℕ) : ZMod l) := ⟨by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd hdpos h0
    have := Nat.le_of_dvd hl1 ⟨e, he⟩
    omega⟩
  have hroot : (minpoly ℤ ζ).eval₂ (Int.castRingHom (ZMod l)) ((u : ZMod l) ^ e) = 0 := by
    rw [← hmin, eval₂_eq_eval_map, map_cyclotomic_int]
    exact (isRoot_cyclotomic_iff.mpr hr)
  let φ : Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p)) →+* ZMod l :=
    (AdjoinRoot.lift (Int.castRingHom (ZMod l)) ((u : ZMod l) ^ e) hroot).comp
      (minpoly.equivAdjoin hint).symm.toRingEquiv.toRingHom
  let ψ : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p)) :=
    { toFun := fun y => ⟨y.1, hle y.1 y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ⟨φ.comp ψ⟩

end LFunctionModPrime
end G
end PadicSections
