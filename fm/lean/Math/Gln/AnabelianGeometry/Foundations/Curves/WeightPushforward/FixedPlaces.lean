import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.AutomorphismAction
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.PermutationEigenvalues
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt

noncomputable section

namespace PadicSections
namespace G
namespace FixedPlacesOfIterates

open B HR

section Push

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem mem_push_iter (s : ConstantPreservingAut₃ K F) (j : ℕ) (V : HPlace K F) (a : F) :
    a ∈ ((HPlace.push s)^[j] V).1 ↔ (⇑s.σ.symm)^[j] a ∈ V.1 := by
  induction j generalizing V a with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']
    rfl

theorem push_eq_iter (s₁ s₂ : ConstantPreservingAut₃ K F) (j : ℕ) (h : ∀ x, s₁.σ x = (⇑s₂.σ)^[j] x)
    (V : HPlace K F) : HPlace.push s₁ V = (HPlace.push s₂)^[j] V := by
  have hs : ∀ a, s₁.σ.symm a = (⇑s₂.σ.symm)^[j] a := by
    intro a
    rw [RingEquiv.symm_apply_eq, h]
    have hl : Function.LeftInverse (⇑s₂.σ) (⇑s₂.σ.symm) := fun b => s₂.σ.apply_symm_apply b
    exact (hl.iterate j a).symm
  apply Subtype.ext
  ext a
  rw [mem_push_iter, ← hs]
  rfl

end Push

section Cusp

variable {K F : Type} [Field K] [Field F] [Algebra K F]

def cPerm (s : ConstantPreservingAut₃ K F) (Sf : Finset (HPlace K F)) (hK : SUnitsModPowers.Keeps s Sf) :
    Equiv.Perm {V // V ∈ Sf} where
  toFun V := ⟨HPlace.push s V, (hK V).mp V.2⟩
  invFun V := ⟨HPlace.push s.inv V, by
    have h := (hK (HPlace.push s.inv V)).mpr
    rw [HPlace.push_inv] at h
    exact h V.2⟩
  left_inv V := Subtype.ext (HPlace.inv_push s V)
  right_inv V := Subtype.ext (HPlace.push_inv s V)

theorem cPerm_pow_apply (s : ConstantPreservingAut₃ K F) (Sf : Finset (HPlace K F)) (hK : SUnitsModPowers.Keeps s Sf)
    (j : ℕ) (V : {V // V ∈ Sf}) : (((cPerm s Sf hK) ^ j) V : HPlace K F) = (HPlace.push s)^[j] V := by
  induction j generalizing V with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply]
    rfl

open Classical in
theorem split_count (s : ConstantPreservingAut₃ K F) (Sf : Finset (HPlace K F)) (hK : SUnitsModPowers.Keeps s Sf) (j : ℕ)
    (hfin : {V : HPlace K F | (HPlace.push s)^[j] V = V}.Finite) :
    {V : HPlace K F | (HPlace.push s)^[j] V = V}.ncard =
      Nat.card {V : HPlace K F // V ∉ Sf ∧ (HPlace.push s)^[j] V = V} +
        Fintype.card {x : {V // V ∈ Sf} // ((cPerm s Sf hK) ^ j) x = x} := by
  set Fx := {V : HPlace K F | (HPlace.push s)^[j] V = V} with hFx
  have hu : Fx = (Fx \ (Sf : Set (HPlace K F))) ∪ (Fx ∩ (Sf : Set (HPlace K F))) := by
    ext V; by_cases h : V ∈ Sf <;> simp [h]
  have hd : Disjoint (Fx \ (Sf : Set (HPlace K F))) (Fx ∩ (Sf : Set (HPlace K F))) := by
    rw [Set.disjoint_left]
    intro V h1 h2
    exact h1.2 h2.2
  rw [hu, Set.ncard_union_eq hd (hfin.diff) (hfin.inter_of_left _)]
  congr 1
  · rw [← Nat.card_coe_set_eq]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun V => by simp [hFx, and_comm])
  · rw [← Nat.card_coe_set_eq, Fintype.card_eq_nat_card]
    apply Nat.card_congr
    exact {
      toFun := fun V => ⟨⟨V.1, V.2.2⟩, Subtype.ext (by rw [cPerm_pow_apply]; exact V.2.1)⟩
      invFun := fun x => ⟨x.1.1, by
        refine ⟨?_, x.1.2⟩
        have := congrArg Subtype.val x.2
        rw [cPerm_pow_apply] at this
        exact this⟩
      left_inv := fun V => rfl
      right_inv := fun x => rfl }

end Cusp

section Roots

theorem exists_embedding_map_roots_eq_complex_roots (P : Polynomial ℤ) (hP : P.Monic) : ∃ ι : Qb →+* ℂ, Function.Injective ι ∧
    (P.map (Int.castRingHom Qb)).roots.map ι = (P.map (Int.castRingHom ℂ)).roots := by
  haveI : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  let ι : Qb →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := Qb)).toRingHom
  refine ⟨ι, ι.injective, ?_⟩
  have hm : (P.map (Int.castRingHom Qb)).Monic := hP.map _
  have hc : Multiset.card (P.map (Int.castRingHom Qb)).roots = (P.map (Int.castRingHom Qb)).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have h := hm.roots_map_of_card_eq_natDegree (f := ι) hc
  rw [h, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

end Roots

section Formula

variable {K F : Type} [Field K] [Field F] [Algebra K F]

open Classical in
theorem fixedPlaces_off_cusps_formula (s : ConstantPreservingAut₃ K F) (Sf : Finset (HPlace K F)) (hK : SUnitsModPowers.Keeps s Sf) (Q : ℕ)
    (hQ : 0 < Q) (P : Polynomial ℤ) (hP : P.Monic)
    (hnorm : ∀ a ∈ (P.map (Int.castRingHom ℂ)).roots, ‖a‖ ^ 2 = (Q : ℝ)) (hW : WeilFixedPlaceCount Q s P) :
    (∀ a ∈ (P.map (Int.castRingHom Qb)).roots, a ≠ 0) ∧
    ∀ j : ℕ, 1 ≤ j →
      (Nat.card {V : HPlace K F // V ∉ Sf ∧ (HPlace.push s)^[j] V = V} : Qb) =
        (Q : Qb) ^ j + 1 - ((PermutationEigenvalues.toU (P.map (Int.castRingHom Qb)).roots).map
          fun α : Qbˣ => (α : Qb) ^ j).sum -
        ((PermutationEigenvalues.permEigenvalues (cPerm s Sf hK)).map fun ζ : Qbˣ => (ζ : Qb) ^ j).sum := by
  obtain ⟨ι, hι, hroots⟩ := exists_embedding_map_roots_eq_complex_roots P hP
  have hne : ∀ a ∈ (P.map (Int.castRingHom Qb)).roots, a ≠ 0 := by
    intro a ha h0
    have hmem : ι a ∈ (P.map (Int.castRingHom ℂ)).roots := by
      rw [← hroots]; exact Multiset.mem_map_of_mem _ ha
    have := hnorm _ hmem
    rw [h0, map_zero, norm_zero] at this
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    nlinarith
  refine ⟨hne, fun j hj => ?_⟩
  obtain ⟨hfin, hcnt, -⟩ := hW j hj
  have hsplit := split_count s Sf hK j hfin
  have hcusp := PermutationEigenvalues.sum_pow_permEigenvalues_eq_card_fixed (cPerm s Sf hK) j
  have hR : ((PermutationEigenvalues.toU (P.map (Int.castRingHom Qb)).roots).map
      fun α : Qbˣ => (α : Qb) ^ j) = (P.map (Int.castRingHom Qb)).roots.map (· ^ j) := by
    rw [← PermutationEigenvalues.map_coe_toU _ hne, Multiset.map_map, PermutationEigenvalues.map_coe_toU _ hne]
    rfl
  rw [hR]
  have hQb : (({V : HPlace K F | (HPlace.push s)^[j] V = V}.ncard : ℕ) : Qb) =
      (Q : Qb) ^ j + 1 - ((P.map (Int.castRingHom Qb)).roots.map (· ^ j)).sum := by
    apply hι
    rw [map_sub, map_add, map_pow, map_one, map_natCast, map_natCast, hcnt, map_multiset_sum]
    congr 2
    rw [← hroots, Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro a _
    simp
  rw [hsplit] at hQb
  rw [Nat.cast_add, Fintype.card_eq_nat_card] at hQb
  rw [hcusp, Fintype.card_eq_nat_card]
  exact eq_sub_of_add_eq hQb

end Formula

end FixedPlacesOfIterates
end G
end PadicSections
