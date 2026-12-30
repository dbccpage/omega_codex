import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.ChoiceOfNet
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.DoubleZerosFinite
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

namespace PlaceConstantValueUnique

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem val_const_le (V : HPlace k F) (c : k) : V.1.valuation (algebraMap k F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem val_const_eq (V : HPlace k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  refine le_antisymm (val_const_le V c) ?_
  have h : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  rw [← h]
  exact mul_le_of_le_one_right' (val_const_le V _)

theorem sub_sing (V : HPlace k F) (y : F) :
    {c : k | V.1.valuation (y - algebraMap k F c) < 1}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  have e : algebraMap k F (b - a) = (y - algebraMap k F a) - (y - algebraMap k F b) := by
    rw [map_sub]; ring
  have h1 := val_const_eq V (sub_ne_zero.2 (Ne.symm hab))
  rw [e] at h1
  have h2 := lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt ha hb)
  rw [h1] at h2
  exact lt_irrefl _ h2

end PlaceConstantValueUnique

theorem pencilNonreducedFinite_holds (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) :
    PencilNonreducedFinite k F p := by
  intro y g Z B0 W H G
  obtain ⟨hFF, hk, -, -, -, hy, hZ, hZB, hB0, -⟩ := H
  have := hk
  obtain ⟨hWr, hWne, hBW, -, -, hWfib, -⟩ := G
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base k F hFF
  obtain ⟨w, hw⟩ : ∃ w, W w ≠ 0 := by
    by_contra h
    push Not at h
    exact hWne (Finsupp.ext h)
  obtain ⟨cw, E, hE, hEw⟩ := hWfib w hw
  obtain ⟨π, hπ⟩ := hunif w
  have hU : IsUnif w (y - algebraMap k F cw) := by
    have hv : w.1.valuation (y - algebraMap k F cw) = w.1.valuation π := by
      rw [hE w π hπ, hEw, zpow_one]
    exact ⟨hv ▸ hπ.1, fun a ha => hv ▸ hπ.2 a ha⟩
  have hdy : KaehlerDifferential.D k F y ≠ 0 := by
    have h1 := dd_ne_of_isUnif hFF hU
    intro h0
    apply h1
    simp only [PadicSections.O.dd, map_sub, h0, Derivation.map_algebraMap, sub_zero]
  obtain ⟨T0, hT0⟩ := exists_finset_divisor_sub_const_le_one hFF y hdy
  classical
  let S : Set k := ⋃ V ∈ ((T0 ∪ W.support : Finset (HPlace k F)) : Set (HPlace k F)),
    {c : k | V.1.valuation (y - algebraMap k F c) < 1}
  have hS : S.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun V _ => (PlaceConstantValueUnique.sub_sing V y).finite
  refine hS.subset ?_
  intro c hc
  by_contra hcS
  apply hc
  have hne : y - algebraMap k F c ≠ 0 := by
    intro h0
    apply hdy
    rw [sub_eq_zero.1 h0, Derivation.map_algebraMap]
  obtain ⟨R, hR⟩ := hdiv _ hne
  refine ⟨?_, R + (B0 + W), ?_, ?_⟩
  · intro h
    have := congrFun h 1
    simp at this
  · have e : algebraMap k F ((![-c, 1, 0] : Fin 3 → k) 0) +
        algebraMap k F ((![-c, 1, 0] : Fin 3 → k) 1) * y +
        algebraMap k F ((![-c, 1, 0] : Fin 3 → k) 2) * g = y - algebraMap k F c := by
      simp
      ring
    unfold IsNetMember
    rw [e, add_sub_cancel_right]
    exact hR
  · have key : ∀ V, 0 ≤ (R + (B0 + W)) V ∧ (R + (B0 + W)) V ≤ 1 := by
      intro V
      obtain ⟨t, ht⟩ := hunif V
      have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
      have hA := zpow_right_strictAnti₀ h0 ht.1
      have hRV := hR V t ht
      have hyV := hy V t ht
      rw [Finsupp.sub_apply] at hyV
      have hB0V0 : 0 ≤ B0 V := by simpa using Finsupp.le_def.1 hB0.1 V
      have hB0V1 := hB0.2 V
      have hWV0 : 0 ≤ W V := by simpa using Finsupp.le_def.1 hWr.1 V
      have hWV1 := hWr.2 V
      have hZV : 0 ≤ Z V := by simpa using Finsupp.le_def.1 hZ V
      simp only [Finsupp.add_apply]
      by_cases hb : B0 V = 0
      · have hyle : V.1.valuation y ≤ 1 := by
          rw [hyV, hb, sub_zero, ← zpow_zero (V.1.valuation t)]
          exact hA.antitone hZV
        have hle : V.1.valuation (y - algebraMap k F c) ≤ 1 :=
          (V.1.valuation.map_sub _ _).trans (max_le hyle (PlaceConstantValueUnique.val_const_le V c))
        have hR0 : 0 ≤ R V := by
          rw [hRV, ← zpow_zero (V.1.valuation t)] at hle
          exact hA.le_iff_ge.1 hle
        by_cases hT : V ∈ T0 ∪ W.support
        · have hnl : ¬ V.1.valuation (y - algebraMap k F c) < 1 := by
            intro hlt
            exact hcS (Set.mem_biUnion (Finset.mem_coe.2 hT) hlt)
          have heq : V.1.valuation (y - algebraMap k F c) = 1 := le_antisymm hle (not_lt.1 hnl)
          have hRz : R V = 0 := by
            rw [hRV, ← zpow_zero (V.1.valuation t)] at heq
            exact hA.injective heq
          rw [hRz, hb]
          omega
        · have hV1 : V ∉ T0 := fun h => hT (Finset.mem_union_left _ h)
          have hV2 : W V = 0 := by
            by_contra h
            exact hT (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 h))
          have := hT0 V hV1 c R hR
          rw [hb, hV2]
          omega
      · have hb1 : B0 V = 1 := by omega
        have hWz : W V = 0 := (hBW V).resolve_left hb
        have hZz : Z V = 0 := (hZB V).resolve_right hb
        have hyv : V.1.valuation y = V.1.valuation t ^ (-1 : ℤ) := by
          rw [hyV, hZz, hb1]
          norm_num
        have hgt : 1 < V.1.valuation y := by
          rw [hyv, ← zpow_zero (V.1.valuation t)]
          exact hA (by norm_num)
        have heq : V.1.valuation (y - algebraMap k F c) = V.1.valuation y :=
          Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (PlaceConstantValueUnique.val_const_le V c) hgt)
        have hRm : R V = -1 := by
          rw [hRV, hyv] at heq
          exact hA.injective heq
        rw [hRm, hb1, hWz]
        omega
    exact ⟨Finsupp.le_def.2 fun V => by simpa using (key V).1, fun V => (key V).2⟩

end G
end PadicSections
