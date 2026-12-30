import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B V

variable {K F : Type} [Field K] [Field F] [Algebra K F]

private theorem eq_zero_of_effective_of_deg_nonpos (hdeg : ∀ V : HPlace K F, V.deg = 1) {X : HDiv K F}
    (hX : 0 ≤ X) (h0 : HDiv.deg X ≤ 0) : X = 0 := by
  classical
  have hs : ∑ V ∈ X.support, X V = 0 := by
    have : HDiv.deg X = ∑ V ∈ X.support, X V := by
      unfold HDiv.deg Finsupp.sum
      exact Finset.sum_congr rfl fun V _ => by show X V * (V.deg : ℤ) = X V; rw [hdeg V]; simp
    have h1 : 0 ≤ ∑ V ∈ X.support, X V := Finset.sum_nonneg fun V _ => by simpa using hX V
    omega
  ext V
  by_contra hV
  have hmem : V ∈ X.support := Finsupp.mem_support_iff.2 hV
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun W _ => by simpa using hX W)).1 hs V hmem
  exact hV (by simpa using this)

private theorem fdeg_algebraMap_const_eq_zero (hF : IsFunField K F) (c : K) :
    functionDegree₂ K F (algebraMap K F c) = 0 := by
  unfold functionDegree₂
  have hb : IntermediateField.adjoin K {algebraMap K F c} = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.algebraMap_mem _ c)
  rw [hb, IntermediateField.finrank_bot']
  apply Module.finrank_of_not_finite
  intro hfin
  obtain ⟨x, hx, -⟩ := hF.2.1
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

theorem riemannRochElementDegreeBound_of_isGenus (hK : IsAlgClosed K) (hF : IsFunField K F) {g : ℤ} (hg : IsGenus K F g) :
    riemannRochElementDegreeBound K F := by
  classical
  have := hK
  obtain ⟨-, hu, hdiv, -, -, hdeg1, -⟩ := CBaseT_base K F hF
  intro r P n f hf
  set E : HDiv K F := ∑ j, Finsupp.single (P j) (n j) with hEdef
  set E' : HDiv K F := ∑ j, Finsupp.single (P j) ((n j).natAbs : ℤ) with hE'def
  have hEE : ∀ W, E W ≤ E' W := by
    intro W
    rw [hEdef, hE'def, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Finsupp.single_apply]
    split_ifs <;> omega
  have hE'0 : ∀ W, 0 ≤ E' W := by
    intro W
    rw [hE'def, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [Finsupp.single_apply]
    split_ifs <;> omega
  have hdE' : HDiv.deg E' = ∑ j, ((n j).natAbs : ℤ) := by
    have := map_sum (RiemannRochInterpolation.degHom (kb := K) (F := F))
      (fun j => Finsupp.single (P j) ((n j).natAbs : ℤ)) Finset.univ
    change HDiv.deg E' = _ at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    change HDiv.deg _ = _
    rw [RiemannRochInterpolation.deg_single, hdeg1]; simp
  by_cases htr : Transcendental K f
  · have hf0 : f ≠ 0 := by rintro rfl; exact htr (isAlgebraic_zero)
    obtain ⟨E0, hE0⟩ := hdiv f hf0
    have hin := (ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hE0 E).1 ((PadicSections.K.mem_riemannRochSpace_iff_inL₇ E f).1 hf)
    have hPE : ∀ W, (poleDiv E0) W ≤ E' W := by
      intro W
      simp only [poleDiv, Finsupp.mapRange_apply]
      have := hin W; have := hEE W; have := hE'0 W
      omega
    have hP0 : 0 ≤ poleDiv E0 := fun W => by
      simp only [poleDiv, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply]; omega
    have hdle : HDiv.deg (poleDiv E0) ≤ HDiv.deg E' := by
      have := RiemannRochInterpolation.deg_nonneg hdeg1 (X := E' - poleDiv E0) fun W => by
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply]
        have := hPE W; omega
      rw [RiemannRochInterpolation.deg_sub] at this; omega
    have h1 : 1 ≤ HDiv.deg (poleDiv E0) := by
      by_contra hlt
      have hz := eq_zero_of_effective_of_deg_nonpos hdeg1 hP0 (by omega)
      have hE0n : 0 ≤ E0 := fun W => by
        have := congrArg (fun X : HDiv K F => X W) hz
        simp only [poleDiv, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at this
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      have hd0 : HDiv.deg E0 = 0 := principal_degree_zero_of_riemannRoch CBaseT_base PadicSections.K.riemannRoch_by_repartitions K F hF E0 ⟨f, hf0, hE0⟩
      have hz0 := eq_zero_of_effective_of_deg_nonpos hdeg1 hE0n (by omega)
      rw [hz0] at hE0
      obtain ⟨-, -, -, hL0, -, -, -⟩ := CBaseT_base K F hF
      obtain ⟨c, rfl⟩ := ResidueValueDivisor.const_of_div_zero hL0 hu hE0
      exact htr (isAlgebraic_algebraMap c)
    have hm := fdeg_eq_deg_poleDivisor K F g hK hF hg f (poleDiv E0) hf0 ⟨E0, hE0, rfl⟩ h1
    have : (functionDegree₂ K F f : ℤ) ≤ ∑ j, ((n j).natAbs : ℤ) := by
      unfold functionDegree₂; rw [hm]; omega
    exact_mod_cast this
  · have halg : IsAlgebraic K f := by
      by_contra h; exact htr h
    obtain ⟨c, rfl⟩ := hF.2.2 f halg
    rw [fdeg_algebraMap_const_eq_zero hF c]
    exact Nat.zero_le _

theorem hasBoundedDegreeUniformizers_of_isGenus (hK : IsAlgClosed K) (hF : IsFunField K F) {g : ℤ} (hg : IsGenus K F g) :
    hasBoundedDegreeUniformizers K F g := by
  classical
  have := hK
  obtain ⟨-, hu, -, hL0, hinf, hdeg1, -⟩ := CBaseT_base K F hF
  have hg0 : 0 ≤ g := by
    have h := (hg.1 0).2
    have hd0 : HDiv.deg (0 : HDiv K F) = 0 := by simp [HDiv.deg]
    rw [hd0, hL0] at h; push_cast at h; omega
  have hgN : IsGenus K F ((g.toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hg0]; exact hg
  refine ⟨Infinite.nonempty _, fun V => ?_⟩
  obtain ⟨Q, hQ'⟩ := Infinite.exists_notMem_finset ({V} : Finset (HPlace K F))
  have hQ : Q ≠ V := fun h => hQ' (Finset.mem_singleton.2 h)
  set D : HDiv K F := Finsupp.single Q (2 * g + 1) with hD
  set A : HDiv K F := D - Finsupp.single V 1 with hA
  set Bd : HDiv K F := D - Finsupp.single V 2 with hB
  have hdD : HDiv.deg D = 2 * g + 1 := by rw [hD, RiemannRochInterpolation.deg_single, hdeg1]; simp
  have hdA : HDiv.deg A = 2 * g := by
    rw [hA, RiemannRochInterpolation.deg_sub, hdD, RiemannRochInterpolation.deg_single, hdeg1]; norm_num
  have hdB : HDiv.deg Bd = 2 * g - 1 := by
    rw [hB, RiemannRochInterpolation.deg_sub, hdD, RiemannRochInterpolation.deg_single, hdeg1]; norm_num; ring
  have hlA := RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hgN (X := A) (by rw [hdA, Int.toNat_of_nonneg hg0]; omega)
  have hlB := RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hgN (X := Bd) (by rw [hdB, Int.toNat_of_nonneg hg0]; omega)
  rw [Int.toNat_of_nonneg hg0] at hlA hlB
  have hBA : Bd ≤ A := fun W => by
    simp only [hA, hB, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hAD : A ≤ D := fun W => by
    simp only [hA, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hle := RiemannRochInterpolation.riemannRochSpace_mono hBA
  have hne : LSp Bd ≠ LSp A := by
    intro h; rw [h] at hlB; omega
  obtain ⟨t, htA, htB⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  have hiA := (PadicSections.K.mem_riemannRochSpace_iff_inL₇ A t).1 htA
  have hiB : ¬ InL Bd t := fun h => htB ((PadicSections.K.mem_riemannRochSpace_iff_inL₇ Bd t).2 h)
  have hDV : D V = 0 := by rw [hD, Finsupp.single_apply, if_neg hQ]
  have hAV : A V = -1 := by simp [hA, hDV]
  have hBV : Bd V = -2 := by simp [hB, hDV]
  simp only [InL, not_forall, not_le] at hiB
  obtain ⟨W, s, hs, hlt⟩ := hiB
  by_cases hWV : W = V
  · subst hWV
    rw [hBV, neg_neg] at hlt
    have hle1 := hiA W s hs
    rw [hAV, neg_neg, zpow_one] at hle1
    rw [zpow_two] at hlt
    have hs0 := B.Voc_unif_ne_zero W hs
    have hpos : 0 < W.1.valuation s := lt_of_le_of_ne zero_le hs0.symm
    have hst : W.1.valuation s ≤ W.1.valuation t := by
      by_contra hc
      push Not at hc
      have hq : W.1.valuation (t * s⁻¹) < 1 := by
        rw [map_mul, map_inv₀, mul_inv_lt_iff₀ hpos, one_mul]; exact hc
      have hq2 := hs.2 _ hq
      rw [map_mul, map_inv₀] at hq2
      have : W.1.valuation t ≤ W.1.valuation s * W.1.valuation s := by
        have h3 : W.1.valuation t * (W.1.valuation s)⁻¹ * W.1.valuation s ≤
            W.1.valuation s * W.1.valuation s := by gcongr
        rwa [inv_mul_cancel_right₀ hs0] at h3
      exact absurd hlt (not_lt.2 this)
    refine ⟨t, ⟨lt_of_le_of_lt hle1 hs.1, fun a ha => (hs.2 a ha).trans hst⟩, ?_⟩
    have hmem : t ∈ LSp (∑ j : Fin 1, Finsupp.single ((fun _ => Q) j) ((fun _ => 2 * g + 1) j)) := by
      rw [Fin.sum_univ_one]; exact RiemannRochInterpolation.riemannRochSpace_mono hAD htA
    have h := riemannRochElementDegreeBound_of_isGenus hK hF hg 1 (fun _ => Q) (fun _ => 2 * g + 1) t hmem
    rw [Fin.sum_univ_one] at h
    have h2 : (((2 * g + 1).natAbs : ℕ) : ℤ) = 2 * g + 1 := Int.natAbs_of_nonneg (by omega)
    have h3 : (functionDegree₂ K F t : ℤ) ≤ (((2 * g + 1).natAbs : ℕ) : ℤ) := by exact_mod_cast h
    omega
  · exfalso
    have hAW : A W = Bd W := by
      simp only [hA, hB, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hWV)]
    have := hiA W s hs
    rw [hAW] at this
    exact absurd hlt (not_lt.2 this)

end UltralimitFunctionField
end G
end PadicSections
