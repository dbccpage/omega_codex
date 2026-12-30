import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.DimensionDrop

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace ThetaVarieties

open B _root_.PadicSections.V

theorem sum_single_apply_sub_single_apply_eq_zero {kb F : Type} [Field kb] [Field F] [Algebra kb F] {n : ℕ}
    (P : Fin n → HPlace kb F) (hP : Function.Injective P) (i : Fin n) (V : HPlace kb F)
    (hV : P i = V ∨ ∀ j, P j ≠ V) :
    (∑ j, Finsupp.single (P j) (1 : ℤ)) V - Finsupp.single (P i) (1 : ℤ) V = 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rcases hV with hV | hV
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (hP (h.trans hV.symm))
    · simp
  · rw [if_neg (hV i)]
    simp [hV]

theorem sum_single_sub_single_nonneg {kb F : Type} [Field kb] [Field F] [Algebra kb F] {n : ℕ}
    (P : Fin n → HPlace kb F) (i : Fin n) :
    (0 : HDiv kb F) ≤ (∑ j, Finsupp.single (P j) (1 : ℤ)) - Finsupp.single (P i) 1 := by
  intro V
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h : (if P i = V then (1 : ℤ) else 0) ≤ ∑ j, if P j = V then (1 : ℤ) else 0 :=
    Finset.single_le_sum (f := fun j => if P j = V then (1 : ℤ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
  omega

theorem j9_holds : J9 := by
  intro p K' k Ω _ _ _ _ _ _ _ _hp hU C hMd A hA h
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨⟨hF, hg, hg1, -, -, -, -, -, -, hκ, -⟩, -⟩ := hMd
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := CBaseT_base Ω C.F hF
  have hAd : HDiv.deg A = 0 := hA
  obtain ⟨Kc, -, hRR⟩ := RiemannRochInterpolation.canon hF hg
  have hfd : ∀ X : C.Dv, FiniteDimensional Ω (LSp X) := fun X => (hg.1 X).1
  by_cases hA0 : Module.finrank Ω (LSp A) = 0
  · have r := hRR A
    rw [hA0, hAd] at r
    obtain ⟨P, hPi, -, hP0⟩ :=
      GreedyPointDrop.greedy hF C.g (Kc - A) ∅ (by omega)
    set D : C.Dv := ∑ j, Finsupp.single (P j) 1 with hD
    have hDd : HDiv.deg D = C.g := by
      have : HDiv.deg D = RiemannRochInterpolation.degHom D := rfl
      rw [this, hD, map_sum]
      simp only [show ∀ j, RiemannRochInterpolation.degHom (Finsupp.single (P j) (1 : ℤ)) = 1 from fun j => by
        show HDiv.deg _ = _
        rw [RiemannRochInterpolation.deg_single, hdeg]; simp]
      simp
    have hU1 : Module.finrank Ω (LSp (A + D)) = 1 := by
      have r2 := hRR (A + D)
      rw [sub_add_eq_sub_sub, hP0, RiemannRochInterpolation.deg_add, hAd, hDd] at r2
      omega
    have hW : ∀ i, LSp (D - Finsupp.single (P i) 1 + A) = LSp (A + D) := by
      intro i
      have hle : LSp (D - Finsupp.single (P i) 1 + A) ≤ LSp (A + D) := RiemannRochInterpolation.riemannRochSpace_mono (by
        have hs : (0 : C.Dv) ≤ Finsupp.single (P i) 1 := Finsupp.single_nonneg.mpr zero_le_one
        have h3 := add_le_add_right (sub_le_self D hs) A
        rwa [add_comm A (D - _)] at h3)
      have hX : D - Finsupp.single (P i) 1 - C.κ ∈ B.DegreeZeroDivisors Ω C.F := by
        show HDiv.deg _ = 0
        rw [RiemannRochInterpolation.deg_sub, RiemannRochInterpolation.deg_sub, hDd, RiemannRochInterpolation.deg_single, hdeg, hκ]
        simp
      have h1 := h _ hX
      unfold Cv.ℓ at h1
      have e1 : C.κ + (D - Finsupp.single (P i) 1 - C.κ) + A = D - Finsupp.single (P i) 1 + A := by
        abel
      have e2 : C.κ + (D - Finsupp.single (P i) 1 - C.κ) = D - Finsupp.single (P i) 1 := by abel
      rw [e1, e2] at h1
      have hne : Module.finrank Ω (LSp (D - Finsupp.single (P i) 1)) ≠ 0 := by
        have h1m : (1 : C.F) ∈ LSp (D - Finsupp.single (P i) 1) :=
          (K.mem_riemannRochSpace_iff_inL₇ _ _).2 (PrincipalDivisorOfSection.inL_one_of_nonneg₄ (sum_single_sub_single_nonneg P i))
        exact (Module.finrank_pos_iff_exists_ne_zero (R := Ω)).2
          ⟨⟨1, h1m⟩, fun h0 => one_ne_zero (congrArg Subtype.val h0)⟩ |>.ne'
      have hne2 : Module.finrank Ω (LSp (D - Finsupp.single (P i) 1 + A)) ≠ 0 :=
        fun h0 => hne (h1.1 h0)
      have hle1 := Submodule.finrank_mono hle
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have i0 : Fin C.g := ⟨0, hg1⟩
    have hpos : 0 < Module.finrank Ω (LSp (A + D)) := by omega
    obtain ⟨⟨f, hfU⟩, hf0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := Ω)).1 hpos
    have hf0' : f ≠ 0 := fun h0 => hf0 (by ext; simpa using h0)
    refine PrincipalDivisorOfSection.mem_principal_of_inL_of_deg_eq_zero hF hAd hf0' ?_
    intro V t ht
    have hex : ∃ i, P i = V ∨ ∀ j, P j ≠ V := by
      by_cases hv : ∃ i, P i = V
      · obtain ⟨i, hi⟩ := hv; exact ⟨i, Or.inl hi⟩
      · push Not at hv; exact ⟨i0, Or.inr hv⟩
    obtain ⟨i, hi⟩ := hex
    have hfi := (K.mem_riemannRochSpace_iff_inL₇ _ f).1 ((hW i).symm ▸ hfU) V t ht
    have e := sum_single_apply_sub_single_apply_eq_zero P hPi i V hi
    have e3 : (D - Finsupp.single (P i) 1 + A : C.Dv) V = A V := by
      rw [Finsupp.add_apply, Finsupp.sub_apply, e, zero_add]
    rw [e3] at hfi
    exact hfi
  · obtain ⟨⟨f, hfA⟩, hf0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := Ω)).1
      (Nat.pos_of_ne_zero hA0)
    have hf0' : f ≠ 0 := fun h0 => hf0 (by ext; simpa using h0)
    exact PrincipalDivisorOfSection.mem_principal_of_inL_of_deg_eq_zero hF hAd hf0' ((K.mem_riemannRochSpace_iff_inL₇ _ f).1 hfA)

end ThetaVarieties
end G
end PadicSections
