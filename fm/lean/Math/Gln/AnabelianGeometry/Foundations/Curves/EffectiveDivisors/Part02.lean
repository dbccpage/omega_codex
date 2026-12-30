import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.SpecialDivisorStatements
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem DegreeZeroDivisorField.tk (hPp : MultiplicationByIntegerProperty) : SpecialDivisorStatements.DivisorFieldOfNonzeroMultiple := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T₀ Φ d η i hJd hT₀ L hL X hX N hN hle
  have hflT : ∀ y, T₀.fl y = C.fl (i y : C.Dv) := hJd.2.2.2.2.2.2.1
  have hPpL := (hPp p K k Ω hp hU C.g T₀ hT₀).1 L
  have hJ12 := JacobianConstruction.j12 jR_holds p K k Ω hp hU C hC L
  have hnat : ∀ n : ℕ, n ≠ 0 → ∀ Y ∈ B.DegreeZeroDivisors Ω C.F, C.fl (n • Y) ≤ L → C.fl Y ≤ L := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn Y hY hY'
      by_cases hpn : p ∣ n
      · obtain ⟨n', rfl⟩ := hpn
        have hn' : n' ≠ 0 := by rintro rfl; simp at hn
        have hlt : n' < p * n' := by
          have := hp.two_le
          have : 0 < n' := Nat.pos_of_ne_zero hn'
          nlinarith
        refine ih n' hlt hn' Y hY ?_
        have hYm : n' • Y ∈ B.DegreeZeroDivisors Ω C.F := AddSubgroup.nsmul_mem _ hY _
        let y : T₀.M := i.symm ⟨_, hYm⟩
        have hiy : (i y : C.Dv) = n' • Y := by
          show ((i (i.symm ⟨_, hYm⟩)) : C.Dv) = _
          rw [AddEquiv.apply_symm_apply]
        have h1 : T₀.fl (p • y) ≤ L := by
          rw [hflT]
          have e : (i (p • y) : C.Dv) = (p * n') • Y := by
            rw [map_nsmul]; show p • (i y : C.Dv) = _; rw [hiy, mul_smul]
          rw [e]; exact hY'
        have h2 := hPpL y hL h1
        rw [hflT, hiy] at h2
        exact h2
      · exact hJ12 n Y hL hpn hY hY'
  have hneg : ∀ Y ∈ B.DegreeZeroDivisors Ω C.F, C.fl (-Y) ≤ C.fl Y := by
    intro Y hY
    have h0 := JacobianConstruction.j5 p K k Ω hp hU C hC L 0 Y (AddSubgroup.zero_mem _) hY
    have hfl0 : C.fl 0 = ⊥ := (h0.2.1 0 (AddSubgroup.zero_mem _)).2
    have := h0.2.2.2.2.2.1
    rw [zero_sub, hfl0, bot_sup_eq] at this
    exact this
  rcases Int.natAbs_eq N with hN' | hN'
  · rw [hN', natCast_zsmul] at hle
    exact hnat _ (Int.natAbs_ne_zero.2 hN) X hX hle
  · rw [hN', neg_smul, natCast_zsmul] at hle
    have hm : N.natAbs • X ∈ B.DegreeZeroDivisors Ω C.F := AddSubgroup.nsmul_mem _ hX _
    have h3 := (hneg _ (AddSubgroup.neg_mem _ hm)).trans hle
    rw [neg_neg] at h3
    exact hnat _ (Int.natAbs_ne_zero.2 hN) X hX h3

end PadicSections.G.Mv
