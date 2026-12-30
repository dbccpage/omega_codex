import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Uniqueness

noncomputable section

namespace PadicSections
namespace G
namespace ReducedDivisorExistence

open B V ReducedDivisorUniqueness

variable {k N : Type} [Field k] [Field N] [Algebra k N] [IsAlgClosed k]

theorem exist (hF : IsFunField k N) {gN : ℕ} (hg : IsGenus k N (gN : ℤ)) {x : HPlace k N}
    (hx : x.deg = 1) (D : HDiv k N) (hD : D.deg = 0) :
    ∃ E : HDiv k N, 0 ≤ E ∧ LSp (E - Finsupp.single x 1) = ⊥ ∧
      MarkedCurveModel.divisorShiftAt x E - D ∈ Prin k N := by
  classical
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := CBaseT_base k N hF
  have hex : ∃ n : ℕ, LSp (D + Finsupp.single x (n : ℤ)) ≠ ⊥ := by
    refine ⟨gN, fun h => ?_⟩
    have h1 := (hg.1 (D + Finsupp.single x (gN : ℤ))).2
    rw [h, finrank_bot, RiemannRochInterpolation.deg_add, hD, deg_single_one hx] at h1
    push_cast at h1
    omega
  have hn : LSp (D + Finsupp.single x (Nat.find hex : ℤ)) ≠ ⊥ := Nat.find_spec hex
  obtain ⟨f, hfL, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨Df, hDf⟩ := hdiv f hf0
  have hle := (ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hDf _).1 (mem_riemannRochSpace_iff_inL₃.1 hfL)
  refine ⟨D + Finsupp.single x (Nat.find hex : ℤ) + Df, ?_, ?_, ?_⟩
  · intro V
    have := hle V
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    omega
  · rw [eq_bot_iff]
    intro h hh
    rw [Submodule.mem_bot]
    by_contra hh0
    obtain ⟨Dh, hDh⟩ := hdiv h hh0
    have hle2 := (ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hDh _).1 (mem_riemannRochSpace_iff_inL₃.1 hh)
    have hm : h * f ∈ LSp (D + Finsupp.single x ((Nat.find hex : ℤ) - 1)) := by
      rw [mem_riemannRochSpace_iff_inL₃, ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu (DivisorAutomorphismAction.isDivOf_mul hDh hDf)]
      intro V
      have := hle2 V
      simp only [Finsupp.add_apply, Finsupp.sub_apply] at this ⊢
      by_cases hV : x = V
      · rw [Finsupp.single_apply, Finsupp.single_apply, if_pos hV] at *
        rw [if_pos hV] at this; omega
      · rw [Finsupp.single_apply, Finsupp.single_apply, if_neg hV] at *
        rw [if_neg hV] at this; omega
    have hne : h * f ≠ 0 := mul_ne_zero hh0 hf0
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hp
    · rw [hz] at hm
      refine hne (RiemannRochInterpolation.eq_zero_of_inL_of_deg_neg₂ hF ?_ (mem_riemannRochSpace_iff_inL₃.1 hm))
      rw [RiemannRochInterpolation.deg_add, hD, deg_single_one hx]
      norm_num
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at hmin
      have e : (((Nat.find hex - 1 : ℕ)) : ℤ) = (Nat.find hex : ℤ) - 1 := by omega
      rw [e] at hmin
      rw [hmin, Submodule.mem_bot] at hm
      exact hne hm
  · have hDf0 : HDiv.deg Df = 0 :=
      principal_degree_zero_of_riemannRoch CBaseT_base K.riemannRoch_by_repartitions k N hF Df ⟨f, hf0, hDf⟩
    have hdE : HDiv.deg (D + Finsupp.single x (Nat.find hex : ℤ) + Df) = (Nat.find hex : ℤ) := by
      rw [RiemannRochInterpolation.deg_add, RiemannRochInterpolation.deg_add, hD, hDf0, deg_single_one hx]; ring
    have e : MarkedCurveModel.divisorShiftAt x (D + Finsupp.single x (Nat.find hex : ℤ) + Df) - D = Df := by
      rw [shift_eq, hdE]; abel
    rw [e]
    exact ⟨f, hf0, hDf⟩

end ReducedDivisorExistence
end G
end PadicSections
