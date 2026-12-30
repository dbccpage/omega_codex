import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ParameterDivisor
import Gln.AnabelianGeometry.Foundations.Curves.DivisorDescent.AutomorphismAction

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

def ResidualZeroDivisor (Dτ : C.Dv) (x P : C.CurvePlace₂) : C.Dv :=
  Dτ - Finsupp.single x 1 - (Dτ P) • Finsupp.single P 1

theorem residual_zero_divisor_apply (Dτ : C.Dv) {x P : C.CurvePlace₂} (hxP : x ≠ P) (V : C.CurvePlace₂) :
    C.ResidualZeroDivisor Dτ x P V = Dτ V - (if V = x then 1 else 0) - (if V = P then Dτ P else 0) := by
  simp only [ResidualZeroDivisor, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul]
  by_cases h1 : V = x <;> by_cases h2 : V = P
  · exact absurd (h1 ▸ h2) hxP
  · subst h1; simp [h2, Ne.symm h2]
  · subst h2; simp [h1, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem mul_mul_inv_mem_riemannRochSpace (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {P x : C.CurvePlace₂} (hxP : x ≠ P)
    {τ : C.F} {Dτ : C.Dv} (hD : B.IsDivOf Ω C.F τ Dτ) (hτ0 : τ ≠ 0)
    (hA : ∀ V, V ≠ P → 0 ≤ Dτ V) (hx1 : 1 ≤ Dτ x) (hP0 : Dτ P < 0)
    {N1 M : ℕ} {a b : C.F} (ha : a ∈ B.LSp ((N1 : ℤ) • Finsupp.single P 1)) (hax : a ∈ x.1)
    (hav : C.vl x a = 0)
    (hb : b ∈ B.LSp ((M : ℤ) • Finsupp.single P 1 - C.ResidualZeroDivisor Dτ x P)) :
    a * b * τ⁻¹ ∈ B.LSp (((N1 + M : ℕ) : ℤ) • Finsupp.single P 1) := by
  haveI := hΩ
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul, zero_mul]; exact zero_mem _
  by_cases hb0 : b = 0
  · rw [hb0, mul_zero, zero_mul]; exact zero_mem _
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  obtain ⟨Da, hDa⟩ := hdiv a ha0
  obtain ⟨Db, hDb⟩ := hdiv b hb0
  have hDc := PadicSections.G.DivisorAutomorphismAction.isDivOf_mul (PadicSections.G.DivisorAutomorphismAction.isDivOf_mul hDa hDb)
    (PadicSections.G.DivisorAutomorphismAction.isDivOf_inv hD)
  rw [mem_riemannRochSpace_iff_neg_le_div hF hDc]
  have h1 := (mem_riemannRochSpace_iff_neg_le_div hF hDa _).1 ha
  have h2 := (mem_riemannRochSpace_iff_neg_le_div hF hDb _).1 hb
  have hxa : 1 ≤ Da x := by
    have hs := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ x hax
    rw [hav, map_zero, sub_zero] at hs
    have := (valuation_lt_one_iff_pos_of_isDivOf hF hDa x).1 hs
    omega
  intro V
  have e1 := h1 V
  have e2 := h2 V
  rw [Finsupp.sub_apply, C.residual_zero_divisor_apply Dτ hxP V] at e2
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at e1 e2 ⊢
  simp only [Finsupp.add_apply, Finsupp.neg_apply]
  by_cases hVP : V = P
  · subst hVP
    simp only [if_true, if_neg hxP.symm] at e1 e2 ⊢
    push_cast
    omega
  · have hVP' : ¬ P = V := fun h => hVP h.symm
    simp only [if_neg hVP', if_neg hVP] at e1 e2 ⊢
    by_cases hVx : V = x
    · subst hVx
      simp only [if_true] at e2
      omega
    · simp only [if_neg hVx] at e2
      have := hA V hVP
      omega

end Cv

end PadicSections.G.ThetaVarieties
