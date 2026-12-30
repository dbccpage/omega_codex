import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.AddingPlace

noncomputable section

namespace PadicSections
namespace H

open B V

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem finrank_add_single_le_add_mul_deg (hP : PlacesDiscretePosDegree E FE) (V : HPlace E FE) (n : ℕ) (D : HDiv E FE)
    (hfin : FiniteDimensional E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D)) :
    FiniteDimensional E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (D + Finsupp.single V (n : ℤ))) ∧
    Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (D + Finsupp.single V (n : ℤ))) ≤
      Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D) + n * V.deg := by
  induction n with
  | zero =>
    have e0 : D + Finsupp.single V ((0 : ℕ) : ℤ) = D := by
      rw [Nat.cast_zero, Finsupp.single_zero, add_zero]
    rw [e0]
    exact ⟨hfin, by omega⟩
  | succ n ih =>
    obtain ⟨hf1, hb1⟩ := ih
    obtain ⟨hf2, hb2⟩ := finrank_add_place_le_add_deg hP (D + Finsupp.single V (n : ℤ)) V hf1
    have e : D + Finsupp.single V ((n + 1 : ℕ) : ℤ) =
        D + Finsupp.single V (n : ℤ) + Finsupp.single V 1 := by
      rw [add_assoc, ← Finsupp.single_add]
      push_cast
      rfl
    rw [e]
    refine ⟨hf2, ?_⟩
    rw [Nat.succ_mul]
    omega

theorem finrank_add_le_add_deg (hP : PlacesDiscretePosDegree E FE) :
    ∀ A : HDiv E FE, 0 ≤ A → ∀ D : HDiv E FE, FiniteDimensional E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D) →
      FiniteDimensional E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (D + A)) ∧
      (Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (D + A)) : ℤ) ≤
        Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D) + HDiv.deg A := by
  intro A
  refine Finsupp.induction A ?_ ?_
  · intro _ D hD
    rw [add_zero]
    exact ⟨hD, by simp [HDiv.deg]⟩
  · intro a b f haf hb ih hA D hD
    have hfa : f a = 0 := Finsupp.notMem_support_iff.1 haf
    have hb0 : 0 ≤ b := by
      have := (Finsupp.le_def.1 hA) a
      simpa [hfa] using this
    have hf0 : 0 ≤ f := by
      rw [Finsupp.le_def]
      intro V
      by_cases hV : V = a
      · subst hV; rw [hfa]; simp
      · have := (Finsupp.le_def.1 hA) V
        simpa [Finsupp.single_apply, Ne.symm hV] using this
    obtain ⟨nb, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
    obtain ⟨h2f, h2⟩ := finrank_add_single_le_add_mul_deg hP a nb D hD
    obtain ⟨h1f, h1⟩ := ih hf0 (D + Finsupp.single a (nb : ℤ)) h2f
    rw [← add_assoc, CPMove_deg_add, CPMove_deg_single]
    refine ⟨h1f, ?_⟩
    have h2' : (Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (D + Finsupp.single a (nb : ℤ))) : ℤ) ≤
        Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D) + (nb : ℤ) * (a.deg : ℤ) := by exact_mod_cast h2
    linarith

theorem finrank_le_add_deg_sub_deg (hP : PlacesDiscretePosDegree E FE) {D D' : HDiv E FE} (h : D ≤ D')
    (hD : FiniteDimensional E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D)) :
    FiniteDimensional E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D') ∧
      (Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D') : ℤ) ≤
        Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D) + HDiv.deg D' - HDiv.deg D := by
  have h0 : 0 ≤ D' - D := by
    intro V; have := h V; simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub,
      Pi.sub_apply]; omega
  have e : D + (D' - D) = D' := by abel
  obtain ⟨h1, h2⟩ := finrank_add_le_add_deg hP (D' - D) h0 D hD
  rw [e, CPMove_deg_sub] at *
  exact ⟨h1, by linarith⟩

end H
end PadicSections
