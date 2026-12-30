import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.RisingStep
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.PlaceIndicator
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.LocalExponentValues

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

theorem le_ceilOrderStep_add_mul (p : ℕ) [NeZero p] (ka d E G : ℤ) (hka : ((p : ℤ) - 1) * (d - 1) ≤ ka)
    (hE : 0 ≤ E) : d - E + G ≤ ceilOrderStep p ka (d - E + (p : ℤ) * G) := by
  unfold ceilOrderStep
  have hp : (1 : ℚ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hp0 : (0 : ℚ) < p := by linarith
  rw [Int.le_ceil_iff, lt_div_iff₀ hp0]
  have hk : (((p : ℤ) - 1) * (d - 1) : ℤ) ≤ (ka : ℚ) := by exact_mod_cast hka
  have hE' : (0 : ℚ) ≤ E := by exact_mod_cast hE
  push_cast at hk ⊢
  nlinarith

theorem psi_image_divisorSpace_subset (p : ℕ) [NeZero p] (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Dp : PsiSemilinearData.Dat Kt p)
    (de : B.HDiv k0 C) (hC : ∀ c ∈ C, PsiSemilinearData.psi Dp c ∈ C)
    (hka : ∀ P : B.HPlace k0 C, ∃ ka : ℤ, KaP p C Dp P ka ∧ ((p : ℤ) - 1) * (de P - 1) ≤ ka)
    (E G : B.HPlace k0 C → ℤ) (hE : ∀ P, 0 ≤ E P) :
    PsiSemilinearData.psi Dp '' ShiftedRiemannRochSpace C de (fun P => E P - p * G P) ⊆ ShiftedRiemannRochSpace C de (fun P => E P - G P) := by
  rintro _ ⟨x, ⟨c, rfl, hc⟩, rfl⟩
  refine ⟨⟨PsiSemilinearData.psi Dp c, hC c c.2⟩, rfl, fun P => ?_⟩
  obtain ⟨ka, hk, hb⟩ := hka P
  have h1 : PsiSemilinearData.psi Dp (c : Kt) ∈ ElementsOfOrderAtLeast C P (ceilOrderStep p ka (de P - E P + (p : ℤ) * G P)) := by
    have := (Set.ext_iff.1 (hk (de P - E P + (p : ℤ) * G P)) (PsiSemilinearData.psi Dp c)).1
      ⟨c, ⟨c, rfl, by have h := hc P; dsimp only at h; rwa [show de P - (E P - p * G P) = de P - E P + (p : ℤ) * G P by ring] at h⟩, rfl⟩
    exact this
  obtain ⟨c', hc', hc'o⟩ := h1
  have e : c' = ⟨PsiSemilinearData.psi Dp c, hC c c.2⟩ := Subtype.ext hc'
  rw [← e]
  have := absP_mono P.2.2 hc'o (le_ceilOrderStep_add_mul p ka (de P) (E P) (G P) hb (hE P))
  dsimp only
  rwa [show de P - (E P - G P) = de P - E P + G P by ring]

end InverseFrobeniusLinearOrders
end G
end PadicSections
