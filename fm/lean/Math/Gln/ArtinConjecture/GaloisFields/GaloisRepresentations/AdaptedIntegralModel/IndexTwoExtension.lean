import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.SchurLemma
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.TwistedConjugation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix Classical
open ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section extn
variable {n : ℕ} {A : Type} [CommRing A] {Γ₀ : Type} [Group Γ₀]

def sgn (H : Subgroup Γ₀) (g : Γ₀) : ℤˣ := if g ∈ H then 1 else -1

theorem sgn_mul {Γ H : Subgroup Γ₀} (hH : H ≤ Γ) (hflip : ∀ a ∈ Γ, ∀ b ∈ Γ, a ∉ H → b ∉ H → a * b ∈ H) :
    ∀ a ∈ Γ, ∀ b ∈ Γ, sgn H (a * b) = sgn H a * sgn H b := by
  intro a ha b hb
  by_cases h1 : a ∈ H <;> by_cases h2 : b ∈ H
  · simp [sgn, h1, h2, H.mul_mem h1 h2]
  · have : a * b ∉ H := fun h => h2 (by simpa using H.mul_mem (H.inv_mem h1) h)
    simp [sgn, h1, h2, this]
  · have : a * b ∉ H := fun h => h1 (by simpa using H.mul_mem h (H.inv_mem h2))
    simp [sgn, h1, h2, this]
  · simp [sgn, h1, h2, hflip a ha b hb h1 h2]

def indexTwoExtension (H : Subgroup Γ₀) (R : Γ₀ → GL (Fin n) A) (c : Γ₀) (X : GL (Fin n) A) (g : Γ₀) : GL (Fin n) A :=
  if g ∈ H then R g else R (g * c) * X

theorem ext_hom {Γ H : Subgroup Γ₀} (hH : H ≤ Γ) (hflip : ∀ a ∈ Γ, ∀ b ∈ Γ, a ∉ H → b ∉ H → a * b ∈ H)
    (R : Γ₀ → GL (Fin n) A) (hR : ∀ a ∈ H, ∀ b ∈ H, R (a * b) = R a * R b) {c : Γ₀} (hcΓ : c ∈ Γ) (hcH : c ∉ H)
    (hcc : c * c = 1) (X : GL (Fin n) A) (hX : ∀ g ∈ H, R (c * g * c⁻¹) = X * inverseTranspose₆ (R g) * X⁻¹)
    (hXs : X * inverseTranspose₆ X = 1) : IsTwistedGroupHom (sgn H) Γ (indexTwoExtension H R c X) := by
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have memc : ∀ g ∈ Γ, g ∉ H → g * c ∈ H := fun g hg h => hflip g hg c hcΓ h hcH
  have hX' : ∀ g ∈ H, R (c * g * c) = X * inverseTranspose₆ (R g) * X⁻¹ := fun g h => by
    have := hX g h; rwa [hci] at this
  intro a ha b hb
  by_cases h1 : a ∈ H <;> by_cases h2 : b ∈ H
  · simp [indexTwoExtension, sgn, h1, h2, H.mul_mem h1 h2, th_one, hR a h1 b h2]
  · have h3 : a * b ∉ H := fun h => h2 (by simpa using H.mul_mem (H.inv_mem h1) h)
    simp only [indexTwoExtension, sgn, h1, h2, h3, if_true, if_false, th_one]
    rw [mul_assoc a b c, hR a h1 _ (memc b hb h2), mul_assoc]
  · have h3 : a * b ∉ H := fun h => h1 (by simpa using H.mul_mem h (H.inv_mem h2))
    simp only [indexTwoExtension, sgn, h1, h2, h3, if_true, if_false, th_neg]
    have e : a * b * c = (a * c) * (c * b * c) := by
      rw [show (a * c) * (c * b * c) = a * (c * c) * b * c by group, hcc]; group
    rw [e, hR _ (memc a ha h1) _ (by
      have : c * b ∉ H := fun h => hcH (by simpa using H.mul_mem h (H.inv_mem h2))
      exact hflip _ (Γ.mul_mem hcΓ (hH h2)) c hcΓ this hcH), hX' b h2]
    group
  · have h3 : a * b ∈ H := hflip a ha b hb h1 h2
    simp only [indexTwoExtension, sgn, h1, h2, h3, if_true, if_false, th_neg]
    have hcb : c * b ∈ H := by
      have := hflip c hcΓ b hb hcH h2; exact this
    have e1 : X * inverseTranspose₆ (R (b * c)) = R (c * b) * X := by
      have := hX' (b * c) (memc b hb h2)
      rw [show c * (b * c) * c = c * b * (c * c) by group, hcc, mul_one] at this
      rw [this]; group
    rw [invTranspose_mul₅, show R (a * c) * X * (inverseTranspose₆ (R (b * c)) * inverseTranspose₆ X) = R (a * c) * (X * inverseTranspose₆ (R (b * c))) * inverseTranspose₆ X
      by group, e1, show R (a * c) * (R (c * b) * X) * inverseTranspose₆ X = R (a * c) * R (c * b) * (X * inverseTranspose₆ X) by group,
      hXs, mul_one, ← hR _ (memc a ha h1) _ hcb, show a * c * (c * b) = a * (c * c) * b by group, hcc, mul_one]
end extn
end ArtinGaloisProofs.SchurConjugationElimination
