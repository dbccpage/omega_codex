import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Defs

namespace PadicSections
namespace G
namespace GreenBrauerCharacters
namespace DescChar

open Matrix

noncomputable def rep {G : Type} [Group G] {a : ℕ} (ρ : G →* GeneralLinearGroup (Fin a) ℂ) :
    Representation ℂ G (Fin a → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin a) (Fin a) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin a → ℂ)).toAlgHom.toMonoidHom.comp
    ((Units.coeHom _).comp ρ)

theorem rep_char {G : Type} [Group G] {a : ℕ} (ρ : G →* GeneralLinearGroup (Fin a) ℂ) (g : G) :
    (rep ρ).character g = ((ρ g : GeneralLinearGroup (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ).trace := by
  simp only [rep, Representation.character, MonoidHom.comp_apply]
  exact Matrix.trace_toLin'_eq _

theorem exists_int_innerProduct_rep_characters {G : Type} [Group G] [Fintype G] {a b : ℕ} (ρ : G →* GeneralLinearGroup (Fin a) ℂ)
    (σ : G →* GeneralLinearGroup (Fin b) ℂ) :
    ∃ z : ℤ, (Nat.card G : ℂ)⁻¹ * ∑ g : G,
      ((σ g : GeneralLinearGroup (Fin b) ℂ) : Matrix (Fin b) (Fin b) ℂ).trace *
      ((ρ g⁻¹ : GeneralLinearGroup (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ).trace = z := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (rep ρ) (rep σ)
  simp only [rep_char] at this
  exact ⟨_, this.trans (Int.cast_natCast _).symm⟩

theorem virtualCharacter_innerProduct_eq_intCast {G : Type} [Group G] [Fintype G] (φ ψ : G → ℂ) (hφ : IsVirtualCharacter₂ φ) (hψ : IsVirtualCharacter₂ ψ) :
    ∃ z : ℤ, (Nat.card G : ℂ)⁻¹ * ∑ g : G, ψ g * φ g⁻¹ = z := by
  obtain ⟨a, b, ρ₁, ρ₂, hρ⟩ := hφ
  obtain ⟨c, d, σ₁, σ₂, hσ⟩ := hψ
  obtain ⟨z1, h1⟩ := exists_int_innerProduct_rep_characters ρ₁ σ₁
  obtain ⟨z2, h2⟩ := exists_int_innerProduct_rep_characters ρ₂ σ₁
  obtain ⟨z3, h3⟩ := exists_int_innerProduct_rep_characters ρ₁ σ₂
  obtain ⟨z4, h4⟩ := exists_int_innerProduct_rep_characters ρ₂ σ₂
  refine ⟨z1 - z2 - z3 + z4, ?_⟩
  push_cast
  rw [← h1, ← h2, ← h3, ← h4]
  simp only [hρ, hσ, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

noncomputable def cd {G : Type} [Group G] {a : ℕ} (ρ : G →* GeneralLinearGroup (Fin a) ℂ) :
    G →* GeneralLinearGroup (Fin a) ℂ :=
  MonoidHom.toHomUnits
    { toFun := fun g => ((ρ g⁻¹ : GeneralLinearGroup (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ)ᴴ
      map_one' := by simp
      map_mul' := fun g h => by
        simp only [_root_.mul_inv_rev, map_mul, Units.val_mul, conjTranspose_mul] }

theorem trace_eq_star_trace_inv {G : Type} [Group G] {a : ℕ} (ρ : G →* GeneralLinearGroup (Fin a) ℂ) (g : G) :
    ((cd ρ g : GeneralLinearGroup (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ).trace =
      star (((ρ g⁻¹ : GeneralLinearGroup (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ).trace) := by
  simp [cd, trace_conjTranspose]

theorem virtualCharacter_star_inv {G : Type} [Group G] (φ : G → ℂ) (hφ : IsVirtualCharacter₂ φ) : IsVirtualCharacter₂ (fun g => star (φ g⁻¹)) := by
  obtain ⟨a, b, ρ₁, ρ₂, hρ⟩ := hφ
  exact ⟨a, b, cd ρ₁, cd ρ₂, fun g => by simp [trace_eq_star_trace_inv, hρ]⟩

theorem virtualCharacter_neg₂ {G : Type} [Group G] (φ : G → ℂ) (hφ : IsVirtualCharacter₂ φ) : IsVirtualCharacter₂ (fun g => - φ g) := by
  obtain ⟨a, b, ρ₁, ρ₂, hρ⟩ := hφ
  exact ⟨b, a, ρ₂, ρ₁, fun g => by simp [hρ]⟩

theorem virtualCharacter_one {G : Type} [Group G] : IsVirtualCharacter₂ (fun _ : G => (1 : ℂ)) :=
  ⟨1, 0, 1, 1, fun g => by simp⟩

end DescChar
end GreenBrauerCharacters
end G
end PadicSections
