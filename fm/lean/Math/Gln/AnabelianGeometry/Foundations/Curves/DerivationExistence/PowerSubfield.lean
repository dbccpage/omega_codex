import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G
namespace PthPowerSubfieldDegree

variable {F : Type} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

abbrev E (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] : Subfield F := (frobenius F p).fieldRange

theorem pow_mem (x : F) : x ^ p ∈ E F p := RingHom.mem_fieldRange.2 ⟨x, by rw [frobenius_def]⟩

theorem mem_iff (x : F) : x ∈ E F p ↔ ∃ e : F, x = e ^ p := by
  constructor
  · rintro h
    obtain ⟨e, he⟩ := RingHom.mem_fieldRange.1 h
    exact ⟨e, by rw [← he, frobenius_def]⟩
  · rintro ⟨e, rfl⟩; exact pow_mem e

theorem minpoly_eq {τ : F} (hτ : τ ∉ E F p) :
    minpoly (E F p) τ = X ^ p - C (⟨τ ^ p, pow_mem τ⟩ : E F p) := by
  have hirr : Irreducible (X ^ p - C (⟨τ ^ p, pow_mem τ⟩ : E F p)) := by
    apply X_pow_sub_C_irreducible_of_prime hp.out
    intro b hb
    apply hτ
    obtain ⟨e, he⟩ := (mem_iff (b : F)).1 b.2
    have h1 : ((b : F)) ^ p = τ ^ p := by
      have := congrArg (fun z : E F p => (z : F)) hb
      simpa using this
    have h2 : (b : F) = τ := frobenius_inj F p (by rw [frobenius_def, frobenius_def, h1])
    rw [← h2]; exact b.2
  refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ hp.out.ne_zero)).symm
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  exact sub_self _

theorem finrank_adjoin {τ : F} (hτ : τ ∉ E F p) :
    Module.finrank (E F p) (IntermediateField.adjoin (E F p) {τ}) = p := by
  have hint : IsIntegral (E F p) τ := by
    refine ⟨X ^ p - C (⟨τ ^ p, pow_mem τ⟩ : E F p), monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    exact sub_self _
  rw [IntermediateField.adjoin.finrank hint, minpoly_eq hτ, natDegree_X_pow_sub_C]

end PthPowerSubfieldDegree
end PadicSections.G
