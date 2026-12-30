import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.SeparatingUniformizer.PowerSubfield
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G

variable {F : Type} [Field F] (l : ℕ) [Fact l.Prime] [CharP F l]

theorem adjoin_frobeniusPowerSubfield_eq_top_of_not_pow [FiniteDimensional (FrobeniusPowerSubfield F l) F]
    (hle : Module.finrank (FrobeniusPowerSubfield F l) F ≤ l) {t : F} (ht : ∀ b : F, b ^ l ≠ t) :
    (FrobeniusPowerSubfield F l)⟮t⟯ = ⊤ := by
  have hp : l.Prime := Fact.out
  set a : FrobeniusPowerSubfield F l := ⟨t ^ l, pow_mem_frobeniusPowerSubfield l t⟩ with ha
  have hirr : Irreducible (X ^ l - C a) := by
    refine X_pow_sub_C_irreducible_of_prime hp (fun b hb => ?_)
    obtain ⟨c, hc⟩ := (mem_frobeniusPowerSubfield l).1 b.2
    have h1 : ((b : F)) ^ l = t ^ l := by
      have := congrArg Subtype.val hb; simpa [ha] using this
    rw [← hc] at h1
    exact ht c (frobenius_inj F l (by simpa [frobenius_def] using h1))
  have hmon := monic_X_pow_sub_C a hp.ne_zero
  have hroot : aeval t (X ^ l - C a) = 0 := by simp; exact sub_eq_zero.mpr rfl
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  have hint : IsIntegral (FrobeniusPowerSubfield F l) t := ⟨_, hmon, by simpa [aeval_def] using hroot⟩
  have hdeg : Module.finrank (FrobeniusPowerSubfield F l) (FrobeniusPowerSubfield F l)⟮t⟯ = l := by
    rw [adjoin.finrank hint, ← hmin, natDegree_X_pow_sub_C]
  refine eq_of_le_of_finrank_le le_top ?_
  rw [finrank_top', hdeg]; exact hle

end PadicSections.G
