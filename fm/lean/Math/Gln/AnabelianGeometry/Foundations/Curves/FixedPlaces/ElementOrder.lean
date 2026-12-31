import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.HurwitzStatements

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem orderOf_eq_prime_pow_succ_of_ne_one {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {l a : ℕ} (hl : l.Prime)
    (hd : Module.finrank F E = l ^ a) (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) :
    ∃ b : ℕ, orderOf σ = l ^ (b + 1) := by
  have hdvd : orderOf σ ∣ l ^ a := by
    rw [← hd, ← IsGalois.card_aut_eq_finrank]
    exact orderOf_dvd_natCard σ
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hl).1 hdvd
  rcases c with _ | b
  · exact absurd (orderOf_eq_one_iff.1 (by simpa using hc)) hσ
  · exact ⟨b, hc⟩

theorem primePowerDegree_fin {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {l a : ℕ} (hl : l.Prime)
    (hd : Module.finrank F E = l ^ a) (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) :
    letI : Algebra (fixedField (Subgroup.zpowers σ)) (fixedField (Subgroup.zpowers (σ ^ l))) :=
      (IntermediateField.inclusion (fixedField_zpowers_le_fixedField_zpowers_pow σ l)).toRingHom.toAlgebra
    Module.finrank (fixedField (Subgroup.zpowers σ)) (fixedField (Subgroup.zpowers (σ ^ l))) = l := by
  let _ : Algebra (fixedField (Subgroup.zpowers σ)) (fixedField (Subgroup.zpowers (σ ^ l))) :=
    (IntermediateField.inclusion (fixedField_zpowers_le_fixedField_zpowers_pow σ l)).toRingHom.toAlgebra
  obtain ⟨b, hb⟩ := orderOf_eq_prime_pow_succ_of_ne_one hl hd σ hσ
  have : IsScalarTower (fixedField (Subgroup.zpowers σ)) (fixedField (Subgroup.zpowers (σ ^ l))) E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 := finrank_fixedField_eq_card (Subgroup.zpowers σ)
  have h2 := finrank_fixedField_eq_card (Subgroup.zpowers (σ ^ l))
  rw [Nat.card_zpowers] at h1 h2
  rw [orderOf_pow' _ hl.ne_zero, hb] at h2
  have hg : Nat.gcd (l ^ (b + 1)) l = l := Nat.gcd_eq_right (dvd_pow_self l (Nat.succ_ne_zero b))
  rw [hg, pow_succ, Nat.mul_div_cancel _ hl.pos] at h2
  have ht := Module.finrank_mul_finrank (fixedField (Subgroup.zpowers σ))
    (fixedField (Subgroup.zpowers (σ ^ l))) E
  rw [h1, h2, hb, pow_succ, mul_comm] at ht
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos b) ht

end G
end PadicSections
