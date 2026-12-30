import Mathlib

set_option backward.isDefEq.respectTransparency false
namespace ArthurParameters.GaloisExtensionPrimes
open NumberField IsDedekindDomain Module

abbrev Property := ∀ (E : Type) [Field E] [NumberField E], HeightOneSpectrum (𝓞 E) → Prop

def Reaches (Q : Property) (q r : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (v : _), Q E v ∧ v.asIdeal.absNorm = q ∧ v.asIdeal.ramificationIdx ℤ = r

variable {E M : Type} [Field E] [NumberField E] [Field M] [NumberField M] [Algebra E M] (v : HeightOneSpectrum (𝓞 E))
  (w : HeightOneSpectrum (𝓞 M)) {N l : ℕ} {Q : Property}

variable (M) in
theorem exists_over : ∃ w : HeightOneSpectrum (𝓞 M), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨P, m, o⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) v.asIdeal
  exact ⟨⟨P, m.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, o⟩

variable (E) in
theorem exists_under : ∃ v : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal :=
  ⟨⟨w.asIdeal.under _, inferInstance, Ideal.under_ne_bot _ w.ne_bot⟩, ⟨rfl⟩⟩

open scoped Pointwise in
variable (E) in
theorem card_stabilizer [IsGalois E M] :
    Nat.card (MulAction.stabilizer Gal(M/E) w.asIdeal) = w.asIdeal.ramificationIdx (𝓞 E) * w.asIdeal.inertiaDeg (𝓞 E) := by
  obtain ⟨v, _⟩ := exists_under E w
  rw [Ideal.card_stabilizer_eq v.asIdeal, Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(M/E),
    Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(M/E)]

variable (E) in
theorem mul_dvd [IsGalois E M] : w.asIdeal.ramificationIdx (𝓞 E) * w.asIdeal.inertiaDeg (𝓞 E) ∣ finrank E M := by
  rw [← card_stabilizer, ← IsGalois.card_aut_eq_finrank]
  exact Subgroup.card_subgroup_dvd_card _

end ArthurParameters.GaloisExtensionPrimes
