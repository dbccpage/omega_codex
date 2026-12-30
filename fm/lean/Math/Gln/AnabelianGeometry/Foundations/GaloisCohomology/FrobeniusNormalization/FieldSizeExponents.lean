import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FiniteLevel

noncomputable section

namespace PadicSections
namespace G
namespace ConstantFieldTowerCard

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem finite_rootsField₂ (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] (b : ℕ) :
    Finite (rootsField D.Om l b) := (rootsField_finite p l hp hl hpl b (F := D.Om)).to_subtype

theorem exists_Qb_eq_prime_pow (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] (b : ℕ) :
    ∃ a, 0 < a ∧ Qb l D b = p ^ a := by
  haveI := finite_rootsField₂ (D := D) hp hl hpl b
  letI : Fintype (rootsField D.Om l b) := Fintype.ofFinite _
  obtain ⟨n, -, hn⟩ := FiniteField.card (rootsField D.Om l b) p
  exact ⟨n, n.pos, by rw [Qb, Nat.card_eq_fintype_card, hn]⟩

theorem pow_dvd_Qb_sub_one (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] (hO : OmAx l D)
    (b : ℕ) : l ^ b ∣ Qb l D b - 1 := by
  haveI := finite_rootsField₂ (D := D) hp hl hpl b
  letI : Fintype (rootsField D.Om l b) := Fintype.ofFinite _
  obtain ⟨z, hz⟩ := hO.1 b
  have hzm : z ∈ rootsField D.Om l b := Subfield.subset_closure hz.pow_eq_one
  have hz0 : (⟨z, hzm⟩ : rootsField D.Om l b) ≠ 0 := by
    intro h
    exact hz.ne_zero (pow_ne_zero _ hl.ne_zero) (congrArg Subtype.val h)
  have h1 := FiniteField.pow_card_sub_one_eq_one _ hz0
  rw [Qb, Nat.card_eq_fintype_card]
  exact hz.dvd_of_pow_eq_one _ (by simpa using congrArg Subtype.val h1)

theorem rootsField_le_succ (b : ℕ) : rootsField D.Om l b ≤ rootsField D.Om l (b + 1) := by
  unfold rootsField
  apply Subfield.closure_mono
  intro x hx
  simp only [Set.mem_setOf_eq] at *
  rw [pow_succ, pow_mul, hx, one_pow]

theorem exponent_dvd_of_Qb_eq_pow (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p] (b a a' : ℕ)
    (ha : Qb l D b = p ^ a) (ha' : Qb l D (b + 1) = p ^ a') : a ∣ a' := by
  haveI := finite_rootsField₂ (D := D) hp hl hpl b
  haveI := finite_rootsField₂ (D := D) hp hl hpl (b + 1)
  letI : Fintype (rootsField D.Om l b) := Fintype.ofFinite _
  letI : Fintype (rootsField D.Om l (b + 1)) := Fintype.ofFinite _
  letI : Algebra (rootsField D.Om l b) (rootsField D.Om l (b + 1)) :=
    (Subfield.inclusion (rootsField_le_succ (D := D) b)).toAlgebra
  have h := Module.card_eq_pow_finrank (K := rootsField D.Om l b) (V := rootsField D.Om l (b + 1))
  rw [Qb, Nat.card_eq_fintype_card] at ha ha'
  rw [ha, ha', ← pow_mul] at h
  exact ⟨_, Nat.pow_right_injective hp.two_le h⟩

end ConstantFieldTowerCard
end G
end PadicSections
