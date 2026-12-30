import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic

noncomputable section

namespace PadicSections
namespace G

theorem two_le_card_rootsField {p l : ℕ} {K : Type} [Field K] {D : HE.Datum K} {io ch}
    (hK : HE.EmbeddingWithCharacters p l D io ch) (b : ℕ) (hb : 1 ≤ b) : 2 ≤ HE.Qb l D b := by
  obtain ⟨hio, -, -, -, -, hlast⟩ := hK
  obtain ⟨-, -, hio1, -, -⟩ := hio
  by_contra hlt
  have hQ : HE.Qb l D b - 1 = 0 := by omega
  have h1m : (1 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_refl _, one_pow _⟩
  have hw : ∀ w : HE.Cl K, w ^ (HE.Qb l D b - 1) = io 1 := fun w => by rw [hQ, pow_zero, hio1]
  have e0 := hlast 0 b hb 1 (Subfield.one_mem _) h1m one_ne_zero 1 (Subgroup.one_mem _) 0 (hw 0)
  have e1 := hlast 0 b hb 1 (Subfield.one_mem _) h1m one_ne_zero 1 (Subgroup.one_mem _) 1 (hw 1)
  rw [e0] at e1
  simp at e1

theorem finite_rootsField_of_two_le_card {l : ℕ} {K : Type} [Field K] (D : HE.Datum K) (b : ℕ)
    (hQ : 2 ≤ HE.Qb l D b) : Finite (HE.rootsField D.Om l b) :=
  Nat.finite_of_card_ne_zero (by unfold HE.Qb at hQ; omega)

theorem charP_rootsField {p l : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K) (b : ℕ)
    (hp0 : (p : D.Om) = 0) : CharP (HE.rootsField D.Om l b) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
  apply Subtype.ext
  simpa using hp0

theorem exists_card_rootsField_eq_pow {p l : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K) (b : ℕ)
    (hp0 : (p : D.Om) = 0) (hQ : 2 ≤ HE.Qb l D b) : ∃ k, 1 ≤ k ∧ HE.Qb l D b = p ^ k := by
  have := finite_rootsField_of_two_le_card D b hQ
  have := charP_rootsField (l := l) D b hp0
  let _ := Fintype.ofFinite (HE.rootsField D.Om l b)
  obtain ⟨n, -, hn⟩ := FiniteField.card (HE.rootsField D.Om l b) p
  refine ⟨n, n.pos, ?_⟩
  unfold HE.Qb
  rw [Nat.card_eq_fintype_card, hn]

theorem rootsField_pow_card_sub_one {l : ℕ} {K : Type} [Field K] (D : HE.Datum K) (b : ℕ)
    (hQ : 2 ≤ HE.Qb l D b) (z : HE.rootsField D.Om l b) (hz : z ≠ 0) : z ^ (HE.Qb l D b - 1) = 1 := by
  have := finite_rootsField_of_two_le_card D b hQ
  let _ := Fintype.ofFinite (HE.rootsField D.Om l b)
  have h := FiniteField.pow_card_sub_one_eq_one z hz
  unfold HE.Qb
  rwa [Nat.card_eq_fintype_card]

theorem rootsField_mem_algebraicConstants {p l : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K) (b : ℕ)
    (hp0 : (p : D.Om) = 0) (hQ : 2 ≤ HE.Qb l D b) (z : HE.rootsField D.Om l b) :
    (z : D.Om) ∈ HE.algebraicConstants p D := by
  obtain ⟨k, hk, hQk⟩ := exists_card_rootsField_eq_pow D b hp0 hQ
  have := finite_rootsField_of_two_le_card D b hQ
  let _ := Fintype.ofFinite (HE.rootsField D.Om l b)
  refine ⟨k, hk, ?_⟩
  have h := FiniteField.pow_card z
  rw [← Nat.card_eq_fintype_card] at h
  change z ^ HE.Qb l D b = z at h
  rw [hQk] at h
  have h2 := congrArg (fun u : HE.rootsField D.Om l b => (u : D.Om)) h
  simpa using h2

end G
end PadicSections

end
