import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.SubgroupClosure
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.step178

theorem arith1 (a k r B P : ℕ) (ha : 7 ≤ a) (hP : 7 * a ≤ P) (h : (k + r) * (a - 1) < B * a + a) :
    (k + P + 3 + r) * (a - 1) ≤ (B + P - 1) * a := by
  obtain ⟨q, rfl⟩ : ∃ q, a = q + 1 := ⟨a - 1, by omega⟩
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [show B + (P' + 1) - 1 = B + P' by omega]
  nlinarith

theorem arith2 (a k r B P1 : ℕ) (ha : 7 ≤ a) (hP1 : 1 ≤ P1)
    (h : (k + 2 * P1 + 2 + r) * (a - 1) < B * a + a) : P1 ≤ B ∧ (k + r) * (a - 1) ≤ (B - P1) * a := by
  obtain ⟨q, rfl⟩ : ∃ q, a = q + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  have hB : P1 ≤ B := by nlinarith
  refine ⟨hB, ?_⟩
  obtain ⟨B', rfl⟩ : ∃ B', B = P1 + B' := ⟨B - P1, by omega⟩
  rw [Nat.add_sub_cancel_left]
  nlinarith

theorem arith3 (a k r B P1 : ℕ) (ha : 7 ≤ a) (hP1 : 1 ≤ P1) (hB : P1 ≤ B)
    (h : (k + 2 * P1 + 2 + r) * (a - 1) < B * a + a) :
    (k + 2 * P1 + a * P1 - 1 + r) * (a - 1) ≤ (B - P1 + (a * P1 - 1)) * a := by
  obtain ⟨q, rfl⟩ : ∃ q, a = q + 1 := ⟨a - 1, by omega⟩
  obtain ⟨B', rfl⟩ : ∃ B', B = P1 + B' := ⟨B - P1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at h ⊢
  obtain ⟨P1', rfl⟩ : ∃ P1', P1 = P1' + 1 := ⟨P1 - 1, by omega⟩
  rw [show k + 2 * (P1' + 1) + (q + 1) * (P1' + 1) - 1 + r = k + 2 * (P1' + 1) + (q + 1) * P1' + q + r by
    ring_nf; omega]
  rw [show B' + ((q + 1) * (P1' + 1) - 1) = B' + (q + 1) * P1' + q by ring_nf; omega]
  nlinarith

theorem arith4 (a k r B : ℕ) (ha : 7 ≤ a) (h : (k + 2 + r) * (a - 1) < B * a + a) :
    (k + r) * (a - 1) ≤ B * a := by
  obtain ⟨q, rfl⟩ : ∃ q, a = q + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  nlinarith

end ArtinGaloisProofs.step178
