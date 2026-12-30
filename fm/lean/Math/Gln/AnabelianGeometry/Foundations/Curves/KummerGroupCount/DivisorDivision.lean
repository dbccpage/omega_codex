import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.DivisorResidues

namespace PadicSections
namespace G

open B

section DivisorDivision

variable {k F : Type} [Field k] [Field F] [Algebra k F]

noncomputable def divisorDivNat (n : ℕ) (D : HDiv k F) : HDiv k F :=
  Finsupp.mapRange (fun m : ℤ => m / n) (by simp) D

theorem divisorDivNat_smul {n : ℕ} {D : HDiv k F} (h : ∀ V, (n : ℤ) ∣ D V) : n • divisorDivNat n D = D := by
  ext V
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  simp only [divisorDivNat, Finsupp.mapRange_apply]
  exact Int.mul_ediv_cancel' (h V)

theorem divisorDivNat_inj {n : ℕ} (hn : 1 ≤ n) {A B : HDiv k F} (h : n • A = n • B) : A = B := by
  ext V
  have h1 := congrArg (fun D : HDiv k F => D V) h
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at h1
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact mul_left_cancel₀ hn0 h1

theorem divisorDivNat_deg {n : ℕ} (hn : 1 ≤ n) {D : HDiv k F} (h : ∀ V, (n : ℤ) ∣ D V)
    (h0 : degHom k F D = 0) : degHom k F (divisorDivNat n D) = 0 := by
  have h1 : degHom k F (n • divisorDivNat n D) = 0 := by rw [divisorDivNat_smul h]; exact h0
  rw [map_nsmul, nsmul_eq_mul] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 (by exact_mod_cast (by omega : n ≠ 0))
  · exact h2

theorem divisorDivNat_add {n : ℕ} (hn : 1 ≤ n) {A B : HDiv k F} (hA : ∀ V, (n : ℤ) ∣ A V)
    (hB : ∀ V, (n : ℤ) ∣ B V) : divisorDivNat n (A + B) = divisorDivNat n A + divisorDivNat n B := by
  have hAB : ∀ V, (n : ℤ) ∣ (A + B) V := fun V => by
    rw [Finsupp.add_apply]; exact dvd_add (hA V) (hB V)
  apply divisorDivNat_inj hn
  rw [divisorDivNat_smul hAB, smul_add, divisorDivNat_smul hA, divisorDivNat_smul hB]

theorem divisorDivNat_nsmul {n : ℕ} (hn : 1 ≤ n) (D : HDiv k F) : divisorDivNat n (n • D) = D := by
  apply divisorDivNat_inj hn
  rw [divisorDivNat_smul]
  intro V; rw [Finsupp.smul_apply, nsmul_eq_mul]; exact dvd_mul_right _ _

end DivisorDivision

end G
end PadicSections
