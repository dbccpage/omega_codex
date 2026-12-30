import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.MonicCoefficients
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Multiplicativity
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.GaussSumNonzero

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace QuadraticPolyCharacterSums

open QuadraticPolyCharacterCoeff

variable {F : Type} [Field F] [Fintype F] {ψ χ : F → AlgebraicClosure ℚ} (t₀ : F)

abbrev A (ψ χ : F → AlgebraicClosure ℚ) (t₀ : F) (n : ℕ) : AlgebraicClosure ℚ :=
  ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree = n}, QuadraticPolyCharacter ψ χ t₀ f

lemma A0 (h0 : ψ 0 = 1) (c1 : χ 1 = 1) : A ψ χ t₀ 0 = 1 := by
  rw [A, sum_eq, Fintype.sum_unique]
  have : phi 0 (default : Fin 0 → F) = 1 := by simp [phi]
  rw [this, quadraticPolyCharacter_one t₀ h0 c1]

lemma A1 : A ψ χ t₀ 1 = TwistedQuadraticSum ψ χ t₀ := by
  rw [A, sum_eq, TwistedQuadraticSum]
  refine Fintype.sum_equiv ((Equiv.funUnique (Fin 1) F).trans (Equiv.neg F)) _ _ (fun c => ?_)
  rw [quadraticPolyCharacter_phi_one]
  simp only [Equiv.trans_apply, Equiv.funUnique_apply, Equiv.neg_apply]
  congr 2
  simp [Fin.default_eq_zero]
  ring

lemma A2 (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) : A ψ χ t₀ 2 = QuadraticGaussSumProduct ψ χ t₀ := by
  rw [A, sum_eq, Finset.sum_congr rfl (fun c _ => lam_phi ψ χ t₀ 2 le_rfl c)]
  have e1 : ∑ c : Fin 2 → F, ψ (c ⟨2 - 1, by omega⟩ ^ 2 - 2 * c ⟨2 - 2, by omega⟩ -
      t₀ * c ⟨2 - 1, by omega⟩) * χ ((-1) ^ 2 * c ⟨0, by omega⟩) =
      ∑ x : F × F, ψ (x.2 ^ 2 - 2 * x.1 - t₀ * x.2) * χ x.1 := by
    refine Fintype.sum_equiv (finTwoArrowEquiv F) _ _ (fun c => ?_)
    simp only [finTwoArrowEquiv_apply]
    norm_num
  rw [e1, Fintype.sum_prod_type, QuadraticGaussSumProduct, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Fintype.sum_equiv (Equiv.neg F) _ _ (fun b => ?_)
  simp only [Equiv.neg_apply]
  rw [← mul_assoc, ← hadd]
  congr 3
  ring

lemma A3 (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (hne : ∃ a, ψ a ≠ 1) (h2 : (2 : F) ≠ 0)
    (n : ℕ) (hn : 3 ≤ n) : A ψ χ t₀ n = 0 := by
  rw [A, sum_eq]
  obtain ⟨a, ha⟩ := hne
  let j : Fin n := ⟨n - 2, by omega⟩
  let s : Fin n → F := Pi.single j (-(a / 2))
  have s1 : s ⟨n - 1, by omega⟩ = 0 :=
    Pi.single_eq_of_ne (by simp only [j, ne_eq, Fin.mk.injEq]; omega) _
  have s0 : s ⟨0, by omega⟩ = 0 :=
    Pi.single_eq_of_ne (by simp only [j, ne_eq, Fin.mk.injEq]; omega) _
  have sj : s j = -(a / 2) := Pi.single_eq_same _ _
  have key : ∀ c : Fin n → F, QuadraticPolyCharacter ψ χ t₀ (phi n (c + s)) = ψ a * QuadraticPolyCharacter ψ χ t₀ (phi n c) := by
    intro c
    rw [lam_phi ψ χ t₀ n (by omega), lam_phi ψ χ t₀ n (by omega)]
    simp only [Pi.add_apply]
    rw [s1, s0, show (⟨n - 2, by omega⟩ : Fin n) = j from rfl, sj]
    simp only [add_zero]
    rw [← mul_assoc, ← hadd]
    congr 2
    field_simp
    ring
  have hsum : ∑ c : Fin n → F, QuadraticPolyCharacter ψ χ t₀ (phi n (c + s)) =
      ∑ c : Fin n → F, QuadraticPolyCharacter ψ χ t₀ (phi n c) :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ (fun c => rfl)
  simp_rw [key] at hsum
  rw [← Finset.mul_sum] at hsum
  have h3 : (1 - ψ a) * ∑ c : Fin n → F, QuadraticPolyCharacter ψ χ t₀ (phi n c) = 0 := by
    rw [sub_mul, one_mul, hsum, sub_self]
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h).symm ha
  · exact h

end QuadraticPolyCharacterSums
end G
end PadicSections
