import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoPointCount.PolynomialCharacter
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.MonicCoefficients
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.GaussSumNonzero

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace MonicPolynomialCharacterSums

open QuadraticPolyCharacterCoeff

variable {F : Type} [Field F] [Fintype F] {ψ χ : F → AlgebraicClosure ℚ} (t : F)

abbrev A (ψ χ : F → AlgebraicClosure ℚ) (t : F) (n : ℕ) : AlgebraicClosure ℚ :=
  ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree = n}, KloostermanPolyCharacter ψ χ t f

lemma lam_phi (n : ℕ) (hn : 2 ≤ n) (c : Fin n → F) :
    KloostermanPolyCharacter ψ χ t (phi n c) =
      ψ (-(c ⟨n - 1, by omega⟩) - t * (c ⟨1, by omega⟩ / c ⟨0, by omega⟩)) *
        χ ((-1) ^ n * c ⟨0, by omega⟩) := by
  unfold KloostermanPolyCharacter
  rw [phi_natDegree, if_pos (by omega)]
  have e1 := phi_coeff n c ⟨n - 1, by omega⟩
  have e2 := phi_coeff n c ⟨1, by omega⟩
  have e0 := phi_coeff n c ⟨0, by omega⟩
  simp only at e1 e2 e0
  rw [e1, e2, e0]

lemma kloostermanPolyCharacter_degree_one (c : Fin 1 → F) :
    KloostermanPolyCharacter ψ χ t (phi 1 c) = ψ (-(c 0) - t * (1 / c 0)) * χ (-(c 0)) := by
  unfold KloostermanPolyCharacter
  have hl : (phi 1 c).coeff 1 = 1 := by
    have := (phi_monic 1 c).coeff_natDegree
    rwa [phi_natDegree] at this
  rw [phi_natDegree, if_pos le_rfl, hl]
  have e0 := phi_coeff 1 c 0
  simp only [Fin.val_zero] at e0
  rw [e0]
  simp

lemma A0 (h0 : ψ 0 = 1) (c1 : χ 1 = 1) : A ψ χ t 0 = 1 := by
  rw [A, sum_eq]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have : phi (F := F) 0 default = 1 := by simp [phi]
  rw [this]
  exact kloostermanPolyCharacter_one t h0 c1

lemma A1 : A ψ χ t 1 = TwistedKloostermanSum ψ χ t := by
  rw [A, sum_eq, TwistedKloostermanSum]
  refine Fintype.sum_equiv ((Equiv.funUnique (Fin 1) F).trans (Equiv.neg F)) _ _ (fun c => ?_)
  rw [kloostermanPolyCharacter_degree_one]
  simp only [Equiv.trans_apply, Equiv.funUnique_apply, Equiv.neg_apply]
  simp only [Fin.default_eq_zero, inv_neg]
  congr 2
  ring

open Classical in
lemma inner (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (hne : ∃ a, ψ a ≠ 1) (k : F) :
    ∑ b : F, ψ (b * k) = if k = 0 then (Fintype.card F : AlgebraicClosure ℚ) else 0 := by
  split_ifs with hk
  · simp [hk, h0]
  · simp_rw [mul_comm _ k]
    exact GaussSumProductNonzero.sum_psi_mul h0 hadd hne k hk

lemma A2 (h0 : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (hne : ∃ a, ψ a ≠ 1)
    (c0 : χ 0 = 0) (ht : t ≠ 0) :
    A ψ χ t 2 = (Fintype.card F : AlgebraicClosure ℚ) * χ (-t) := by
  rw [A, sum_eq, Finset.sum_congr rfl (fun c _ => lam_phi t 2 le_rfl c)]
  have e1 : ∑ c : Fin 2 → F, ψ (-(c ⟨2 - 1, by omega⟩) - t * (c ⟨1, by omega⟩ / c ⟨0, by omega⟩)) *
      χ ((-1) ^ 2 * c ⟨0, by omega⟩) =
      ∑ x : F × F, χ x.1 * ψ (x.2 * (-1 - t / x.1)) := by
    refine Fintype.sum_equiv (finTwoArrowEquiv F) _ _ (fun c => ?_)
    simp only [finTwoArrowEquiv_apply]
    norm_num
    rw [mul_comm]
    congr 2
    ring
  rw [e1, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, inner h0 hadd hne]
  rw [Finset.sum_eq_single (-t)]
  · rw [if_pos (by rw [div_neg, div_self ht]; ring)]
    ring
  · intro b _ hb
    by_cases hb0 : b = 0
    · simp [hb0, c0]
    rw [if_neg]
    · simp
    intro h
    apply hb
    field_simp at h
    linear_combination -h
  · simp

lemma A3 (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (hne : ∃ a, ψ a ≠ 1)
    (n : ℕ) (hn : 3 ≤ n) : A ψ χ t n = 0 := by
  rw [A, sum_eq]
  obtain ⟨a, ha⟩ := hne
  let j : Fin n := ⟨n - 1, by omega⟩
  let s : Fin n → F := Pi.single j (-a)
  have s1 : s ⟨1, by omega⟩ = 0 :=
    Pi.single_eq_of_ne (by simp only [j, ne_eq, Fin.mk.injEq]; omega) _
  have s0 : s ⟨0, by omega⟩ = 0 :=
    Pi.single_eq_of_ne (by simp only [j, ne_eq, Fin.mk.injEq]; omega) _
  have sj : s j = -a := Pi.single_eq_same _ _
  have key : ∀ c : Fin n → F,
      KloostermanPolyCharacter ψ χ t (phi n (c + s)) = ψ a * KloostermanPolyCharacter ψ χ t (phi n c) := by
    intro c
    rw [lam_phi t n (by omega), lam_phi t n (by omega)]
    simp only [Pi.add_apply]
    rw [s1, s0, show (⟨n - 1, by omega⟩ : Fin n) = j from rfl, sj]
    simp only [add_zero]
    rw [← mul_assoc, ← hadd]
    congr 2
    ring
  have hsum : ∑ c : Fin n → F, KloostermanPolyCharacter ψ χ t (phi n (c + s)) =
      ∑ c : Fin n → F, KloostermanPolyCharacter ψ χ t (phi n c) :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ (fun c => rfl)
  simp_rw [key] at hsum
  rw [← Finset.mul_sum] at hsum
  have h3 : (1 - ψ a) * ∑ c : Fin n → F, KloostermanPolyCharacter ψ χ t (phi n c) = 0 := by
    rw [sub_mul, one_mul, hsum, sub_self]
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h).symm ha
  · exact h

end MonicPolynomialCharacterSums
end G
end PadicSections
