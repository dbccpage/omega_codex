import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.PointActionInjective
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section TId
variable {κ B : Type} [Field κ] [Field B] [Algebra κ B]

def SquareFrobeniusPower (l : ℕ) [ExpChar B l] (k : ℕ) : B →+* B := iterateFrobenius B l (2 * k)

theorem squareFrobeniusPower_apply (l : ℕ) [ExpChar B l] (k : ℕ) (z : B) : SquareFrobeniusPower l k z = z ^ (l ^ 2) ^ k := by
  rw [← pow_mul]; rfl

theorem pow_eq_self_of_isSupersingularParameter {l : ℕ} {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (k : ℕ) :
    (algebraMap κ B a) ^ (l ^ 2) ^ k = algebraMap κ B a := by
  rw [← map_pow, PadicSections.G.JacobianFrobeniusFixedField.pow_iter hS.2.1 k]

theorem exists_signed_prime_pow_smul_eq {l : ℕ} (hl : l.Prime) [CharP B l] [IsAlgClosed B] {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a)
    (h2 : (2 : B) ≠ 0) (h0 : algebraMap κ B a ≠ 0) (h1 : algebraMap κ B a ≠ 1) (k : ℕ) (P : PtL a B) :
    ∃ Q : PtL a B, (((ε : ℤ) * l) ^ k) • Q = P := by
  have : ExpChar B l := ExpChar.prime hl
  rcases PadicSections.G.LtL_TR_A.co_cases P with rfl | ⟨x, y, hP⟩
  · exact ⟨0, smul_zero _⟩
  have hq : 0 < (l ^ 2) ^ k := pow_pos (pow_pos hl.pos 2) k
  obtain ⟨x', hx'⟩ := IsAlgClosed.exists_pow_nat_eq x hq
  obtain ⟨y', hy'⟩ := IsAlgClosed.exists_pow_nat_eq y hq
  have he := legendre_equation_of_coords₂ hP
  have hz : SquareFrobeniusPower l k (y' ^ 2 - x' * (x' - 1) * (x' - algebraMap κ B a)) = 0 := by
    simp only [map_sub, map_mul, map_pow, map_one, squareFrobeniusPower_apply]
    rw [hx', hy', pow_eq_self_of_isSupersingularParameter hS k, he, sub_self]
  have he' : y' ^ 2 = x' * (x' - 1) * (x' - algebraMap κ B a) :=
    sub_eq_zero.1 ((SquareFrobeniusPower l k).injective (hz.trans (map_zero _).symm))
  have ns := legendre_nonsingular_of_equation₂ h2 h0 h1 he'
  refine ⟨.some x' y' ns, ?_⟩
  have c := PadicSections.G.LtL_TR_A.supersingular_coords_zsmul_pow_eq_frobenius_iterate (N := B) hS k (.some x' y' ns) x' y' ⟨ns, rfl⟩
  rw [hx', hy'] at c
  exact PadicSections.G.AutomorphismOnCurvePoints.co_eq c hP

theorem legendrePointMap_comp_frobenius {l : ℕ} (hl : l.Prime) [CharP B l] {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (T : B →+* B)
    (k : ℕ) (ht : T (algebraMap κ B a) = algebraMap κ B a)
    (ht' : (T.comp (@SquareFrobeniusPower B _ l (ExpChar.prime hl) k)) (algebraMap κ B a) = algebraMap κ B a)
    (h2 : (2 : B) ≠ 0) (h0 : algebraMap κ B a ≠ 0) (h1 : algebraMap κ B a ≠ 1) (P : PtL a B) :
    LegendrePointMap₂ _ ht' h2 h0 h1 P = LegendrePointMap₂ T ht h2 h0 h1 ((((ε : ℤ) * l) ^ k) • P) := by
  have : ExpChar B l := ExpChar.prime hl
  rcases PadicSections.G.LtL_TR_A.co_cases P with rfl | ⟨x, y, hP⟩
  · rw [smul_zero]; rfl
  have c1 := legendrePointMap_coordinates _ ht' h2 h0 h1 hP
  have c2 := legendrePointMap_coordinates T ht h2 h0 h1 (PadicSections.G.LtL_TR_A.supersingular_coords_zsmul_pow_eq_frobenius_iterate (N := B) hS k P x y hP)
  simp only [RingHom.comp_apply, squareFrobeniusPower_apply] at c1
  exact PadicSections.G.AutomorphismOnCurvePoints.co_eq c1 c2

end TId
end PadicSections.G.LocalCurveModels
