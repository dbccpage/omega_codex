import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.PolynomialCriterion

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem GrdNineAForms_of (hE : ExistsRingOverGaussValuation) (hC : MemGaussRingIffCharpolyCoeff)
    (hK : CharpolyCoeffInCoordinates) : IntegralLatticeCutOutByForms := by
  intro k₁ L _ _ _ p O z hS U hU hUA
  classical
  haveI : FiniteDimensional (IntermediateField.adjoin k₁ {z}) L :=
    KummerReductionSourceData.finiteDimensional_adjoin_of_isSeparable₂ hS.2.2.2.2.1 z hS.2.2.2.2.2.2
  have hPoly := grdNineAFormsPoly_of hE k₁ L p O z hS
  set d := Module.finrank (IntermediateField.adjoin k₁ {z}) L with hd
  have hd1 : 1 ≤ d := Module.finrank_pos
  obtain ⟨r, φ, D, Q, hQh, hQc⟩ := hK k₁ L p z hS U hU hUA
  let F : Fin (d * D) → MvPolynomial (Fin r) k₁ := fun j =>
    Q (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 ^
      (d.factorial / (d - (finProdFinEquiv.symm j).1))
  have hexp : ∀ i : Fin d, d.factorial / (d - i) ≠ 0 := fun i =>
    (Nat.div_pos (le_trans (Nat.sub_le d i) (Nat.self_le_factorial d)) (by omega)).ne'
  set χ : (Fin r → k₁) → Polynomial (IntermediateField.adjoin k₁ {z}) := fun t =>
    LinearMap.charpoly (Algebra.lmul (IntermediateField.adjoin k₁ {z}) L (φ t : L)) with hχ
  have hmon : ∀ t, (χ t).Monic := fun t => LinearMap.charpoly_monic _
  have hdeg : ∀ t, (χ t).natDegree = d := fun t => LinearMap.charpoly_natDegree _
  have hhigh : ∀ t i, d ≤ i → (((χ t).coeff i : _) : L) ∈ gaussIntegralFunctions O z := by
    intro t i hi W _
    rcases hi.lt_or_eq with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact h)]; exact W.zero_mem
    · rw [← h, ← hdeg t, (hmon t).coeff_natDegree]; exact W.one_mem
  have hlow : ∀ t (i : Fin d), (((χ t).coeff i : _) : L) ∈ gaussIntegralFunctions O z ↔
      ∀ n : Fin D, MvPolynomial.eval t (Q i n) ∈ O := by
    intro t i
    obtain ⟨e1, e2⟩ := grdNineAFormsG_poly z D (fun n => MvPolynomial.eval t (Q i n))
    rw [hχ]
    simp only []
    rw [hQc t i, e1, hPoly]
    simp only [e2]
    constructor
    · intro h n; simpa [n.2] using h n
    · intro h n; split_ifs with hn
      · exact h ⟨n, hn⟩
      · exact O.zero_mem
  refine ⟨r, φ, d * D, d.factorial, F, Nat.factorial_pos d, ?_, ?_, ?_⟩
  · intro j
    have h := (hQh (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).pow
      (d.factorial / (d - (finProdFinEquiv.symm j).1))
    have e : (d - ((finProdFinEquiv.symm j).1 : ℕ)) * (d.factorial / (d - (finProdFinEquiv.symm j).1))
        = d.factorial :=
      Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) (by omega))
    rw [e] at h
    exact h
  · intro t ht
    have hz0 : ∀ (i : Fin d) (n : Fin D), MvPolynomial.eval t (Q i n) = 0 := by
      intro i n
      have := ht (finProdFinEquiv (i, n))
      simp only [F, Equiv.symm_apply_apply, map_pow] at this
      exact pow_eq_zero_iff (hexp i) |>.1 this
    have hχX : χ t = X ^ d := by
      ext i
      rw [coeff_X_pow]
      by_cases hi : i < d
      · have h := hQc t i
        have hs : (∑ n ∈ Finset.range D, algebraMap k₁ L (MvPolynomial.eval t (Q i n)) * z ^ n) = 0 :=
          Finset.sum_eq_zero fun n hn => by
            rw [hz0 ⟨i, hi⟩ ⟨n, Finset.mem_range.1 hn⟩]; simp
        rw [hs] at h
        rw [if_neg (by omega)]
        exact h
      · rcases (not_lt.1 hi).lt_or_eq with h | h
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact h), if_neg (by omega)]
        · rw [if_pos h.symm, ← h, ← hdeg t, (hmon t).coeff_natDegree]
    have hCH := LinearMap.aeval_self_charpoly (Algebra.lmul (IntermediateField.adjoin k₁ {z}) L (φ t : L))
    have hχX' : LinearMap.charpoly (Algebra.lmul (IntermediateField.adjoin k₁ {z}) L (φ t : L)) =
        X ^ d := hχX
    rw [hχX', map_pow, aeval_X] at hCH
    have h1 := congrArg (fun f : Module.End _ L => f 1) hCH
    rw [← map_pow] at hCH
    have h1 : (φ t : L) ^ d = 0 := by simpa using LinearMap.congr_fun hCH 1
    have h2 : (φ t : L) = 0 := pow_eq_zero_iff (Nat.one_le_iff_ne_zero.1 hd1) |>.1 h1
    have h3 : φ t = 0 := Subtype.ext h2
    exact (LinearEquiv.map_eq_zero_iff φ).1 h3
  · intro t
    rw [hC k₁ L p O z hS]
    constructor
    · intro h j
      have hi := (hlow t (finProdFinEquiv.symm j).1).1 (h _)
      simp only [F, map_pow]
      exact (pow_mem_valuationSubring_iff O _ (hexp (finProdFinEquiv.symm j).1)).2 (hi _)
    · intro h i
      by_cases hi : i < d
      · refine (hlow t ⟨i, hi⟩).2 fun n => ?_
        have := h (finProdFinEquiv (⟨i, hi⟩, n))
        simp only [F, Equiv.symm_apply_apply, map_pow] at this
        exact (pow_mem_valuationSubring_iff O _ (hexp ⟨i, hi⟩)).1 this
      · exact hhigh t i (not_lt.1 hi)

end G
end PadicSections
