import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodHypotheses
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open MvPolynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CasselmanShalikaKirillovPairing

theorem alt_homog {N : ℕ} (e : Fin N → ℕ) : (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.alt e).IsHomogeneous (∑ i, e i) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.alt
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (homogeneousSubmodule (Fin N) ℤ _).smul_mem ((Equiv.Perm.sign σ : ℤˣ) : ℤ) ?_
  have h := IsHomogeneous.prod Finset.univ (fun i => (Matrix.of fun i j => (X j : MvPolynomial (Fin N) ℤ) ^ e i) (σ i) i)
    (fun i => e (σ i)) (fun i _ => isHomogeneous_X_pow _ _)
  rwa [Equiv.sum_comp σ e] at h

theorem vandermonde_alt_ne_zero {N : ℕ} : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.alt (fun i : Fin N => N - 1 - i.val) ≠ 0 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.alt
  have hM : (Matrix.of fun i j => (X j : MvPolynomial (Fin N) ℤ) ^ (N - 1 - (i : Fin N).val)) =
      ((Matrix.vandermonde (fun j : Fin N => (X j : MvPolynomial (Fin N) ℤ)))ᵀ).submatrix Fin.revPerm id := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
    simp only [Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev, id]
    rw [show N - 1 - (i : ℕ) = N - ((i : ℕ) + 1) by omega]
  rw [hM, Matrix.det_permute, Matrix.det_transpose]
  refine mul_ne_zero (by simp) ?_
  exact Matrix.det_vandermonde_ne_zero_iff.2 (MvPolynomial.X_injective)

theorem comp_mul {N : ℕ} (P V : MvPolynomial (Fin N) ℤ) (b k : ℕ) (hV : V.IsHomogeneous b) :
    homogeneousComponent (k + b) (P * V) = homogeneousComponent k P * V := by
  conv_lhs => rw [← sum_homogeneousComponent P, Finset.sum_mul, map_sum]
  have : ∀ j, homogeneousComponent (k + b) (homogeneousComponent j P * V) =
      if j = k then homogeneousComponent j P * V else 0 := by
    intro j
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous j P).mul hV)]
    by_cases h : j = k
    · simp [h]
    · rw [if_neg (by omega), if_neg h]
  simp only [this, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]

theorem homog_of_mul {N : ℕ} (P V : MvPolynomial (Fin N) ℤ) (a b : ℕ) (hPV : (P * V).IsHomogeneous (a + b))
    (hV : V.IsHomogeneous b) (hV0 : V ≠ 0) : P.IsHomogeneous a := by
  intro d hd
  by_contra hne
  have hk : homogeneousComponent (Finsupp.weight 1 d) P ≠ 0 := by
    intro h0
    have := congrArg (coeff d) h0
    rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent, CompatibilityTheory.MvPolynomial.coeff_zero, Finsupp.degree_eq_weight_one] at this
    split_ifs at this with hh
    · exact hd this
    · exact hh rfl
  have h1 := comp_mul P V b (Finsupp.weight 1 d) hV
  rw [homogeneousComponent_of_mem hPV, if_neg (by omega)] at h1
  exact hk ((mul_eq_zero.1 h1.symm).resolve_right hV0)

theorem isHomogeneous_sP {N : ℕ} (l : Fin N → ℕ) : (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.sP l).IsHomogeneous (∑ i, l i) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.sP
  split_ifs with h
  · have e := h.choose_spec
    have hA := alt_homog (fun i : Fin N => l i + (N - 1 - i.val))
    rw [Finset.sum_add_distrib, e] at hA
    exact homog_of_mul _ _ _ _ hA (alt_homog _) vandermonde_alt_ne_zero
  · exact isHomogeneous_zero _ _ _

theorem aeval_smul_homog {N n : ℕ} (P : MvPolynomial (Fin N) ℤ) (hP : P.IsHomogeneous n) (c : ℂ) (y : Fin N → ℂ) :
    aeval (fun i => c * y i) P = c ^ n * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial]
  have hw := hP (mem_support_iff.1 hd)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply]
  simp [Finsupp.sum]
  ring

theorem lo_zero {m : ℕ} (l : Fin (m + 1) → ℕ) (h : l (Fin.last m) = 0) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.lo (fun i => (l i : ℤ)) = 0 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.lo
  rw [dif_pos (by omega)]
  have : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  rw [this]
  simp [h]

theorem schur_nat {m : ℕ} (l : Fin (m + 1) → ℕ) (h : l (Fin.last m) = 0) (y : Fin (m + 1) → ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur (fun i => (l i : ℤ)) y = aeval y (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.sP l) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur
  rw [lo_zero l h, zpow_zero, one_mul]
  congr 2

theorem schur_smul {m : ℕ} (l : Fin (m + 1) → ℕ) (h : l (Fin.last m) = 0) (c : ℂ) (y : Fin (m + 1) → ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur (fun i => (l i : ℤ)) (fun i => c * y i) =
      c ^ (∑ i, l i) * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur (fun i => (l i : ℤ)) y := by
  rw [schur_nat l h, schur_nat l h, aeval_smul_homog _ (isHomogeneous_sP l)]

theorem schur_conj {m : ℕ} (l : Fin (m + 1) → ℕ) (h : l (Fin.last m) = 0) (y : Fin (m + 1) → ℂ) :
    (starRingEnd ℂ) (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur (fun i => (l i : ℤ)) y) =
      ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur (fun i => (l i : ℤ)) (fun i => (starRingEnd ℂ) (y i)) := by
  rw [schur_nat l h, schur_nat l h]
  exact MvPolynomial.comp_aeval_apply (R := ℤ) (f := y) ((starRingEnd ℂ).toIntAlgHom) (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.sP l)

end ArtinGaloisProofs.CasselmanShalikaKirillovPairing
