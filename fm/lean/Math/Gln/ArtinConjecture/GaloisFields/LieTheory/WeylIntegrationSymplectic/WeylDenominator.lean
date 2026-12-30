import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.RadialIdentity
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra Finset Polynomial

variable {n : ℕ}

def SymplecticWeylDenominator : Lr n := Matrix.det (Matrix.of fun r j : Fin n => aa j ((n : ℤ) - r))

lemma S_monic_deg (k : ℕ) : (Chebyshev.S ℂ k).Monic ∧ (Chebyshev.S ℂ k).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp [Chebyshev.S_zero]
    · simp [Chebyshev.S_one]
    · have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have e : Chebyshev.S ℂ ((k + 2 : ℕ) : ℤ) = X * Chebyshev.S ℂ ((k + 1 : ℕ) : ℤ) - Chebyshev.S ℂ (k : ℤ) := by
        have := Chebyshev.S_add_two ℂ (k : ℤ); push_cast at this ⊢; exact this
      have hXS : (X * Chebyshev.S ℂ ((k + 1 : ℕ) : ℤ)).Monic := monic_X.mul h1.1
      have hdeg : (X * Chebyshev.S ℂ ((k + 1 : ℕ) : ℤ)).natDegree = k + 2 := by
        rw [monic_X.natDegree_mul h1.1, natDegree_X, h1.2]; ring
      have hlt : (Chebyshev.S ℂ (k : ℤ)).degree < (X * Chebyshev.S ℂ ((k + 1 : ℕ) : ℤ)).degree := by
        rw [degree_eq_natDegree h0.1.ne_zero, degree_eq_natDegree hXS.ne_zero, hdeg, h0.2]
        exact_mod_cast (by omega : k < k + 2)
      rw [e]
      exact ⟨hXS.sub_of_left hlt, by rw [natDegree_sub_eq_left_of_natDegree_lt (by
        rw [hdeg, h0.2]; omega), hdeg]⟩

lemma aa_eq_av_mul_aeval_chebyshevS (j : Fin n) (k : ℕ) : aa j k = av j * aeval (SymmetrizedVariable j) (Chebyshev.S ℂ ((k : ℤ) - 1)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp [antisymmetrizedPower_zero, Chebyshev.S_neg_one]
    · simp [Chebyshev.S_zero, av]
    · have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have e1 : aa j ((k + 2 : ℕ) : ℤ) = SymmetrizedVariable j * aa j ((k + 1 : ℕ) : ℤ) - aa j (k : ℤ) := by
        rw [symmetrizedVariable_mul_antisymmetrizedPower]; push_cast; ring_nf
      have e2 : Chebyshev.S ℂ (((k + 2 : ℕ) : ℤ) - 1) =
          X * Chebyshev.S ℂ (((k + 1 : ℕ) : ℤ) - 1) - Chebyshev.S ℂ ((k : ℤ) - 1) := by
        have := Chebyshev.S_add_two ℂ ((k : ℤ) - 1)
        rw [show (k : ℤ) - 1 + 2 = ((k + 2 : ℕ) : ℤ) - 1 by push_cast; ring,
          show (k : ℤ) - 1 + 1 = ((k + 1 : ℕ) : ℤ) - 1 by push_cast; ring] at this
        exact this
      rw [e1, h1, h0, e2, map_sub, map_mul, aeval_X]; ring

theorem symplecticWeylDenominator_eq : (SymplecticWeylDenominator : Lr n) = (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) • (AntisymmetrizedVariableProduct * SymmetrizedVandermonde) : Lr n) := by
  set p : Fin n → (Lr n)[X] := fun i => (Chebyshev.S ℂ (i : ℤ)).map (algebraMap ℂ (Lr n)) with hp
  have hmon : ∀ i, (p i).Monic := fun i => (S_monic_deg i).1.map _
  have hdeg : ∀ i : Fin n, (p i).natDegree = i := fun i => by
    rw [hp]; simp only; rw [(S_monic_deg i).1.natDegree_map, (S_monic_deg i).2]
  have hV := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun j => SymmetrizedVariable j) p hdeg hmon
  rw [Matrix.det_vandermonde] at hV
  have hM : (Matrix.of fun r j : Fin n => aa j ((n : ℤ) - r)) =
      Matrix.of fun r j => av j * Matrix.transpose ((Matrix.of fun i j : Fin n => (p j).eval (SymmetrizedVariable i)).submatrix id Fin.revPerm) r j := by
    ext r j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id, Fin.revPerm_apply, hp, eval_map,
      ← aeval_def]
    have hr := r.isLt
    have h1 : (n : ℤ) - r = ((n - r : ℕ) : ℤ) := by omega
    have hidx : ((n - r : ℕ) : ℤ) - 1 = ((Fin.rev r : ℕ) : ℤ) := by rw [Fin.val_rev]; omega
    rw [h1, aa_eq_av_mul_aeval_chebyshevS, hidx]
  rw [SymplecticWeylDenominator, hM, Matrix.det_mul_row, Matrix.det_transpose, Matrix.det_permute', ← hV, AntisymmetrizedVariableProduct, SymmetrizedVandermonde]
  rw [Algebra.smul_def]; simp only [map_intCast]; ring

lemma D_sum {ι : Type} (s : Finset ι) (f : ι → Lr n) : D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  simp only [D, map_sum]; rw [Finset.sum_comm]

lemma D_units_smul (u : ℤˣ) (x : Lr n) : D (u • x) = u • D x := by
  simp only [D, Units.smul_def, map_zsmul, Finset.smul_sum]

lemma D_prod_single (g : Fin n → Lr n) (c : Fin n → ℂ) (h0 : ∀ i j, j ≠ i → E j (g i) = 0)
    (h2 : ∀ i, E i (E i (g i)) = c i • g i) : D (∏ i, g i) = (∑ i, c i) • ∏ i, g i := by
  rw [D, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hR : E j (∏ i ∈ univ.erase j, g i) = 0 := by
    have := prod_eigen (fun x => E j x) (fun x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
      (Derivation.map_one_eq_zero _) (univ.erase j) g (fun _ => 0)
      (fun i hi => by rw [h0 i j (Finset.ne_of_mem_erase hi).symm, zero_mul])
    simpa using this
  rw [← Finset.mul_prod_erase univ g (mem_univ j), Derivation.leibniz, hR, smul_zero, zero_add, smul_eq_mul,
    Derivation.leibniz, hR, smul_zero, add_zero, smul_eq_mul, h2, mul_smul_comm, mul_comm]

lemma E_E_aa_eq_sq_smul (i : Fin n) (k : ℤ) : E i (E i (aa i k)) = ((k : ℂ) ^ 2) • aa i k := by
  rw [eulerOperator_antisymmetrizedPower, if_pos rfl, Derivation.map_smul, E_cc, if_pos rfl, smul_smul, sq]

theorem D_symplecticWeylDenominator_eq_smul : D (SymplecticWeylDenominator : Lr n) = ((∑ r : Fin n, (((n : ℤ) - r) ^ 2 : ℤ) : ℤ) : ℂ) • SymplecticWeylDenominator := by
  rw [SymplecticWeylDenominator, Matrix.det_apply, D_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [D_units_smul, smul_comm]
  congr 1
  simp only [Matrix.of_apply]
  rw [D_prod_single (fun i => aa i ((n : ℤ) - σ i)) (fun i => (((n : ℤ) - σ i : ℤ) : ℂ) ^ 2)
    (fun i j hij => by rw [eulerOperator_antisymmetrizedPower, if_neg hij, zero_smul]) (fun i => E_E_aa_eq_sq_smul i _)]
  congr 1
  push_cast
  exact Equiv.sum_comp σ (fun r : Fin n => ((n : ℂ) - (r : ℂ)) ^ 2)

end ArtinGaloisProofs.SymplecticWeylMoments
