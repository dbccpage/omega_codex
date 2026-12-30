import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AnalyticStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CauchyBinetVanishing

namespace AbsoluteGrothendieck.InnerNilpotentPart.AlternatingLinearAlgebra
open Matrix Module PowerSeries AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.Core
noncomputable section

theorem exists_mul_mul_eq_one_of_le_rank {K : Type} [Field K] {R k : ℕ} (A : Matrix (Fin R) (Fin R) K) (h0 : k ≤ A.rank) :
    ∃ (x : Matrix (Fin k) (Fin R) K) (y : Matrix (Fin R) (Fin k) K), x * A * y = 1 := by
  classical
  have h : k ≤ finrank K (LinearMap.range A.mulVecLin) := h0
  let b := Module.finBasis K (LinearMap.range A.mulVecLin)
  have hy : ∀ i, ∃ y : Fin R → K, A.mulVecLin y = b i := fun i => (b i).2
  choose y hy using hy
  choose φ hφ using fun i => LinearMap.exists_extend (b.coord i)
  refine ⟨Matrix.of fun i j => φ (Fin.castLE h i) (Pi.single j 1), Matrix.of fun i j => y (Fin.castLE h j) i, ?_⟩
  ext i j
  have h1 := LinearMap.congr_fun (hφ (Fin.castLE h i)) (b (Fin.castLE h j))
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Basis.coord_apply, Basis.repr_self] at h1
  rw [← hy, Finsupp.single_apply, LinearMap.pi_apply_eq_sum_univ] at h1
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
  simp only [Fin.castLE_inj] at h1
  rw [if_congr eq_comm rfl rfl, ← h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 1
  rw [Matrix.of_apply]
  congr 1
  funext m
  simp [Pi.single_apply, eq_comm]

theorem coeff_three_det_lin_mul_eq_zero {K : Type} [Field K] {R m : ℕ} (Q M1 : Matrix (Fin R) (Fin R) K)
    (h : ∀ I J : Finset (Fin R), I.card = m → J.card = m → coeff 3 (sortedMinor m (lin Q M1) I J) = 0)
    (Y : Matrix (Fin m) (Fin R) K) (W : Matrix (Fin R) (Fin m) K) :
    coeff 3 (lin (Y * Q * W) (Y * M1 * W)).det = 0 := by
  classical
  have hl : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) K),
      lin A B = A.map (C (R := K)) + (X : PowerSeries K) • B.map (C (R := K)) := fun A B => by
    ext1 i j; simp [lin]
  have he : lin (Y * Q * W) (Y * M1 * W) = Y.map (C (R := K)) * lin Q M1 * W.map (C (R := K)) := by
    rw [hl, hl, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hc : ∀ I, colMinorSorted (Y.map (C (R := K))) I = C (colMinorSorted Y I) := by
    intro I
    rw [colMinorSorted, colMinorSorted]
    by_cases h : I.card = m
    · rw [dif_pos h, dif_pos h, RingHom.map_det]; rfl
    · rw [dif_neg h, dif_neg h, map_zero]
  have hr : ∀ J, rowMinorSorted (W.map (C (R := K))) J = C (rowMinorSorted W J) := by
    intro J
    rw [rowMinorSorted, rowMinorSorted]
    by_cases h : J.card = m
    · rw [dif_pos h, dif_pos h, RingHom.map_det]; rfl
    · rw [dif_neg h, dif_neg h, map_zero]
  rw [he, cauchy_binet_two_sided, map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  have hm : coeff 3 (sortedMinor m (lin Q M1) I J) = 0 := by
    by_cases h2 : I.card = m ∧ J.card = m
    · exact h I J h2.1 h2.2
    · rw [sortedMinor, dif_neg h2, map_zero]
  rw [hc, hr, coeff_C_mul, coeff_mul_C, hm, zero_mul, mul_zero]

theorem coeff_det_linear_fromBlocks_eq_one {K : Type} [Field K] {g : ℕ} (A : Matrix (Fin g) (Fin g) K) (B : Matrix (Fin g) (Fin 3) K)
    (B2 : Matrix (Fin 3) (Fin g) K) :
    coeff 3 (lin ((fromBlocks 1 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
      ((fromBlocks A B B2 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)).det = 1 := by
  classical
  let N : Matrix (Fin g ⊕ Fin 3) (Fin g ⊕ Fin 3) (PowerSeries K) :=
    fromBlocks (1 + (X : PowerSeries K) • A.map C) ((X : PowerSeries K) • B.map C) (B2.map C) 1
  have he : lin ((fromBlocks 1 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
      ((fromBlocks A B B2 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) =
      (Matrix.of fun i j => Sum.elim (fun _ => (1 : PowerSeries K)) (fun _ => X) i * N i j).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext1 i j
    simp only [lin, Matrix.submatrix_apply, Matrix.of_apply]
    generalize finSumFinEquiv.symm i = a
    generalize finSumFinEquiv.symm j = b
    rcases a with a | a <;> rcases b with b | b <;> simp [N, Matrix.one_apply, apply_ite C]
  have h0 : (constantCoeff (R := K)).mapMatrix N = fromBlocks 1 0 B2 1 := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp [N, Matrix.one_apply, apply_ite]
  rw [he, Matrix.det_submatrix_equiv_self, Matrix.det_mul_column, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, RingHom.map_det, h0,
    Matrix.det_fromBlocks_zero₁₂]
  simp

theorem rank_projector_conj_le_two_of_sortedMinor {K : Type} [Field K] {R g : ℕ} (P M1 : Matrix (Fin R) (Fin R) K) (hP : P * P = P)
    (hg : (1 - P).rank = g) (h : ∀ I J : Finset (Fin R), I.card = g + 3 → J.card = g + 3 →
      coeff 3 (sortedMinor (g + 3) (lin (1 - P) M1) I J) = 0) : (P * M1 * P).rank ≤ 2 := by
  classical
  by_contra hn
  obtain ⟨x, y, hxy⟩ := exists_mul_mul_eq_one_of_le_rank (k := g) (1 - P) hg.ge
  obtain ⟨u, v, huv⟩ := exists_mul_mul_eq_one_of_le_rank (k := 3) (P * M1 * P) (by omega)
  have h1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, hP, Matrix.mul_one, sub_self]
  have h2 : (1 - P) * P = 0 := by rw [Matrix.sub_mul, hP, Matrix.one_mul, sub_self]
  have h3 := coeff_three_det_lin_mul_eq_zero (1 - P) M1 h ((fromRows x (u * P)).submatrix finSumFinEquiv.symm id)
    ((fromCols y (P * v)).submatrix id finSumFinEquiv.symm)
  have hs : ∀ Z : Matrix (Fin R) (Fin R) K, (fromRows x (u * P)).submatrix finSumFinEquiv.symm id * Z *
      (fromCols y (P * v)).submatrix id finSumFinEquiv.symm =
      (fromBlocks (x * Z * y) (x * Z * (P * v)) (u * P * Z * y) (u * P * Z * (P * v))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    intro Z
    rw [← Matrix.fromRows_mul_fromCols, ← Matrix.fromRows_mul]
    rfl
  have e1 : x * (1 - P) * (P * v) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ P, h2, Matrix.zero_mul, Matrix.mul_zero]
  have e2 : u * P * (1 - P) = 0 := by rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
  have e3 : u * P * M1 * (P * v) = 1 := by rw [← huv]; simp only [Matrix.mul_assoc]
  rw [hs, hs, hxy, e1, e2, e3, Matrix.zero_mul, Matrix.zero_mul, coeff_det_linear_fromBlocks_eq_one] at h3
  exact one_ne_zero h3

theorem continuous_coeff_prod_C_add_X_mul_C (p : ℕ) [Fact p.Prime] {T ι : Type} [TopologicalSpace T] (a : ι → ℂ_[p]) (b : T → ι → ℂ_[p])
    (hb : ∀ i, Continuous fun t => b t i) (s : Finset ι) :
    ∀ n : ℕ, Continuous fun t => coeff n (∏ i ∈ s, (C (a i) + X * C (b t i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun n => continuous_const
  | insert i s hi ih =>
    intro n
    simp only [Finset.prod_insert hi]
    simp only [coeff_mul n]
    refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ (ih _)
    simp only [map_add, coeff_mul_C]
    exact continuous_const.add (continuous_const.mul (hb i))

theorem leadingFormAtProjector_holds₂ (p : ℕ) [Fact p.Prime] : LeadingFormAtProjector p := by
  refine ⟨fun K _ R g P M1 hP hg h => rank_projector_conj_le_two_of_sortedMinor P M1 hP hg h, fun R m n M0 I J => ?_⟩
  unfold sortedMinor
  split_ifs with h
  · simp only [Matrix.det_apply, map_sum, Units.smul_def, map_zsmul, lin, Matrix.of_apply]
    refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
    exact continuous_coeff_prod_C_add_X_mul_C p _ (fun (t : Fin R → Fin R → ℂ_[p]) i => t (I.orderEmbOfFin h.1 (σ i)) (J.orderEmbOfFin h.2 i))
      (fun i => by fun_prop) _ n
  · exact continuous_const
end
end AbsoluteGrothendieck.InnerNilpotentPart.AlternatingLinearAlgebra
