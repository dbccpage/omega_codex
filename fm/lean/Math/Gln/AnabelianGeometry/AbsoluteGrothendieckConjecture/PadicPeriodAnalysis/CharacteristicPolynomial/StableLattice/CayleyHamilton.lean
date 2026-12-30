import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.StableLattice.LatticeIndependence

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {ρ : Fin g → ℝ} [hρ : Fact (∀ i, 0 < ρ i)] {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)

namespace gaussPointOperatorData

theorem mem_ultrametricUnitBallSubring_iff {x : tateGaussField C' g ρ} : x ∈ AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ) ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem exists_stable [CharZero C'] : ∃ (b : Fin m → (Fin n → tateGaussField C' g ρ))
    (A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))),
    X.IsStable b A ∧ Submodule.span (gaussValuationSubring (C' := C') ρ) (Set.range b) = X.LL := by
  obtain ⟨b, hli, hsp, hspO⟩ := X.exists_basis
  have hmem : ∀ j, X.GaussFieldExtendedOperator (b j) ∈ Submodule.span (gaussValuationSubring (C' := C') ρ) (Set.range b) := by
    intro j
    rw [hspO]
    exact X.Ut_mem_lattice (hspO ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (hmem j)
  refine ⟨b, Matrix.of fun i j => ⟨(c j i).1, (c j i).2⟩, ⟨hli, hsp, fun j => ?_⟩, hspO⟩
  rw [← hc j]
  rfl

def PolyEvalExtendedOperator (Q : Polynomial (tateGaussField C' g ρ)) (v : Fin n → tateGaussField C' g ρ) : Fin n → tateGaussField C' g ρ :=
  Q.sum fun k a => a • (X.GaussFieldExtendedOperator)^[k] v

def InC (c : tateGaussField C' g ρ) (w : Fin n → tateGaussField C' g ρ) : Prop := c⁻¹ • w ∈ X.LL

variable {X}

theorem iterate_Ut_add (k : ℕ) (v w : Fin n → tateGaussField C' g ρ) :
    (X.GaussFieldExtendedOperator)^[k] (v + w) = (X.GaussFieldExtendedOperator)^[k] v + (X.GaussFieldExtendedOperator)^[k] w := by
  induction k generalizing v w with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, map_add, ih]

theorem iterate_Ut_zero (k : ℕ) : (X.GaussFieldExtendedOperator)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, map_zero, ih]

theorem iterate_Ut_mem_lattice {x : Fin n → tateGaussField C' g ρ} (hx : x ∈ X.LL) (k : ℕ) : (X.GaussFieldExtendedOperator)^[k] x ∈ X.LL := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact X.Ut_mem_lattice ih

theorem polynomialOperator_QU_add (Q : Polynomial (tateGaussField C' g ρ)) (v w : Fin n → tateGaussField C' g ρ) :
    X.PolyEvalExtendedOperator Q (v + w) = X.PolyEvalExtendedOperator Q v + X.PolyEvalExtendedOperator Q w := by
  simp only [PolyEvalExtendedOperator, Polynomial.sum, ← Finset.sum_add_distrib, iterate_Ut_add, smul_add]

theorem polynomialOperator_QU_zero (Q : Polynomial (tateGaussField C' g ρ)) : X.PolyEvalExtendedOperator Q 0 = 0 := by
  simp [PolyEvalExtendedOperator, Polynomial.sum, iterate_Ut_zero]

section InC

variable {c : tateGaussField C' g ρ} (hc0 : c ≠ 0) (hc : X.ε0 ≤ ‖c‖) (hc1 : ‖c‖ ≤ 1)
include hc0

theorem zero_mem_scaledLattice : X.InC c 0 := by simp [InC, X.LL.zero_mem]

theorem add_mem_scaledLattice {v w} (hv : X.InC c v) (hw : X.InC c w) : X.InC c (v + w) := by
  unfold InC at *; rw [smul_add]; exact X.LL.add_mem hv hw

theorem sub_mem_scaledLattice {v w} (hv : X.InC c v) (hw : X.InC c w) : X.InC c (v - w) := by
  unfold InC at *; rw [smul_sub]; exact X.LL.sub_mem hv hw

theorem smul_mem_scaledLattice {a : tateGaussField C' g ρ} (ha : ‖a‖ ≤ 1) {v} (hv : X.InC c v) : X.InC c (a • v) := by
  unfold InC at *
  rw [smul_comm]
  exact X.LL.smul_mem (⟨a, ha⟩ : gaussValuationSubring (C' := C') ρ) hv

theorem sum_mem_scaledLattice {ι : Type*} (s : Finset ι) (f : ι → Fin n → tateGaussField C' g ρ)
    (h : ∀ i ∈ s, X.InC c (f i)) : X.InC c (∑ i ∈ s, f i) := by
  unfold InC at *
  rw [Finset.smul_sum]
  exact X.LL.sum_mem h

theorem smul_mem_scaledLattice_of_norm_le {a : tateGaussField C' g ρ} (ha : ‖a‖ ≤ ‖c‖) {x} (hx : x ∈ X.LL) : X.InC c (a • x) := by
  unfold InC
  rw [smul_smul]
  have : ‖c⁻¹ * a‖ ≤ 1 := by
    rw [norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ ha (norm_nonneg _)
  exact X.LL.smul_mem (⟨c⁻¹ * a, this⟩ : gaussValuationSubring (C' := C') ρ) hx

theorem mem_lattice_of_InC (hc1 : ‖c‖ ≤ 1) {w} (hw : X.InC c w) : w ∈ X.LL := by
  have : w = c • (c⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
  rw [this]
  exact X.LL.smul_mem (⟨c, hc1⟩ : gaussValuationSubring (C' := C') ρ) hw

include hc in
theorem extendedOperator_mem_scaledLattice {w} (hw : X.InC c w) : X.InC c (X.GaussFieldExtendedOperator w) := by
  have hw' : w = c • (c⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
  rw [hw', X.Ut_smul_leibniz _ (X.mem_V_of_mem_lattice hw)]
  refine add_mem_scaledLattice hc0 (smul_mem_scaledLattice_of_norm_le hc0 ?_ hw) ?_
  · exact (X.δ_le c).trans (mul_le_of_le_one_left (norm_nonneg _) X.ε0_le |>.trans (le_of_eq rfl)) |>.trans
      (by nlinarith [norm_nonneg c, X.ε0_nn])
  · unfold InC
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    exact X.Ut_mem_lattice hw

include hc in
theorem extendedOperator_iterate_mem_scaledLattice {w} (hw : X.InC c w) (k : ℕ) : X.InC c ((X.GaussFieldExtendedOperator)^[k] w) := by
  induction k with
  | zero => exact hw
  | succ k ih => rw [Function.iterate_succ_apply']; exact extendedOperator_mem_scaledLattice hc0 hc ih

include hc hc1 in
theorem extendedOperator_iterate_smul_sub_mem_scaledLattice {a : tateGaussField C' g ρ} (ha : ‖a‖ ≤ 1) {x} (hx : x ∈ X.LL) (k : ℕ) :
    X.InC c ((X.GaussFieldExtendedOperator)^[k] (a • x) - a • (X.GaussFieldExtendedOperator)^[k] x) := by
  induction k with
  | zero => simp [zero_mem_scaledLattice hc0]
  | succ k ih =>
    have e : (X.GaussFieldExtendedOperator)^[k + 1] (a • x) - a • (X.GaussFieldExtendedOperator)^[k + 1] x =
        X.δ a • (X.GaussFieldExtendedOperator)^[k] x + X.GaussFieldExtendedOperator ((X.GaussFieldExtendedOperator)^[k] (a • x) - a • (X.GaussFieldExtendedOperator)^[k] x) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_sub,
        X.Ut_smul_leibniz _ (X.mem_V_of_mem_lattice (iterate_Ut_mem_lattice hx k))]
      abel
    rw [e]
    refine add_mem_scaledLattice hc0 (smul_mem_scaledLattice_of_norm_le hc0 ?_ (iterate_Ut_mem_lattice hx k)) (extendedOperator_mem_scaledLattice hc0 hc ih)
    exact (X.δ_le a).trans ((mul_le_of_le_one_right X.ε0_nn ha).trans hc)

end InC


section CH

variable {c : tateGaussField C' g ρ} (hc0 : c ≠ 0) (hc : X.ε0 ≤ ‖c‖) (hc1 : ‖c‖ ≤ 1)
  {b : Fin m → (Fin n → tateGaussField C' g ρ)}
  {A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))}
  (hst : X.IsStable b A) (hLL : Submodule.span (gaussValuationSubring (C' := C') ρ) (Set.range b) = X.LL)
include hc0 hc hc1 hst hLL

omit hc0 hc hc1 hst in
theorem b_mem (i : Fin m) : b i ∈ X.LL := hLL ▸ Submodule.subset_span ⟨i, rfl⟩

omit hc0 hc hc1 hLL in
theorem b_V (i : Fin m) : b i ∈ X.V := hst.2.1 ▸ Submodule.subset_span ⟨i, rfl⟩

omit hc0 hc hc1 hst hLL in
theorem norm_integralMatrix_pow_apply_le_one (A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))) (k : ℕ) :
    ∀ i j : Fin m, ‖((A.map Subtype.val) ^ k) i j‖ ≤ 1 := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (ih i l) (norm_nonneg _) (A l j).2

theorem extendedOperator_iterate_basis_sub_mem_scaledLattice (k : ℕ) (j : Fin m) :
    X.InC c ((X.GaussFieldExtendedOperator)^[k] (b j) - ∑ i, ((A.map Subtype.val) ^ k) i j • b i) := by
  set Aκ := A.map Subtype.val
  induction k with
  | zero =>
    have : ∑ i, (Aκ ^ 0) i j • b i = b j := by
      simp [Matrix.one_apply]
    rw [Function.iterate_zero_apply, this, sub_self]
    exact zero_mem_scaledLattice hc0
  | succ k ih =>
    have hUS : X.GaussFieldExtendedOperator (∑ i, (Aκ ^ k) i j • b i) =
        ∑ i, X.δ ((Aκ ^ k) i j) • b i + ∑ i, (Aκ ^ (k + 1)) i j • b i := by
      rw [map_sum]
      simp only [X.Ut_smul_leibniz _ (b_V hst _), Finset.sum_add_distrib, hst.2.2, Finset.smul_sum, smul_smul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul, pow_succ', Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Aκ, mul_comm]
    have e : (X.GaussFieldExtendedOperator)^[k + 1] (b j) - ∑ i, (Aκ ^ (k + 1)) i j • b i =
        X.GaussFieldExtendedOperator ((X.GaussFieldExtendedOperator)^[k] (b j) - ∑ i, (Aκ ^ k) i j • b i) + ∑ i, X.δ ((Aκ ^ k) i j) • b i := by
      rw [Function.iterate_succ_apply', map_sub, hUS]
      abel
    rw [e]
    refine add_mem_scaledLattice hc0 (extendedOperator_mem_scaledLattice hc0 hc ih) (sum_mem_scaledLattice hc0 _ _ fun i _ => smul_mem_scaledLattice_of_norm_le hc0 ?_ (b_mem hLL i))
    exact (X.δ_le _).trans ((mul_le_of_le_one_right X.ε0_nn (norm_integralMatrix_pow_apply_le_one A k i j)).trans hc)

omit hc0 hc hc1 hst hLL in
theorem aeval_apply (M : Matrix (Fin m) (Fin m) (tateGaussField C' g ρ)) (Q : Polynomial (tateGaussField C' g ρ))
    (i j : Fin m) : (Polynomial.aeval M Q) i j = ∑ k ∈ Q.support, Q.coeff k * (M ^ k) i j := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul]

omit hc0 hc hc1 hst hLL in
theorem QU_eq_sum_coeff_smul_iterate_Ut (Q : Polynomial (tateGaussField C' g ρ)) (v : Fin n → tateGaussField C' g ρ) :
    X.PolyEvalExtendedOperator Q v = ∑ k ∈ Q.support, Q.coeff k • (X.GaussFieldExtendedOperator)^[k] v := rfl

theorem cayleyHamilton_basis_mem_scaledLattice (Q : Polynomial (tateGaussField C' g ρ)) (hQ1 : ∀ k, ‖Q.coeff k‖ ≤ 1)
    (hQ : ∀ k, ‖Q.coeff k - (A.charpoly.coeff k : tateGaussField C' g ρ)‖ ≤ ‖c‖) (j : Fin m) :
    X.InC c (X.PolyEvalExtendedOperator Q (b j)) := by
  set Aκ := A.map Subtype.val
  have e1 : X.PolyEvalExtendedOperator Q (b j) = ∑ k ∈ Q.support, Q.coeff k •
      ((X.GaussFieldExtendedOperator)^[k] (b j) - ∑ i, (Aκ ^ k) i j • b i) + ∑ i, (Polynomial.aeval Aκ Q) i j • b i := by
    rw [QU_eq_sum_coeff_smul_iterate_Ut]
    simp only [smul_sub, Finset.sum_sub_distrib]
    have : ∑ i, (Polynomial.aeval Aκ Q) i j • b i = ∑ k ∈ Q.support, Q.coeff k • ∑ i, (Aκ ^ k) i j • b i := by
      simp only [aeval_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    rw [this]
    abel
  have hχ : Polynomial.aeval Aκ Q = Polynomial.aeval Aκ (Q - A.charpoly.map (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)).subtype) := by
    rw [map_sub, ← Matrix.charpoly_map]
    have hA : A.map ⇑(AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)).subtype = Aκ := rfl
    rw [hA, Matrix.aeval_self_charpoly, sub_zero]
  rw [e1]
  refine add_mem_scaledLattice hc0 (sum_mem_scaledLattice hc0 _ _ fun k _ => smul_mem_scaledLattice hc0 (hQ1 k) (extendedOperator_iterate_basis_sub_mem_scaledLattice hc0 hc hc1 hst hLL k j))
    (sum_mem_scaledLattice hc0 _ _ fun i _ => smul_mem_scaledLattice_of_norm_le hc0 ?_ (b_mem hLL i))
  rw [hχ, aeval_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => ?_
  rw [norm_mul, Polynomial.coeff_sub, Polynomial.coeff_map]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_integralMatrix_pow_apply_le_one A k i j) |>.trans (hQ k)

omit hc0 hc hc1 hst hLL in
theorem polynomialOperator_QU_sum {ι : Type*} (s : Finset ι) (Q : Polynomial (tateGaussField C' g ρ)) (f : ι → Fin n → tateGaussField C' g ρ) :
    X.PolyEvalExtendedOperator Q (∑ i ∈ s, f i) = ∑ i ∈ s, X.PolyEvalExtendedOperator Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomialOperator_QU_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, polynomialOperator_QU_add, ih]

theorem cayleyHamilton_mem_scaledLattice (Q : Polynomial (tateGaussField C' g ρ)) (hQ1 : ∀ k, ‖Q.coeff k‖ ≤ 1)
    (hQ : ∀ k, ‖Q.coeff k - (A.charpoly.coeff k : tateGaussField C' g ρ)‖ ≤ ‖c‖)
    {v : Fin n → tateGaussField C' g ρ} (hv : v ∈ X.LL) : X.InC c (X.PolyEvalExtendedOperator Q v) := by
  rw [← hLL] at hv
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hv
  rw [polynomialOperator_QU_sum]
  refine sum_mem_scaledLattice hc0 _ _ fun j _ => ?_
  have e : X.PolyEvalExtendedOperator Q (a j • b j) = ∑ k ∈ Q.support, Q.coeff k •
      ((X.GaussFieldExtendedOperator)^[k] ((a j).1 • b j) - (a j).1 • (X.GaussFieldExtendedOperator)^[k] (b j)) + (a j).1 • X.PolyEvalExtendedOperator Q (b j) := by
    rw [QU_eq_sum_coeff_smul_iterate_Ut, QU_eq_sum_coeff_smul_iterate_Ut, Finset.smul_sum]
    simp only [smul_sub, Finset.sum_sub_distrib, smul_comm (a j).1]
    rw [gaussValuationSubring_smul]
    abel
  rw [e]
  exact add_mem_scaledLattice hc0 (sum_mem_scaledLattice hc0 _ _ fun k _ => smul_mem_scaledLattice hc0 (hQ1 k)
      (extendedOperator_iterate_smul_sub_mem_scaledLattice hc0 hc hc1 (a j).2 (b_mem hLL j) k))
    (smul_mem_scaledLattice hc0 (a j).2 (cayleyHamilton_basis_mem_scaledLattice hc0 hc hc1 hst hLL Q hQ1 hQ j))

end CH

end gaussPointOperatorData

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
