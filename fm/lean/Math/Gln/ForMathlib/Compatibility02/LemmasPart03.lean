import Gln.ForMathlib.Compatibility02.Zeta

namespace GeneralLemmas

scoped instance countable_mvPolynomial {σ R : Type*} [CommSemiring R] [Countable σ] [Countable R] :
    Countable (MvPolynomial σ R) := AddMonoidAlgebra.coeff_injective.countable

scoped instance finiteType_adjoin {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) [Finite s] : Algebra.FiniteType R (Algebra.adjoin R s) :=
  (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨s, s.toFinite, rfl⟩)

instance charP_valuationSubring {K : Type*} [Field K] (p : ℕ) [CharP K p] (O : ValuationSubring K) :
    CharP O p := O.subtype.charP Subtype.val_injective p

scoped instance isAlgClosure_rat_complex : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := by
  convert! algebraicClosure.isAlgClosure ℚ ℂ

theorem abs_apply {R : Type*} [Semiring R] (v : AbsoluteValue R ℝ) (x : R) : |v x| = v x :=
  abs_of_nonneg (v.nonneg x)

theorem map_mul_ratCast {l m n K : Type*} [Fintype m] [DivisionRing K] [CharZero K]
    (A : Matrix l m ℚ) (B : Matrix m n ℚ) :
    (A * B).map ((↑) : ℚ → K) = A.map ((↑) : ℚ → K) * B.map ((↑) : ℚ → K) :=
  Matrix.map_mul (f := Rat.castHom K)

theorem mul_dvd_left_iff_isUnit {α : Type*} [CommMonoidWithZero α] [IsCancelMulZero α] {a b : α}
    (ha : a ≠ 0) : a * b ∣ a ↔ IsUnit b := by
  nth_rw 2 [← mul_one a]
  rw [mul_dvd_mul_iff_left ha]
  exact isUnit_iff_dvd_one.symm

theorem map_ringInverse {F M N : Type*} [MonoidWithZero M] [MonoidWithZero N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) {a : M} (h : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) := by
  lift a to Mˣ using h
  simpa [Ring.inverse_unit] using (Ring.inverse_unit (Units.map (f : M →* N) a)).symm

theorem map_sum_le_sum {ι F M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [PartialOrder N]
    [IsOrderedAddMonoid N] [FunLike F M N] [ZeroHomClass F M N] [SubadditiveHomClass F M N] (f : F)
    (s : Finset ι) (g : ι → M) : f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, f (g i) :=
  Finset.le_sum_of_subadditive f (map_zero f).le (map_add_le_add f) s g

open MeasureTheory FourierTransform in
theorem norm_fourier_le_integral_norm {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [FiniteDimensional ℝ V] (f : V → E) (w : V) : ‖𝓕 f w‖ ≤ ∫ v, ‖f v‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 _ (innerₗ V) f w

section
open Matrix

open scoped Matrix.Norms.Operator in
theorem norm_apply_le_linfty_opNorm {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (A : Matrix m n α) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  show ‖A i j‖₊ ≤ ‖A‖₊
  rw [linfty_opNNNorm_def]
  exact Finset.le_sup_of_le (Finset.mem_univ i)
    (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (by simp) (Finset.mem_univ j))

theorem col_mul_eq_mulVec_col {l m n R : Type*} [NonUnitalNonAssocSemiring R] [Fintype m]
    {M : Matrix l m R} {N : Matrix m n R} {i : n} : (M * N).col i = M *ᵥ N.col i := rfl

theorem star_dotProduct_mulVec_mul_le {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R]
    [StarRing R] [IsOrderedRing R] [PosMulReflectLE R] {A : Matrix n n R} (hA : A.PosDef)
    (x y : n → R) : star (star x ⬝ᵥ A *ᵥ y) * (star x ⬝ᵥ A *ᵥ y) ≤
      (star x ⬝ᵥ A *ᵥ x) * (star y ⬝ᵥ A *ᵥ y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have comm (x y : n → R) : star (star x ⬝ᵥ A *ᵥ y) = star y ⬝ᵥ A *ᵥ x := by
    rw [star_dotProduct, star_star, star_mulVec, hA.isHermitian.eq, dotProduct_mulVec]
  have := hA.posSemidef.dotProduct_mulVec_nonneg
    ((star y ⬝ᵥ A *ᵥ y) • x - star (star x ⬝ᵥ A *ᵥ y) • y)
  refine le_of_mul_le_mul_left (sub_nonneg.mp (this.trans_eq ?_)) (hA.dotProduct_mulVec_pos hy)
  simp [comm, mulVec_sub, mulVec_smul]
  ring

end

theorem isSquare_iff_even_factorization {n : ℕ} :
    IsSquare n ↔ ∀ p : ℕ, p.Prime → Even (n.factorization p) := by
  by_cases h0 : n = 0
  · simp [h0]
  constructor
  · intro ⟨m, hmn⟩ p hp
    have hm : m ≠ 0 := mul_self_ne_zero.mp (hmn ▸ h0)
    simp [hmn, Nat.factorization_mul hm hm]
  · refine fun h ↦ ⟨n.factorization.prod fun a b ↦ a ^ (b / 2), ?_⟩
    rw [← pow_two, ← powMonoidHom_apply, map_finsuppProd]
    nth_rw 1 [← Nat.prod_factorization_pow_eq_self h0]
    refine Finsupp.prod_congr fun p hp ↦ ?_
    rw [powMonoidHom_apply, ← pow_mul,
      Nat.div_two_mul_two_of_even (h p (Nat.prime_of_mem_primeFactors hp))]

open NumberField in
theorem house_pow {K : Type*} [Field K] [NumberField K] (α : K) (i : ℕ) :
    house (α ^ i) = house α ^ i := by
  simp only [house_eq_sup', map_pow, nnnorm_pow, ← NNReal.coe_pow, NNReal.coe_inj]
  exact (Finset.apply_sup'_eq_sup'_comp _ (· ^ i) (pow_left_mono i).map_sup).symm

theorem ncard_Icc {α : Type*} [Preorder α] [LocallyFiniteOrder α] (a b : α) :
    (Set.Icc a b).ncard = (Finset.Icc a b).card := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset]

open PowerSeries in
theorem constantCoeff_subst_of_constantCoeff_zero {R S τ : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {a : MvPowerSeries τ S} (ha : a.constantCoeff = 0) (f : PowerSeries R) :
    MvPowerSeries.constantCoeff (subst a f) = algebraMap R S f.constantCoeff := by
  rw [constantCoeff_subst (HasSubst.of_constantCoeff_zero ha),
    finsum_eq_single _ 0 (fun d hd ↦ by rw [map_pow, ha, zero_pow hd, smul_zero])]
  simp [Algebra.algebraMap_eq_smul_one, coeff_zero_eq_constantCoeff_apply]

end GeneralLemmas
