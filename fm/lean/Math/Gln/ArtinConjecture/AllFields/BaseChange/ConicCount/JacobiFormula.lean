import Mathlib
namespace ArtinAllFields.BaseChange₃.Near
open Matrix

variable {R k ι σ : Type} [CommRing R] [Field k]

theorem der_prod [DecidableEq ι] (D : Derivation ℤ R R) (f : ι → R) (s : Finset ι) :
    D (∏ i ∈ s, f i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (f i) else f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, D.leibniz, ih, smul_eq_mul, if_true, Finset.mul_sum]
    rw [add_comm, mul_comm]
    congr 1
    · exact congrArg _ (Finset.prod_congr rfl fun i hi => by rw [if_neg (ne_of_mem_of_not_mem hi ha)])
    · exact Finset.sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_of_not_mem hi ha).symm]

theorem der_det [Fintype ι] [DecidableEq ι] (D : Derivation ℤ R R) (B : Matrix ι ι R) :
    D B.det = ∑ i : ι × ι, B.adjugate i.2 i.1 * D (B i.1 i.2) := by
  have : D B.det = ∑ j, B.cramer (fun i => D (B i j)) j := by
    simp only [cramer_apply, det_apply, map_sum, Units.smul_def, map_zsmul, der_prod, Finset.smul_sum, updateCol_apply]
    rw [Finset.sum_comm]
    congr! 4 with j _ τ _ i
    split_ifs with h <;> simp [h]
  rw [this, Fintype.sum_prod_type_right]
  simp only [cramer_eq_adjugate_mulVec, mulVec, dotProduct]

theorem exists_two_ker [Fintype ι] [DecidableEq ι] {B : Matrix ι ι k} (h : B.det = 0) (ha : B.adjugate = 0) :
    ∃ b : Fin 2 → ι → k, LinearIndependent k b ∧ ∀ a, B *ᵥ b a = 0 := by
  obtain ⟨b, b0, hb⟩ := exists_mulVec_eq_zero_iff.2 h
  obtain ⟨c, c0, hc⟩ := exists_vecMul_eq_zero_iff.2 h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 b0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 c0
  obtain ⟨d, d0, hd⟩ := exists_mulVec_eq_zero_iff.2 ((adjugate_apply B j i).symm.trans (congrFun₂ ha j i))
  have dj : d j = 0 := by simpa [mulVec] using congrFun hd i
  have off (t) (ht : t ≠ i) : (B *ᵥ d) t = 0 := by simpa [mulVec, ht] using congrFun hd t
  have on : c ⬝ᵥ B *ᵥ d = 0 := by rw [dotProduct_mulVec, hc, zero_dotProduct]
  rw [dotProduct, Fintype.sum_eq_single i fun t ht => by rw [off t ht, mul_zero]] at on
  refine ⟨![d, b], (LinearIndependent.pair_iff' d0).2 fun a e => hj (by simp [← e, dj]), Fin.forall_fin_two.2 ⟨funext fun t => ?_, hb⟩⟩
  by_cases ht : t = i
  · exact ht ▸ (mul_eq_zero.1 on).resolve_left hi
  · exact off t ht

theorem exists_two_ker_lift [Fintype ι] [DecidableEq ι] {𝔓 : Ideal R} [𝔓.IsPrime] {B : Matrix ι ι R} (h : B.det ∈ 𝔓)
    (ha : ∀ i j, B.adjugate i j ∈ 𝔓) : ∃ b : Fin 2 → ι → R,
      LinearIndependent 𝔓.ResidueField (fun a i => algebraMap R 𝔓.ResidueField (b a i)) ∧ ∀ a i, ∑ j, B i j * b a j ∈ 𝔓 := by
  obtain ⟨b, li, hb⟩ := exists_two_ker (B := (algebraMap R 𝔓.ResidueField).mapMatrix B)
    (by rw [← RingHom.map_det]; simpa) (by rw [← RingHom.map_adjugate]; ext i j; simpa using ha i j)
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (R ⧸ 𝔓)) (Function.uncurry b)
  obtain ⟨w, hw⟩ := IsLocalization.map_units 𝔓.ResidueField t
  have this (a i) : ∃ r : R, algebraMap R 𝔓.ResidueField r = w * b a i := by
    obtain ⟨r, hr⟩ := ht (a, i)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨r, by rw [hw, ← Algebra.smul_def]; exact hr⟩
  choose r hr using this
  refine ⟨r, by simp only [hr]; exact li.units_smul fun _ => w, fun a i => ?_⟩
  rw [← Ideal.algebraMap_residueField_eq_zero]
  simp only [map_sum, map_mul, hr, mul_left_comm _ (w : 𝔓.ResidueField), ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (congrFun (hb a) i)

theorem linearIndependent_iff_minor [Fintype ι] [DecidableEq ι] (M : ι → σ → k) :
    LinearIndependent k M ↔ ∃ e : ι → σ, (Matrix.of fun i j => M i (e j)).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' k (flip M)
    rw [span_flip_eq_top_iff_linearIndependent.2 h] at sp
    let e := (Pi.basisFun k ι).indexEquiv (Module.Basis.mk li sp.ge)
    exact ⟨a ∘ e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (li.comp e e.injective))).ne_zero⟩
  · rintro ⟨e, he⟩
    exact LinearIndependent.of_comp (LinearMap.funLeft k k e) (linearIndependent_rows_of_det_ne_zero he)

open MvPowerSeries in
theorem coeff_one_mul (a b : MvPowerSeries σ R) (i : σ) : coeff (Finsupp.single i 1) (a * b) =
    constantCoeff a * coeff (Finsupp.single i 1) b + coeff (Finsupp.single i 1) a * constantCoeff b := by
  classical
  simp [coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.sum_antidiagonal_succ]

end ArtinAllFields.BaseChange₃.Near
