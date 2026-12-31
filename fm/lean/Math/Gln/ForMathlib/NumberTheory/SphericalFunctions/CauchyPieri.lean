import Gln.ForMathlib.NumberTheory.SphericalFunctions.Symmetrize
import Gln.ForMathlib.NumberTheory.SphericalFunctions.CauchySeries

open Finset MvPolynomial

noncomputable section

namespace Science.SphericalFunctions

variable {A : Type*} [CommRing A] {n m : ℕ}

theorem IsGradedSeries.one {σ : Type*} (w : σ → ℕ) :
    IsGradedSeries w (1 : PowerSeries (MvPolynomial σ A)) := fun d => by
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · exact h ▸ isWeightedHomogeneous_one A w
  · exact isWeightedHomogeneous_zero A w d

theorem IsGradedSeries.mul {σ : Type*} {w : σ → ℕ} {F G : PowerSeries (MvPolynomial σ A)}
    (hF : IsGradedSeries w F) (hG : IsGradedSeries w G) : IsGradedSeries w (F * G) := fun d => by
  rw [PowerSeries.coeff_mul]
  exact IsWeightedHomogeneous.sum _ _ _ fun p hp =>
    mem_antidiagonal.1 hp ▸ (hF p.1).mul (hG p.2)

theorem isGradedSeries_factorSeries {σ : Type*} {w : σ → ℕ} (t : A) {a : MvPolynomial σ A}
    (ha : IsWeightedHomogeneous w a 1) : IsGradedSeries w (factorSeries (C t) a) := fun d => by
  rw [coeff_factorSeries]
  split_ifs with h
  · exact h ▸ isWeightedHomogeneous_one A w
  · rw [← C_1, ← C_sub]
    simpa using (ha.pow d).C_mul (1 - t)

theorem qPoly_isHomogeneous (t : A) (s : ℕ) : (qPoly n t s).IsHomogeneous s :=
  prod_induction _ (IsGradedSeries 1) (fun _ _ => IsGradedSeries.mul) (IsGradedSeries.one _)
    (fun i _ => isGradedSeries_factorSeries t (isWeightedHomogeneous_X A 1 i)) s

theorem qPoly_isSymmetric (t : A) (s : ℕ) : (qPoly n t s).IsSymmetric := fun σ => by
  have h := map_qValue (rename σ : MvPolynomial (Fin n) A →ₐ[A] _).toRingHom (C t) X s
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, rename_X] at h
  rw [qPoly, h, qValue, qValue, Equiv.prod_comp σ fun i => factorSeries (C t) (X i)]

theorem killCompl_qPoly {ι : Fin m → Fin n} (hι : Function.Injective ι) (t : A) (s : ℕ) :
    killCompl hι (qPoly n t s) = qPoly m t s := by
  have h := map_qValue (killCompl hι : MvPolynomial (Fin n) A →ₐ[A] _).toRingHom (C t) X s
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, killCompl_C] at h
  rw [qPoly, h, qPoly, qValue, qValue]
  congr 1
  rw [← prod_subset (subset_univ (univ.image ι)), prod_image hι.injOn]
  · refine prod_congr rfl fun j _ => ?_
    rw [← rename_X ι, killCompl_rename_app]
  · intro i _ hi
    have : i ∉ Set.range ι := by simpa using hi
    rw [killCompl, aeval_X, dif_neg this, factorSeries_zero]

theorem symmetrize_qPoly [IsDomain A] (t : A) {s : ℕ} (hs : s ≠ 0) :
    symmetrize t (qPoly (m + 1) t s) = symmetrize t (C (1 - t ^ (m + 1)) * X 0 ^ s) := by
  let F := FractionRing (MvPolynomial (Fin (m + 1)) A)
  let φ := algebraMap (MvPolynomial (Fin (m + 1)) A) F
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hx : Function.Injective fun i : Fin (m + 1) => φ (X i) := hφ.comp (X_injective)
  have he (p) : φ p = eval (fun i => φ (X i)) (map (φ.comp C) p) := by
    rw [eval_map]
    induction p using MvPolynomial.induction_on <;> simp [*]
  rw [← mul_one (qPoly _ _ _), symmetrize_mul t (qPoly_isSymmetric t s), symmetrize_one,
    ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  apply hφ
  rw [map_mul, map_mul, he (symmetrize _ _), map_symmetrize, map_pow, map_X,
    eval_symmetrize_X_pow _ _ hx, qPoly, map_qValue,
    qValue_eq_sum _ hx (fun i => (map_ne_zero_iff _ hφ).2 (X_ne_zero i)) hs]
  have h1 : φ (C (qFactorial t (m + 1))) = qFactorial (φ (C t)) m * ∑ j ∈ range (m + 1),
      φ (C t) ^ j := by
    simp [qFactorial, prod_range_succ]
  have h2 := mul_neg_geom_sum (φ (C t)) (m + 1)
  simp only [h1, map_sub, map_one, map_pow, RingHom.comp_apply, ← h2]
  ring

private theorem prod_update_update {M : Type*} [CommMonoid M] (f : Fin n → ℕ → M) (ν : Fin n → ℕ)
    {i j : Fin n} (hij : i ≠ j) (a b : ℕ) :
    ∏ k, f k (Function.update (Function.update ν i a) j b k) =
      f i a * f j b * ∏ k ∈ (univ.erase i).erase j, f k (ν k) := by
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
    Function.update_of_ne hij, Function.update_self, Function.update_self, mul_assoc]
  congr 2
  refine prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (mem_erase.1 hk).1,
    Function.update_of_ne (mem_erase.1 (mem_erase.1 hk).2).1]

private theorem sum_update_update (f : Fin n → ℕ → ℕ) (ν : Fin n → ℕ)
    {i j : Fin n} (hij : i ≠ j) (a b : ℕ) :
    ∑ k, f k (Function.update (Function.update ν i a) j b k) =
      f i a + f j b + ∑ k ∈ (univ.erase i).erase j, f k (ν k) :=
  prod_update_update (M := Multiplicative ℕ) f ν hij a b

theorem symmetrize_mem_symmetrizeSpan (t : A) (ν : Fin n → ℕ) :
    symmetrize t (∏ i, X i ^ ν i) ∈
      symmetrizeSpan t (∑ i, ν i) fun κ => toLex ν ≤ toLex κ := by
  induction hN : ∑ i : Fin n, i.val * ν i using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
  by_cases hν : Antitone ν
  · exact Submodule.subset_span ⟨ν, ⟨hν, rfl, le_rfl⟩, rfl⟩
  obtain ⟨i, j, hij, hlt⟩ := exists_lt_of_not_antitone hν
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hself : Function.update (Function.update ν i (ν i)) j (ν j) = ν := by simp
  set r : MvPolynomial (Fin n) A := ∏ k ∈ (univ.erase i).erase j, X k ^ ν k with hr
  have key (a b : ℕ) (ha : ν i < a) (hab : a + b = ν i + ν j) :
      symmetrize t (X i ^ a * X j ^ b * r) ∈
        symmetrizeSpan t (∑ i, ν i) fun κ => toLex ν ≤ toLex κ := by
    have h1 := ih _ ?_ (Function.update (Function.update ν i a) j b) rfl
    · rw [prod_update_update (fun k e => (X k ^ e : MvPolynomial (Fin n) A)) ν hne,
        sum_update_update (fun _ e => e) ν hne, hab, ← sum_update_update (fun _ e => e) ν hne,
        hself] at h1
      refine Submodule.span_mono (Set.image_mono ?_) h1
      rintro κ ⟨hκ₁, hκ₂, hκ₃⟩
      refine ⟨hκ₁, hκ₂, le_trans (le_of_lt ⟨i, fun k hk => ?_, ?_⟩) hκ₃⟩
      · have : k ≠ j := fun h => by rw [h, Fin.lt_def] at hk; omega
        simp [Function.update_of_ne this, Function.update_of_ne hk.ne]
      · simpa [Function.update_of_ne hne] using ha
    · rw [← hN, ← congrArg (fun ν : Fin n → ℕ => ∑ k : Fin n, k.val * ν k) hself]
      rw [sum_update_update (fun k e => k.val * e) ν hne,
        sum_update_update (fun k e => k.val * e) ν hne, hij]
      have : i.val * a + i.val * b = i.val * ν i + i.val * ν j := by rw [← mul_add, hab, mul_add]
      simp only [add_mul, one_mul]
      omega
  have hrs : rename (Equiv.swap i j) r = r := by
    rw [hr, map_prod]
    refine prod_congr rfl fun k hk => ?_
    rw [map_pow, rename_X, Equiv.swap_apply_of_ne_of_ne (mem_erase.1 (mem_erase.1 hk).2).1
      (mem_erase.1 hk).1]
  have hν' : (∏ k, X k ^ ν k : MvPolynomial (Fin n) A) = X i ^ ν i * X j ^ ν j * r := by
    rw [← prod_update_update (fun k e => (X k ^ e : MvPolynomial (Fin n) A)) ν hne, hself]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
  rw [hν', hk]
  rcases k.eq_zero_or_pos with rfl | hk0
  · have h := symmetrize_swap t hij (f := X i ^ ν i * X j ^ ν i * r) (by
      simp only [map_mul, map_pow, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, hrs]
      ring)
    have h2 : (X j - C t * X i) * (X i ^ ν i * X j ^ ν i * r) =
        X i ^ ν i * X j ^ (ν i + 0 + 1) * r - t • (X i ^ (ν i + 1) * X j ^ ν i * r) := by
      rw [smul_eq_C_mul]; ring
    rw [h2, map_sub, map_smul, sub_eq_zero] at h
    rw [h]
    exact Submodule.smul_mem _ _ (key _ _ (by omega) (by omega))
  · have h := symmetrize_swap t hij (f := X i ^ ν i * X j ^ ν i * (X i ^ k + X j ^ k) * r) (by
      simp only [map_mul, map_add, map_pow, rename_X, Equiv.swap_apply_left,
        Equiv.swap_apply_right, hrs]
      ring)
    have h2 : (X j - C t * X i) * (X i ^ ν i * X j ^ ν i * (X i ^ k + X j ^ k) * r) =
        X i ^ ν i * X j ^ (ν i + k + 1) * r - (t • (X i ^ (ν i + 1) * X j ^ (ν i + k) * r) +
          t • (X i ^ (ν i + k + 1) * X j ^ ν i * r) - X i ^ (ν i + k) * X j ^ (ν i + 1) * r) := by
      simp only [smul_eq_C_mul]; ring
    rw [h2, map_sub, sub_eq_zero, map_sub, map_add, map_smul, map_smul] at h
    rw [h]
    exact sub_mem (add_mem (Submodule.smul_mem _ _ (key _ _ (by omega) (by omega)))
      (Submodule.smul_mem _ _ (key _ _ (by omega) (by omega)))) (key _ _ (by omega) (by omega))

end Science.SphericalFunctions
