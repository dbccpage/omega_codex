import Gln.ForMathlib.Algebra.ProdZpow
import Gln.ForMathlib.NumberTheory.SphericalFunctions.Iwasawa
import Gln.ForMathlib.NumberTheory.Buildings.Theorems

open Finset Matrix

namespace Science.SphericalFunctions

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n : ℕ} {ϖ : Kˣ}

theorem exists_mem_orbit_torus (hϖ : IsUniformizer R ϖ) (y : GL (Fin n) K ⧸ maximalCompact R K n) :
    ∃ l : Fin n → ℤ, Antitone l ∧
      y ∈ MulAction.orbit (maximalCompact R K n) (torus ϖ l : _ ⧸ maximalCompact R K n) := by
  obtain ⟨π, hπ, h⟩ := hϖ
  obtain ⟨l, ⟨hl, k, k', hk⟩, -⟩ := Buildings.cartan_decomposition hπ y.out
  refine ⟨l, hl, ⟨_, k, rfl⟩, ?_⟩
  have : y.out = GeneralLinearGroup.map (algebraMap R K) k * torus ϖ l *
      GeneralLinearGroup.map (algebraMap R K) k' := Units.ext (by
    rw [hk, h, Units.val_mul, Units.val_mul, torus_val]
    rfl)
  rw [← y.out_eq', this]
  exact (QuotientGroup.mk_mul_of_mem (s := maximalCompact R K n) _ ⟨k', rfl⟩).symm

private theorem sum_le_sum_of_injective {s : ℕ} (hs : s ≤ n) {m : Fin n → ℤ} (hm : Monotone m)
    {p : Fin s → Fin n} (hp : Function.Injective p) :
    ∑ a, m (Fin.castLE hs a) ≤ ∑ a, m (p a) := by
  rw [← Equiv.sum_comp (Tuple.sort p) fun a => m (p a)]
  have h : StrictMono (p ∘ Tuple.sort p) :=
    (Tuple.monotone_sort p).strictMono_of_injective (hp.comp (Equiv.injective _))
  refine sum_le_sum fun ⟨a, ha⟩ _ => hm ?_
  change a ≤ ((p ∘ Tuple.sort p) ⟨a, ha⟩).val
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    exact (ih (by omega) (mem_univ _)).trans_lt (h (show (⟨a, by omega⟩ : Fin s) < ⟨a + 1, ha⟩ by simp))

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem minor_mem (hϖ : IsUniformizer R ϖ) {s : ℕ} (hs : s ≤ n) {m : Fin n → ℤ}
    (hm : Monotone m) {A : Matrix (Fin s) (Fin n) K} {B : Matrix (Fin n) (Fin s) K}
    (hA : ∀ i j, A i j ∈ (algebraMap R K).range) (hB : ∀ i j, B i j ∈ (algebraMap R K).range) :
    (ϖ : K) ^ (-∑ a, m (Fin.castLE hs a)) * (A * (torus ϖ m).1 * B).det ∈
      (algebraMap R K).range := by
  have h : (A * (torus ϖ m).1 * B).det = ∑ p : Fin s → Fin n,
      (A.submatrix id p).det * (ϖ : K) ^ (∑ a, m (p a)) * ∏ a, B (p a) a := by
    have (i j : Fin s) : (A * (torus ϖ m).1 * B) i j = ∑ l, A i l * (ϖ : K) ^ m l * B l j := by
      rw [mul_apply, torus_val]
      simp only [mul_diagonal]
    simp only [det_apply', this, prod_univ_sum, mul_sum, Fintype.piFinset_univ, sum_mul,
      ← SwanConductor.prod_zpow_right _ _ ϖ.ne_zero]
    rw [sum_comm]
    simp only [prod_mul_distrib, submatrix_apply, id, mul_assoc]
  rw [h, mul_sum]
  refine sum_mem fun p _ => ?_
  by_cases hp : Function.Injective p
  · have h₁ : (A.submatrix id p).det ∈ (algebraMap R K).range := by
      rw [det_apply']
      exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => hA _ _)
    have h₂ := (hϖ.zpow_mem_range_iff _).2 (sub_nonneg.2 (sum_le_sum_of_injective hs hm hp))
    convert mul_mem (mul_mem h₁ h₂) (prod_mem fun a (_ : a ∈ univ) => hB (p a) a) using 1
    rw [sub_eq_neg_add, zpow_add₀ ϖ.ne_zero]
    ring
  · obtain ⟨a, b, h₁, h₂⟩ := Function.not_injective_iff.1 hp
    rw [det_zero_of_column_eq h₂ fun k => by simp [h₁]]
    simp

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem torus_conj_mem_of_monotone (hϖ : IsUniformizer R ϖ) {m : Fin n → ℤ}
    (hm : Monotone m) {u k k' : GL (Fin n) K} (hu : u ∈ upperUnipotent K n)
    (hk : k ∈ maximalCompact R K n) (hk' : k' ∈ maximalCompact R K n)
    (h : u * torus ϖ m = k * torus ϖ m * k') :
    torus ϖ (-m) * u * (torus ϖ (-m))⁻¹ ∈ maximalCompact R K n := by
  refine (mem_maximalCompact_iff_of_mem_upperUnipotent (torus_conj_mem _ hu)).2 fun i j => ?_
  have hs : i.val + 1 ≤ n := i.2
  set q : Fin (i.val + 1) → Fin n := Fin.snoc (α := fun _ => Fin n) (Fin.castLE i.2.le) j with hq
  have h₁ := minor_mem hϖ hs hm (A := k.1.submatrix (Fin.castLE hs) id) (B := k'.1.submatrix id q)
    (fun _ _ => ((mem_maximalCompact_iff k).1 hk).1 _ _)
    (fun _ _ => ((mem_maximalCompact_iff k').1 hk').1 _ _)
  have h₂ : k.1.submatrix (Fin.castLE hs) id * (torus ϖ m).1 * k'.1.submatrix id q =
      (u * torus ϖ m).1.submatrix (Fin.castLE hs) q := by
    rw [h]
    rfl
  have h₃ : ((u * torus ϖ m).1.submatrix (Fin.castLE hs) q).IsUpperTriangular := by
    intro a b (hab : b < a)
    obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_le (Fin.le_last a)).ne
    rw [submatrix_apply, mul_torus_apply, hq, Fin.snoc_castSucc, hu.1, zero_mul]
    exact hab
  rw [h₂, det_of_isUpperTriangular h₃, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc] at h₁
  simp only [submatrix_apply, mul_torus_apply, hq, Fin.snoc_castSucc, Fin.snoc_last] at h₁
  rw [prod_congr rfl (g := fun a : Fin i => (ϖ : K) ^ m (Fin.castLE hs a.castSucc)) fun a _ => by
    rw [show Fin.castLE i.2.le a = Fin.castLE hs a.castSucc from rfl, hu.2, one_mul],
    SwanConductor.prod_zpow_right _ _ ϖ.ne_zero] at h₁
  convert h₁ using 1
  rw [torus_conj_apply, show Fin.castLE hs (Fin.last i) = i from rfl, neg_add, Pi.neg_apply,
    Pi.neg_apply, sub_neg_eq_add, zpow_add₀ ϖ.ne_zero, zpow_add₀ ϖ.ne_zero, _root_.zpow_neg,
    _root_.zpow_neg]
  field_simp

theorem eq_torus_of_monotone (hϖ : IsUniformizer R ϖ) {m : Fin n → ℤ} (hm : Monotone m)
    {y : GL (Fin n) K ⧸ maximalCompact R K n}
    (hy : y ∈ MulAction.orbit (maximalCompact R K n) (torus ϖ m : _ ⧸ maximalCompact R K n))
    (h : iwasawaExponent R ϖ y.out = m) : y = torus ϖ m := by
  obtain ⟨u, hu, k', hk', h'⟩ := iwasawaExponent_spec hϖ y.out
  obtain ⟨⟨k, hk⟩, hy⟩ := hy
  rw [h] at h'
  have h₁ : y = (u * torus ϖ m :) := by
    rw [← QuotientGroup.mk_mul_of_mem _ hk', ← h', QuotientGroup.out_eq']
  have h₂ : (k * torus ϖ m)⁻¹ * (u * torus ϖ m) ∈ maximalCompact R K n :=
    QuotientGroup.eq.1 (hy.trans h₁)
  have h₃ := torus_conj_mem_of_monotone hϖ hm hu hk h₂ (mul_inv_cancel_left _ _).symm
  rw [h₁, eq_comm, QuotientGroup.eq, ← mul_assoc]
  rwa [torus_neg, inv_inv] at h₃

end Science.SphericalFunctions
