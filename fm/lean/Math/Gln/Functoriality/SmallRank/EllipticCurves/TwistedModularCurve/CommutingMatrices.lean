import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.SupersingularDefs
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
noncomputable section
namespace TotallyRealModularity.P.X
section field
variable {k : Type} [Field k]

lemma key {A n : Matrix (Fin 2) (Fin 2) k} (hD : ¬ IsSquare (A.trace ^ 2 - 4 * A.det)) (h1 : n.trace = 0)
    (h2 : (n * A).trace = 0) (h3 : n.det = 0) : n = 0 := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hD h1 h2 h3
  have hw : n 1 1 = -n 0 0 := by linear_combination h1
  rw [hw] at h2 h3
  have hy : n 0 1 = 0 := by
    by_contra y0
    refine hD ⟨(2 * A 0 1 * n 0 0 - (A 0 0 - A 1 1) * n 0 1) / n 0 1, ?_⟩
    field_simp
    linear_combination 4 * A 0 1 * (n 0 1 * h2 + A 0 1 * h3)
  have hz : n 1 0 = 0 := by
    by_contra z0
    refine hD ⟨(2 * A 1 0 * n 0 0 - (A 0 0 - A 1 1) * n 1 0) / n 1 0, ?_⟩
    field_simp
    linear_combination 4 * A 1 0 * (n 1 0 * h2 + A 1 0 * h3)
  rw [hy] at h3
  have hx : n 0 0 = 0 := by
    have : n 0 0 ^ 2 = 0 := by linear_combination -h3
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hx, hy, hz, hw]

lemma off {A : Matrix (Fin 2) (Fin 2) k} (hD : ¬ IsSquare (A.trace ^ 2 - 4 * A.det)) : A 1 0 ≠ 0 := fun h =>
  hD ⟨A 0 0 - A 1 1, by simp only [Matrix.trace_fin_two, Matrix.det_fin_two, h]; ring⟩

lemma comm_coord {A M : Matrix (Fin 2) (Fin 2) k} (h0 : A 1 0 ≠ 0) (hc : M * A = A * M) : ∃ a b : k,
    M 0 0 = a + b * A 0 0 ∧ M 0 1 = b * A 0 1 ∧ M 1 0 = b * A 1 0 ∧ M 1 1 = a + b * A 1 1 := by
  have e := fun i j => congrFun (congrFun hc i) j
  have e00 := e 0 0
  have e10 := e 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
  refine ⟨M 0 0 - M 1 0 / A 1 0 * A 0 0, M 1 0 / A 1 0, by ring, ?_, by field_simp, ?_⟩
  · field_simp
    linear_combination e00
  · field_simp
    linear_combination e10

lemma eq_of_comm {A M N : Matrix (Fin 2) (Fin 2) k} (hD : ¬ IsSquare (A.trace ^ 2 - 4 * A.det)) (hc : M * A = A * M)
    (ht : N.trace = M.trace) (hd : N.det = M.det) (hA : (N * A).trace = (M * A).trace) : N = M := by
  obtain ⟨a, b, e0, e1, e2, e3⟩ := comm_coord (off hD) hc
  refine sub_eq_zero.1 (key hD ?_ ?_ ?_)
  · rw [Matrix.trace_sub, ht, sub_self]
  · rw [Matrix.sub_mul, Matrix.trace_sub, hA, sub_self]
  · simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply] at *
    rw [e0, e1, e2, e3] at *
    linear_combination hd - (a + b * (A 0 0 + A 1 1)) * ht + b * hA

lemma comp {A : Matrix (Fin 2) (Fin 2) k} (h0 : A 1 0 ≠ 0) : ∃ Z : GL (Fin 2) k,
    A * Z.val = Z.val * !![0, -A.det; 1, A.trace] := by
  have hd : (!![1, A 0 0; 0, A 1 0] : Matrix (Fin 2) (Fin 2) k).det ≠ 0 := by simpa [Matrix.det_fin_two] using h0
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, ?_⟩
  show A * !![1, A 0 0; 0, A 1 0] = !![1, A 0 0; 0, A 1 0] * _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring

lemma conj {A B : Matrix (Fin 2) (Fin 2) k} (hD : ¬ IsSquare (A.trace ^ 2 - 4 * A.det)) (ht : A.trace = B.trace)
    (hd : A.det = B.det) : ∃ Y : GL (Fin 2) k, B * Y.val = Y.val * A := by
  obtain ⟨Z, hZ⟩ := comp (off hD)
  obtain ⟨W, hW⟩ := comp (off (A := B) (by rwa [← ht, ← hd]))
  rw [← ht, ← hd] at hW
  refine ⟨W * Z⁻¹, ?_⟩
  have i1 : Z.val * Z⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have i2 : Z⁻¹.val * Z.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e : Z⁻¹.val * A = !![0, -A.det; 1, A.trace] * Z⁻¹.val := by
    calc Z⁻¹.val * A = Z⁻¹.val * (A * (Z.val * Z⁻¹.val)) := by rw [i1, Matrix.mul_one]
      _ = Z⁻¹.val * (A * Z.val) * Z⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hZ, ← Matrix.mul_assoc, i2, Matrix.one_mul]
  rw [Units.val_mul, Matrix.mul_assoc W.val, e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW]
end field

section fin
variable {l : ℕ} [Fact l.Prime]

lemma univ (h2 : l ≠ 2) {A : Matrix (Fin 2) (Fin 2) (ZMod l)} (hD : ¬ IsSquare (A.trace ^ 2 - 4 * A.det))
    {c : ZMod l} : ∃ a b : ZMod l, (a • (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) + b • A).det = c := by
  have t0 : (2 : ZMod l) ≠ 0 := fun e => h2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    ((ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast e)))
  set D := A.trace ^ 2 - 4 * A.det with hDd
  have D0 : D ≠ 0 := fun e => hD (e ▸ ⟨0, by simp⟩)
  have hc : ringChar (ZMod l) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨u, b, e⟩ := FiniteField.exists_root_sum_quadratic (R := ZMod l)
    (f := X ^ 2 - C (4 * c)) (g := C (-D) * X ^ 2)
    (degree_X_pow_sub_C (by decide) _) (degree_C_mul_X_pow 2 (neg_ne_zero.2 D0))
    (by rw [ZMod.card]; exact (Nat.Prime.eq_two_or_odd Fact.out).resolve_left h2)
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at e
  refine ⟨(u - b * A.trace) / 2, b, ?_⟩
  have t4 : (4 : ZMod l) ≠ 0 := by
    rw [show (4 : ZMod l) = 2 * 2 by norm_num]; exact mul_ne_zero t0 t0
  refine mul_left_cancel₀ t4 ?_
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hDd, smul_eq_mul] at *
  simp only [Matrix.trace_fin_two] at *
  simp
  field_simp
  left
  linear_combination e

theorem alg : Alg := by
  intro l _ H r r' h2 hr hr' hT g₀ hg₀ hD hc
  set A := (r' g₀).val with hAd
  obtain ⟨t0, d0⟩ := hT g₀ hg₀
  have hD' : ¬ IsSquare (A.trace ^ 2 - 4 * A.det) := by rwa [← t0, ← d0]
  obtain ⟨Y, hY⟩ := conj hD t0 d0
  have i1 : Y.val * Y⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have i2 : Y⁻¹.val * Y.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hcm : ∀ g ∈ H, (r' g).val * A = A * (r' g).val := fun g hg => by
    rw [hAd, ← Units.val_mul, ← Units.val_mul, hc g hg]
  have tr : ∀ N : Matrix (Fin 2) (Fin 2) (ZMod l), (Y.val * N * Y⁻¹.val).trace = N.trace := fun N => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, i2, Matrix.one_mul]
  have hN : ∀ g ∈ H, Y.val * (r g).val * Y⁻¹.val = (r' g).val := fun g hg => by
    obtain ⟨t1, d1⟩ := hT g hg
    obtain ⟨t2, -⟩ := hT (g * g₀) (H.mul_mem hg hg₀)
    rw [hr g hg g₀ hg₀, hr' g hg g₀ hg₀, Units.val_mul, Units.val_mul] at t2
    refine eq_of_comm hD' (hcm g hg) (by rw [tr, t1]) ?_ ?_
    · rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, i2, Matrix.det_one, one_mul, d1]
    · show _ = ((r' g).val * (r' g₀).val).trace
      rw [← t2, ← tr ((r g).val * (r g₀).val)]
      congr 1
      have : A = Y.val * (r g₀).val * Y⁻¹.val := by
        rw [← hY, Matrix.mul_assoc, i1, Matrix.mul_one]
      rw [this]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Y⁻¹.val Y.val, i2, Matrix.one_mul]
  have hYd : Y.val.det ≠ 0 := fun e => by
    have := congrArg Matrix.det i1
    rw [Matrix.det_mul, e, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  obtain ⟨a, b, hab⟩ := univ h2 hD' (c := Y.val.det⁻¹)
  have hX : ((a • (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) + b • A) * Y.val).det ≠ 0 := by
    rw [Matrix.det_mul, hab, inv_mul_cancel₀ hYd]; exact one_ne_zero
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hX, ?_, fun g hg => Units.ext ?_⟩
  · show ((a • (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) + b • A) * Y.val).det = 1
    rw [Matrix.det_mul, hab, inv_mul_cancel₀ hYd]
  · show (r' g).val * ((a • (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) + b • A) * Y.val) =
      ((a • (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) + b • A) * Y.val) * (r g).val
    have e : (r' g).val * Y.val = Y.val * (r g).val := by
      rw [← hN g hg, Matrix.mul_assoc, Matrix.mul_assoc, i2, Matrix.mul_one]
    have c : (r' g).val * (a • (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) + b • A) =
        (a • (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) + b • A) * (r' g).val := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hcm g hg,
        Matrix.mul_one, Matrix.one_mul]
    rw [← Matrix.mul_assoc, c, Matrix.mul_assoc, e, Matrix.mul_assoc]
end fin
end TotallyRealModularity.P.X
