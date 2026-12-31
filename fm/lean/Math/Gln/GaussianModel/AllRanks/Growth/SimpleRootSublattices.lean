import Gln.GaussianModel.AllRanks.Growth.LatticeMahlerCriterion
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Polynomial.FieldDivision

noncomputable section

namespace Grand.Growth
open Matrix Finset Polynomial
variable {n p : ℕ} {R : Type} [CommRing R] {A B Θ Θ' : Matrix (Fin n) (Fin n) ℤ} {f : ℤ[X]}

theorem cast_transpose (M : Matrix (Fin n) (Fin n) ℤ) : cast R Mᵀ = (cast R M)ᵀ := rfl

theorem cast_injective [CharZero R] : Function.Injective (cast (n := n) R) := Matrix.map_injective Int.cast_injective

theorem semiconj_aeval {S : Type} [Ring S] [Algebra ℤ S] {a b c : S} (h : a * b = c * a) (f : ℤ[X]) : a * aeval b f = aeval c f * a := by
  induction f using Polynomial.induction_on' with
  | add f g x y => simp only [map_add, mul_add, add_mul, x, y]
  | monomial k z => simp only [aeval_monomial, ← Algebra.smul_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, (SemiconjBy.pow_right h k).eq]

theorem aeval_transpose (Θ : Matrix (Fin n) (Fin n) ℤ) (f : ℤ[X]) : aeval Θᵀ f = (aeval Θ f)ᵀ := by
  simp only [aeval_eq_sum_range, transpose_sum, transpose_smul, transpose_pow]

theorem cast_aeval (Θ : Matrix (Fin n) (Fin n) ℤ) (f : ℤ[X]) : cast R (aeval Θ f) = aeval (cast R Θ) (f.map (algebraMap ℤ R)) := by
  rw [aeval_map_algebraMap]; exact (aeval_algHom_apply (Algebra.ofId ℤ R).mapMatrix Θ f).symm

theorem vecMul_aeval {M : Matrix (Fin n) (Fin n) R} {α : Fin n → R} {t : R} (h : α ᵥ* M = t • α) (f : R[X]) : α ᵥ* aeval M f = f.eval t • α := by
  induction f using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one, vecMul_smul]
  | add f g x y => simp only [map_add, vecMul_add, x, y, eval_add, add_smul]
  | monomial k a x => rw [pow_succ, ← mul_assoc, map_mul, ← vecMul_vecMul, x, aeval_X, smul_vecMul, h, eval_mul_X, mul_smul]

theorem mulVec_aeval {M : Matrix (Fin n) (Fin n) R} {π : Fin n → R} {t : R} (h : M *ᵥ π = t • π) (f : R[X]) : aeval M f *ᵥ π = f.eval t • π := by
  rw [← vecMul_aeval ((vecMul_transpose ..).trans h), ← vecMul_transpose]
  simp only [aeval_eq_sum_range, transpose_sum, transpose_smul, transpose_pow]

theorem exists_casimir {α π : Fin n → R} {t : R} (a : α ᵥ* cast R Θ = t • α) (b : cast R Θ' *ᵥ π = t • π) (Y) (f : ℤ[X]) :
    ∃ Z, Θ * Z - Z * Θ' = aeval Θ f * Y - Y * aeval Θ' f ∧ α ᵥ* cast R Z ⬝ᵥ π = aeval t (derivative f) * (α ᵥ* cast R Y ⬝ᵥ π) := by
  induction f using Polynomial.induction_on with
  | C c => exact ⟨0, by rw [aeval_C, aeval_C, Algebra.commutes]; simp, by simp⟩
  | add f g x y =>
    obtain ⟨⟨Z, x, x'⟩, Z', y, y'⟩ := And.intro x y
    exact ⟨Z + Z', by simp only [map_add, mul_add, add_mul, add_sub_add_comm, x, y], by simp only [map_add, vecMul_add, add_dotProduct, x', y', add_mul]⟩
  | monomial k c h =>
    rw [pow_succ, ← mul_assoc]
    generalize C c * X ^ k = f at *
    obtain ⟨Z, x, y⟩ := h
    refine ⟨Θ * Z + Y * aeval Θ' f, ?_, ?_⟩
    · rw [map_mul (aeval Θ'), mul_comm f, map_mul, aeval_X, aeval_X]
      linear_combination (norm := noncomm_ring) congr(Θ * $x)
    · rw [map_add, map_mul, map_mul, vecMul_add, add_dotProduct, ← vecMul_vecMul, ← vecMul_vecMul, a, smul_vecMul, smul_dotProduct, y,
        ← dotProduct_mulVec (α ᵥ* _), cast_aeval, mulVec_aeval b, dotProduct_smul, eval_map_algebraMap, derivative_mul]
      simp only [map_add, map_mul, aeval_X, derivative_X, _root_.map_one, smul_eq_mul]; ring

def cofactor (f : ℤ[X]) (t : R) : R[X] := f.map (algebraMap ℤ R) /ₘ (X - C t)

theorem mul_cofactor {t : R} (h : aeval t f = 0) : (X - C t) * cofactor f t = f.map (algebraMap ℤ R) :=
  mul_divByMonic_eq_iff_isRoot.2 ((eval_map_algebraMap ..).trans h)

theorem eval_cofactor {t : R} (h : aeval t f = 0) : (cofactor f t).eval t = aeval t (derivative f) := by
  rw [← eval_map_algebraMap, ← derivative_map, ← mul_cofactor h]; simp

theorem vecMul_cofactor {t : R} (h : aeval t f = 0) (z : aeval Θ f = 0) (α : Fin n → R) :
    α ᵥ* aeval (cast R Θ) (cofactor f t) ᵥ* cast R Θ = t • α ᵥ* aeval (cast R Θ) (cofactor f t) := by
  have := congr(aeval (cast R Θ) $(mul_cofactor h))
  rw [← cast_aeval, z, map_zero, mul_comm, map_mul, map_sub, aeval_X, aeval_C, mul_sub, sub_eq_zero, ← Algebra.commutes, ← Algebra.smul_def] at this
  rw [vecMul_vecMul, this, vecMul_smul]

variable [prime : Fact p.Prime] {α π : Fin n → ZMod p} {t : ZMod p}

namespace Dual
variable (h : Dual A B α π)
include h

theorem exists_action (a : α ᵥ* cast (ZMod p) Θ = t • α) : ∃ Θ', A * Θ = Θ' * A ∧ Θ * B = B * Θ' ∧ cast (ZMod p) Θ' *ᵥ π = t • π := by
  have e : cast (ZMod p) (A * Θ) = vecMulVec (t • π) α := by rw [map_mul, h.cast_eq, vecMulVec_mul, a, vecMulVec_smul, smul_vecMulVec]
  have zero : cast (ZMod p) (A * Θ * B) = 0 := by rw [map_mul, e, vecMulVec_mul, h.vecMul_eq]; simp
  choose M m using fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun₂ zero i j)
  replace m : A * Θ * B = (p : ℤ) • of M := Matrix.ext m
  have inj := smul_right_injective (Matrix (Fin n) (Fin n) ℤ) (Nat.cast_ne_zero (R := ℤ).2 prime.out.ne_zero)
  have x : A * Θ = of M * A := inj (by simp only [← smul_mul_assoc, ← m]; rw [mul_assoc _ B, h.mul_eq', mul_smul_one, smul_mul_assoc])
  refine ⟨of M, x, inj (by simp only [← mul_smul_comm, ← m, ← mul_assoc, h.mul_eq']; simp only [smul_mul_assoc, mul_smul_comm, one_mul]), funext fun i => ?_⟩
  obtain ⟨k, nz⟩ : ∃ k, α k ≠ 0 := Function.ne_iff.1 h.left
  rw [x, map_mul, h.cast_eq, mul_vecMulVec] at e
  exact mul_right_cancel₀ nz (congrFun₂ e i k)

theorem exists_intertwiner (a : α ᵥ* cast (ZMod p) Θ = t • α) (b : cast (ZMod p) Θ' *ᵥ π = t • π) (x : A * Θ = Θ' * A) (y : Θ * B = B * Θ')
    (z : aeval Θ f = 0) (z' : aeval Θ' f = 0) (simple : aeval t (derivative f) ≠ 0) : ∃ M, M * Θ = Θ' * M ∧ ¬(p : ℤ) ∣ M.det := by
  obtain ⟨⟨i, ni⟩, j, nj⟩ : (∃ k, α k ≠ 0) ∧ ∃ k, π k ≠ 0 := ⟨Function.ne_iff.1 h.left, Function.ne_iff.1 h.right⟩
  obtain ⟨Z, e, ne⟩ := exists_casimir a b (single i j 1) f
  rw [z, z', zero_mul, mul_zero, sub_self, sub_eq_zero] at e
  replace ne := ne.trans_ne (mul_ne_zero simple (by simpa [vecMul, dotProduct, Matrix.single_apply, ite_and] using ⟨ni, nj⟩))
  have unit : (cast (ZMod p) (B + Z * A * Z)).det ≠ 0 := fun zero => by
    obtain ⟨v, nz, zero⟩ := exists_mulVec_eq_zero_iff.2 zero
    rw [map_add, map_mul, map_mul, h.cast_eq, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul] at zero
    have dot := congr(α ⬝ᵥ $zero)
    rw [dotProduct_add, dotProduct_mulVec, h.vecMul_eq, zero_dotProduct, zero_add, dotProduct_smul, dotProduct_zero, dotProduct_mulVec α _ π, smul_eq_mul, mul_eq_zero, or_iff_left ne] at dot
    rw [dot, zero_smul, add_zero] at zero
    obtain ⟨v, rfl⟩ : ∃ u : Fin n → ℤ, (fun i => (u i : ZMod p)) = v := ⟨fun i => (v i).val, by simp⟩
    rw [cast_mulVec] at zero
    choose s hs using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun zero i)
    obtain rfl : A *ᵥ s = v := smul_right_injective _ (Nat.cast_ne_zero (R := ℤ).2 prime.out.ne_zero) <| by
      simpa only [mulVec_mulVec, h.mul_eq, smul_mulVec, one_mulVec, mulVec_smul] using congr(A *ᵥ $(show B *ᵥ v = (p : ℤ) • s from funext hs)).symm
    rw [show (fun i => ((A *ᵥ s) i : ZMod p)) = _ from (h.bijOn _).mapsTo (x := s) rfl] at dot nz
    rw [dotProduct_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_left ne] at dot
    exact nz (by rw [dot, zero_smul])
  have comm : Θ * (B + Z * A * Z) = (B + Z * A * Z) * Θ' := by
    linear_combination (norm := noncomm_ring) y + congr($e * A * Z) - congr(Z * $x * Z) + congr(Z * A * $e)
  generalize B + Z * A * Z = M at *
  rw [det_cast] at unit
  refine ⟨M.adjugate, smul_right_injective _ (r := M.det) (fun z => unit (by simp [z])) ?_, ?_⟩
  · have := congr(M.adjugate * $comm * M.adjugate)
    rwa [← mul_assoc, ← mul_assoc, adjugate_mul, mul_assoc _ M, mul_adjugate, mul_smul_one, smul_one_mul, smul_mul_assoc] at this
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, det_adjugate, Int.cast_pow]; exact pow_ne_zero _ unit

theorem aeval_eq_zero (x : A * Θ = Θ' * A) (z : aeval Θ f = 0) : aeval Θ' f = 0 := by
  have := congr($(semiconj_aeval x f) * B)
  rw [z, mul_zero, zero_mul, mul_assoc, h.mul_eq, mul_smul_one] at this
  exact (smul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 prime.out.ne_zero)

end Dual

omit prime in
theorem charpoly_eq_pow {k : ℕ} (irr : Prime f) (monic : f.Monic) (z : aeval Θ f = 0) (deg : k * f.natDegree = n) : Θ.charpoly = f ^ k := by
  have dvd := _root_.map_dvd (aeval (C.mapMatrix Θ : Matrix _ _ ℤ[X])) (neg_dvd.2 (dvd_neg.2 (X_sub_C_dvd_sub_C_eval (a := X) (p := f.map (algebraMap ℤ ℤ[X])))))
  have zero : aeval (C.mapMatrix Θ : Matrix _ _ ℤ[X]) (f.map (algebraMap ℤ ℤ[X])) = 0 := by
    rw [show (C : ℤ →+* ℤ[X]) = Int.castRingHom _ from Subsingleton.elim ..]
    convert (cast_aeval (R := ℤ[X]) Θ f).symm.trans (by rw [z, map_zero])
    exact Subsingleton.elim ..
  rw [neg_sub, neg_sub, map_sub, map_sub, zero, sub_zero, aeval_X, aeval_C, aeval_C, eval_map_algebraMap, aeval_X_left_apply] at dvd
  replace dvd : Θ.charpoly ∣ _ := _root_.map_dvd detMonoidHom dvd
  rw [coe_detMonoidHom, Algebra.algebraMap_eq_smul_one, det_smul, det_one, mul_one] at dvd
  obtain ⟨j, -, e⟩ := (dvd_prime_pow irr _).1 dvd
  replace e := eq_of_monic_of_associated Θ.charpoly_monic (monic.pow j) e
  have := congr(natDegree $e)
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_pow] at this
  rw [e, Nat.eq_of_mul_eq_mul_right (monic.natDegree_pos_of_not_isUnit irr.2.1) (deg.trans this)]

theorem finrank_eigenspace_le {k : ℕ} (h : Θ.charpoly = f ^ k) (simple : aeval t (derivative f) ≠ 0) :
    Module.finrank (ZMod p) (Module.End.eigenspace (cast (ZMod p) Θ).toLin' t) ≤ k := by
  classical
  refine (LinearMap.finrank_eigenspace_le _ t).trans ?_
  rw [charpoly_toLin', show (cast (ZMod p) Θ).charpoly = _ from Θ.charpoly_map (algebraMap ℤ _), h, Polynomial.map_pow, ← count_roots, roots_pow, Multiset.count_nsmul, count_roots]
  refine mul_le_of_le_one_right' (not_lt.1 fun l => simple ?_)
  rw [← eval_map_algebraMap, ← derivative_map]; exact isRoot_iterate_derivative_of_lt_rootMultiplicity l

theorem exists_chart {k : ℕ} (h : Θ.charpoly = f ^ k) (simple : aeval t (derivative f) ≠ 0) (i : Fin n) :
    ∃ (o : Fin n → ZMod p) (φ : (Fin (k - 1) → ZMod p) →ₗ[ZMod p] Fin n → ZMod p), (∀ y, cast (ZMod p) Θ *ᵥ (o + φ y) = t • (o + φ y)) ∧
      ∀ x, cast (ZMod p) Θ *ᵥ x = t • x → x i = 1 → ∃ y, o + φ y = x := by
  have le := finrank_eigenspace_le h simple
  have mem (x) : cast (ZMod p) Θ *ᵥ x = t • x ↔ x ∈ Module.End.eigenspace (cast (ZMod p) Θ).toLin' t := by rw [Module.End.mem_eigenspace_iff, toLin'_apply]
  simp only [mem]
  generalize Module.End.eigenspace (cast (ZMod p) Θ).toLin' t = E at *
  by_cases! none : ∀ x ∈ E, x i ≠ 1
  · exact ⟨0, 0, by simp, fun x m e => (none x m e).elim⟩
  obtain ⟨o, m, one⟩ := none
  have lt := Submodule.finrank_lt_finrank_of_lt (inf_lt_left (a := E) (b := LinearMap.ker (LinearMap.proj i)).2 fun l => by simpa [one] using l m)
  obtain ⟨ψ, inj⟩ := (finrank_le_iff_exists_linearMap (R := ZMod p) (M := ↥(E ⊓ LinearMap.ker (LinearMap.proj i))) (M' := Fin (k - 1) → ZMod p)).1
    (by rw [Module.finrank_fin_fun]; omega)
  obtain ⟨φ, inv⟩ := ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  refine ⟨o, Submodule.subtype _ ∘ₗ φ, fun y => add_mem m (φ y).2.1, fun x a b => ⟨ψ ⟨x - o, sub_mem a m, by simp [b, one]⟩, ?_⟩⟩
  rw [LinearMap.comp_apply, ← φ.comp_apply, inv]; simp

end Grand.Growth
