import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.InvariantFormPairing
open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem bas {g : ℕ} {G : Type} [AddCommGroup G] (u v : (Fin g → ℂ) →+ G) {T T' : Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ z, u z = v (T *ᵥ z)) (h' : ∀ z, v z = u (T' *ᵥ z)) {P : Matrix (Fin g) κ ℂ} {j : Matrix κ κ ℝ}
    (b : IsBasis v.ker P j) : IsBasis u.ker (T' * P) j := by
  obtain ⟨b1, b2, b3⟩ := b
  have e1 : T * T' = 1 := by
    refine ext_of_mulVec_single fun a => ?_
    generalize (Pi.single a 1 : Fin g → ℂ) = z
    by_contra n
    choose m hm using fun c : ℂ => (b2 (c • ((T * T') *ᵥ z - (1 : Matrix _ _ ℂ) *ᵥ z))).1 (by
      rw [AddMonoidHom.mem_ker, smul_sub, ← mulVec_smul, ← mulVec_smul, one_mulVec, map_sub, ← mulVec_mulVec, ← h, ← h',
        sub_self])
    have : Uncountable ℂ := Complex.ofReal_injective.uncountable
    exact not_injective_uncountable_countable m fun c c' e =>
      smul_left_injective ℂ (sub_ne_zero.2 n) ((hm c).trans (by rw [e]; exact (hm c').symm))
  have e2 : T' * T = 1 := mul_eq_one_comm.1 e1
  refine ⟨?_, fun z => ?_, by rw [Matrix.mul_assoc, b3, Matrix.mul_smul]⟩
  · simp only [← mulVec_mulVec]
    exact (Function.bijective_iff_has_inverse.2 ⟨T.mulVec, fun w => by rw [mulVec_mulVec, e1, one_mulVec],
      fun w => by rw [mulVec_mulVec, e2, one_mulVec]⟩ : Function.Bijective T'.mulVec).comp b1
  · rw [AddMonoidHom.mem_ker, h, ← AddMonoidHom.mem_ker, b2]
    refine exists_congr fun m => ⟨fun e => ?_, fun e => ?_⟩
    · rw [← mulVec_mulVec, ← e, mulVec_mulVec, e2, one_mulVec]
    · rw [e, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul]

theorem pair {r : Matrix κ κ ProfiniteIntegerRing} {c : ProfiniteIntegerRing} {E : Matrix κ κ ℤ} (h : rᵀ * zc ProfiniteIntegerRing E * r = c • zc ProfiniteIntegerRing E) (n : ℕ+)
    {m q : Fin 2 → κ → ℤ} (k : ∀ l, rd n r *ᵥ (fun i => (m l i : ZMod n)) = fun i => (q l i : ZMod n)) :
    ((q 0 ⬝ᵥ E *ᵥ q 1 : ℤ) : ZMod n) = c.1 n * (m 0 ⬝ᵥ E *ᵥ m 1 : ℤ) := by
  let v : ProfiniteIntegerRing →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegerRing.subtype
  have a : (zc ProfiniteIntegerRing E).map v = zc (ZMod n) E := Matrix.ext fun i l => map_intCast v (E i l)
  have b : (rd n r)ᵀ * zc (ZMod n) E * rd n r = c.1 n • zc (ZMod n) E := by
    have := congrArg (fun X : Matrix κ κ ProfiniteIntegerRing => X.map v) h
    beta_reduce at this
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_smul' v c _ (map_mul v), a] at this
    exact this
  have d : ∀ x y : κ → ℤ, ((x ⬝ᵥ E *ᵥ y : ℤ) : ZMod n) =
      (fun i => (x i : ZMod n)) ⬝ᵥ zc (ZMod n) E *ᵥ fun i => (y i : ZMod n) := fun x y => by
    simp [dotProduct, mulVec]
  rw [d, d, ← k, ← k, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, b, smul_mulVec,
    dotProduct_smul, smul_eq_mul]

theorem root {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (e : F →+* ℂ) (s : F → F) (τ : ℂ → ℂ)
    (h : ∀ x, e (s x) = τ (e x)) (n : ℕ+) (c : ZMod n) (k : ∀ ζ : F, ζ ^ (n : ℕ) = 1 → s ζ = ζ ^ c.val) {a b : ℤ}
    (r : (b : ZMod n) = c * a) : τ (Complex.exp (2 * Real.pi * Complex.I * (a / (n : ℕ)))) =
      Complex.exp (2 * Real.pi * Complex.I * (b / (n : ℕ))) := by
  have n0 : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.ne_zero
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F n
  obtain ⟨i, -, hi⟩ := (hξ.map_of_injective e.injective).eq_pow_of_pow_eq_one
    (ξ := Complex.exp (2 * Real.pi * Complex.I * (a / (n : ℕ)))) (by
      rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I a]
      congr 1
      field_simp)
  obtain ⟨w, hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b (c.val * a) n).1 (by
    rw [r, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val])
  have t : τ (e ξ ^ i) = (e ξ ^ i) ^ c.val := by
    rw [← map_pow, ← h, k _ (by rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]), map_pow]
  rw [hi] at t
  rw [t, ← Complex.exp_nat_mul]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨w, ?_⟩
  have : (c.val : ℂ) * a - b = (n : ℕ) * w := by exact_mod_cast hw
  field_simp
  linear_combination this

end AbelianUniformBounds.P.InvariantFormPairing
