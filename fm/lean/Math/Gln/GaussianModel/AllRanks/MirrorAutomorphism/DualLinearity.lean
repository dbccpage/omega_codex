import Gln.GaussianModel.AllRanks.MirrorAutomorphism.SplitPrimeResidues
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.IntegralActionsConjugate
import Mathlib.RingTheory.Unramified.Field

namespace Grand.Mirror.Lifting
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Far 𝔸 Matrix NumberField
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} {p : Nat.Primes} {α π : Fin n → ℤ}

theorem map_dilation {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (d : α ⬝ᵥ π = 1) (u) : (dilation d u).map f = dilation d (f u) := by
  ext i j; simp [dilation_apply, one_apply, vecMulVec_apply]

theorem exists_conj (d : α ⬝ᵥ π = 1) {M : Matrix (Fin n) (Fin n) ℤ} {a : ℤ} (h : ∀ i, ((a * α i : ℤ) : ZMod p) = (α ᵥ* M) i) :
    ∃ Y, dilation d (p : ℤ) * Y = M * dilation d (p : ℤ) ∧ ∀ i, ((Y *ᵥ π) i : ZMod p) = a * π i := by
  choose b e using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (h i)
  replace e : α ᵥ* M = (p : ℤ) • b + a • α := funext fun i => eq_add_of_sub_eq (e i)
  have col : dilation d (p : ℤ) *ᵥ π = (p : ℤ) • π := by simp only [dilation_mulVec, Int.cast_id, d]; module
  have row : α ᵥ* dilation d (p : ℤ) = (p : ℤ) • α := by
    simp only [dilation_apply, Int.cast_id, vecMul_add, vecMul_one, vecMul_smul, vecMul_vecMulVec, d]; module
  refine ⟨M * dilation d (p : ℤ) + (1 - p : ℤ) • vecMulVec π (b ᵥ* dilation d (p : ℤ) + a • α), ?_, fun i => ?_⟩
  · rw [mul_add, mul_smul_comm, mul_vecMulVec, col]
    nth_rw 1 [dilation_apply]
    simp only [add_mul, one_mul, smul_mul_assoc, vecMulVec_mul, Int.cast_id, ← vecMul_vecMul, e, add_vecMul, smul_vecMul, row, vecMulVec_add, vecMulVec_smul, smul_vecMulVec]
    module
  · simp only [add_mulVec, ← mulVec_mulVec, col, mulVec_smul, smul_mulVec, vecMulVec_mulVec, add_dotProduct, ← dotProduct_mulVec, dotProduct_smul, smul_dotProduct, d]
    simp [mul_comm]

variable [HasField n]

variable (n) in
theorem exists_projector : ∃ (I : Type) (_ : Fintype I) (u v : I → Fld n), ∑ i, u i * v i = 1 ∧ ∀ (f : Fld n →ₗ[ℚ] Qbar) c,
    ∑ i, embeddingInAlgebraicClosure₂ n (u i) * f (v i * c) = embeddingInAlgebraicClosure₂ n c * ∑ i, embeddingInAlgebraicClosure₂ n (u i) * f (v i) := by
  obtain ⟨t, h, one⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.1 (.of_isSeparable ℚ (Fld n))
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  rw [← sum_coe_sort] at h one
  refine ⟨S, inferInstance, (·.1.1), (·.1.2), by simpa using one, fun f c => ?_⟩
  have := congrArg (LinearMap.mul' ℚ Qbar ∘ₗ TensorProduct.map (embeddingInAlgebraicClosure₂ n).toRatAlgHom.toLinearMap f) (sub_eq_zero.1 ((sub_mul ..).symm.trans (h c)))
  simpa [mul_sum, mul_comm _ c, mul_assoc] using this

theorem eventually_lift_direction : ∀ᶠ p in largeSplit n, ∀ (𝕜 : Residue W p) (g) (π : Fin n → ℤ),
    (∀ c : Fld n, IsIntegral ℤ c → ∀ i, 𝕜.Has (((π · : _ → Qbar) ᵥ* (multAt g ((latticeDenominator n : Fld n) * c)).map ((↑) : ℚ → Qbar)) i - embeddingInAlgebraicClosure₂ n ((latticeDenominator n : Fld n) * c) * (π i : Qbar)) 0) →
      ∃ β ∈ linearAt g, ∀ i, 𝕜.Has (β i) (π i) := by
  obtain ⟨I, _, u, v, one, lin⟩ := exists_projector n
  choose N z int using fun k => (divisible_ne_zero.and (eventually_isIntegral (v k))).exists
  filter_upwards [eventually_all.2 fun k => eventually_exists_has W (u k / (latticeDenominator n * N k) : Fld n)] with p has 𝕜 g π h
  let f : Fld n →+ Fin n → Qbar := .mk' (fun c => (π · : _ → Qbar) ᵥ* (multAt g c).map (↑)) fun a b => by rw [map_add, Matrix.map_add _ Rat.cast_add, vecMul_add]
  have mul a c : f a ᵥ* (multAt g c).map (↑) = f (a * c) := by simp only [f, AddMonoidHom.mk'_apply, map_mul, map_cast_mul, vecMul_vecMul]
  replace h k i : 𝕜.Has (f (latticeDenominator n * (N k * v k)) i - _) 0 := h _ (int k) i
  clear_value f
  refine ⟨∑ k, embeddingInAlgebraicClosure₂ n (u k) • f (v k), mem_linearAt.2 fun c => funext fun i => ?_, fun i => ?_⟩
  · simpa [sum_vecMul, smul_vecMul, mul] using lin (.proj i ∘ₗ f.toRatLinearMap) c
  have small k : 𝕜.Has (embeddingInAlgebraicClosure₂ n (u k) * f (v k) i - embeddingInAlgebraicClosure₂ n (u k * v k) * π i) 0 := (has k 𝕜).elim fun j m => by
    convert has_mul m (h k i) using 1
    swap; · simp
    have ⟨_, _⟩ := And.intro (Nat.cast_ne_zero (R := Qbar).2 (z k)) (Nat.cast_ne_zero (R := Qbar).2 (latticeDenominator_ne_zero n))
    rw [← nsmul_eq_mul (latticeDenominator n) (_ * _), ← nsmul_eq_mul (N k), map_nsmul, map_nsmul]; simp; field_simp
  have := has_add (has_sum (S := univ) small) (𝕜.has_int (π i))
  rw [sum_sub_distrib, ← sum_mul, ← map_sum, one] at this
  simpa using this

theorem exists_int_multAt {g : GL (Fin n) 𝔸} (s : IsStable g) (i : finiteGL g ∈ integralGL _) {a : Fld n} (int : IsIntegral ℤ a) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, multAt g (latticeDenominator n * a) = M.map (↑) := by
  have e := (Units.eq_inv_mul_iff_mul_eq (finiteGL g)).2 (s.map_mul_multAt (RingHom.snd ℝ 𝔸f) (latticeDenominator n * a))
  have z := mem_integralGL.1 i
  have (i j : Fin n) : (multAt g (latticeDenominator n * a)).map (algebraMap ℚ 𝔸f) i j ∈ Zhat := by
    simp only [e, mul_apply]
    refine sum_mem fun r _ => mul_mem (z.2 i r) (sum_mem fun s _ => mul_mem ?_ (z.1 s j))
    rw [multIn_apply, ← nsmul_eq_mul, map_nsmul, Matrix.smul_apply, nsmul_eq_mul]; exact algebraMap_mem_Zhat.2 (latticeDenominator_mult int r s)
  choose M e using fun i j => algebraMap_mem_Zhat.1 (this i j)
  exact ⟨.of M, Matrix.ext fun i j => (e i j).symm⟩

theorem eventually_lifts : ∀ᶠ p in largeSplit n, ∀ (𝕜 : Residue W p) (c : Crossing n p) x, 𝕜.Lifts c.g c.α x → ∃ y, 𝕜.Lifts (twist n * c.h) c.π y := by
  filter_upwards [eventually_lift_direction W, eventually_splits, largeSplit_le (eventually_unit (Nat.cast_ne_zero.2 (latticeDenominator_ne_zero n)))] with p lift split unit 𝕜 c x l
  have p0 : ((p : ℕ) : ℚ) ≠ 0 := mod_cast p.2.ne_zero
  let E : GL (Fin n) ℚ := Units.map (dilation c.dot) (.mk0 _ p0)
  obtain ⟨stable, dual⟩ := stable_dual (l.linear.stable.mul_rat E)
  have same : forgetGL p (dualGL c.h) = forgetGL p (x.g * ratGL E) := by
    rw [map_mul, ← l.agree.eq, c.g_eq, map_mul, mul_assoc, left_eq_mul]
    refine Units.ext (?_ : (dilation c.dot (pole p).1).map (forget p) * ((dilation c.dot ((p : ℕ) : ℚ)).map (algebraMap ℚ 𝔸)).map (forget p) = 1)
    rw [map_dilation, map_dilation, map_dilation, forget_pole, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ p0]; simp only [_root_.map_one]
  have key {a : Fld n} (int : IsIntegral ℤ a) : ∃ (Y : Matrix (Fin n) (Fin n) ℤ) (j : ZMod p), multAt (twist n * dualGL (x.g * ratGL E)) (latticeDenominator n * a) = (Y.map (↑))ᵀ ∧
      𝕜.Has (embeddingInAlgebraicClosure₂ n (latticeDenominator n * a)) j ∧ ∀ i, ((Y *ᵥ c.π) i : ZMod p) = j * c.π i := by
    obtain ⟨j, has⟩ := exists_has 𝕜 split ((isIntegral_natCast (latticeDenominator n)).mul int)
    obtain ⟨M, e⟩ := exists_int_multAt l.linear.stable l.agree.2 int
    obtain ⟨Y, conj, h⟩ := exists_conj (p := p) c.dot (M := M) (a := j) fun i => by
      have := congrFun (mem_linearAt.1 l.linear.mem (latticeDenominator n * a)) i
      simp only [e, vecMul, dotProduct, map_apply, Rat.cast_intCast, Pi.smul_apply, smul_eq_mul] at this
      simpa [vecMul, dotProduct] using has_unique (has_mul has (l.has i)) (this ▸ has_sum fun k => has_mul (l.has k) (𝕜.has_int (M k i)))
    refine ⟨Y, j, (dual _).trans (congrArg _ ?_), has, h⟩
    have := congr(($conj).map (Int.castRingHom ℚ))
    rw [Matrix.map_mul, Matrix.map_mul, map_dilation] at this
    rw [l.linear.stable.multAt_mul_rat, mul_assoc, Units.inv_mul_eq_iff_eq_mul, e]; exact this.symm
  obtain ⟨g, agree, s, e⟩ := exists_stable (g := twist n * c.h) (mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 unit) c.twisted.integral_h stable
    (by rw [map_mul, map_mul _ (twist n)]; exact congrArg _ (Units.ext (Matrix.ext fun i j => congr($(same)⁻¹.1 j i)))) fun int i j => by
      obtain ⟨Y, -, e, -⟩ := key int
      rw [← nsmul_eq_mul, map_nsmul] at e
      exact ⟨Y j i, congr($e i j).symm.trans (nsmul_eq_mul ..)⟩
  obtain ⟨β, mem, has⟩ := lift 𝕜 g c.π fun a int i => by
    obtain ⟨Y, j, k, has, h⟩ := key int
    rw [e, k]
    convert has_sub (𝕜.has_int ((Y *ᵥ c.π) i)) (has_mul has (𝕜.has_int (c.π i))) using 2
    exacts [by simp [vecMul, mulVec, dotProduct, mul_comm], (sub_eq_zero.2 (h i)).symm]
  exact ⟨⟨g, β⟩, ⟨s, mem⟩, agree, has⟩

end Grand.Mirror.Lifting
