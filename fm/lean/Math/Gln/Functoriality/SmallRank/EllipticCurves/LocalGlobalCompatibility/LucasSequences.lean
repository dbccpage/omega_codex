import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Mathlib.FieldTheory.KummerExtension
section
open Polynomial
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
section mat
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

theorem sq_zero_of_tr {M : Matrix (Fin 2) (Fin 2) R} (h1 : M.trace = 0) (h2 : (M * M).trace = 0) : M * M = 0 := by
  have t1 : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace_fin_two] using h1
  have t2 : (M 0 0 * M 0 0 + M 0 1 * M 1 0) + (M 1 0 * M 0 1 + M 1 1 * M 1 1) = 0 := by
    simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using h2
  have hd : 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by
    linear_combination (M 0 0 + M 1 1) * t1 - t2
  have d : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 :=
    (mul_eq_zero.1 hd).resolve_left two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination M 0 0 * t1 - d
  · linear_combination M 0 1 * t1
  · linear_combination M 1 0 * t1
  · linear_combination M 1 1 * t1 - d

theorem fin_triv (H : Subgroup (GL (Fin 2) R)) (hf : (H : Set (GL (Fin 2) R)).Finite) (Φ : GL (Fin 2) R)
    (nm : ∀ h ∈ H, Φ * h * Φ⁻¹ ∈ H ∧ Φ⁻¹ * h * Φ ∈ H)
    (t1 : ∀ h ∈ H, (Φ * h).val.trace = Φ.val.trace) (t2 : ∀ h ∈ H, (Φ * Φ * h).val.trace = (Φ * Φ).val.trace) :
    ∀ h ∈ H, h = 1 := by
  classical
  have : Finite H := hf
  have := Fintype.ofFinite H
  set E : Matrix (Fin 2) (Fin 2) R := ∑ h : H, (h : GL (Fin 2) R).val with hE
  set n : R := (Fintype.card H : R) with hn
  have n0 : n ≠ 0 := by rw [hn]; exact_mod_cast Fintype.card_ne_zero
  have left : ∀ h : H, (h : GL (Fin 2) R).val * E = E := fun h => by
    rw [hE, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun x => by simp
  have EE : E * E = n • E := by
    conv_lhs => rw [hE, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun x _ => left x]
    simp [hn, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  let cj : H ≃ H :=
    { toFun := fun h => ⟨Φ * h * Φ⁻¹, (nm h h.2).1⟩
      invFun := fun h => ⟨Φ⁻¹ * h * Φ, (nm h h.2).2⟩
      left_inv := fun h => Subtype.ext (by simp [mul_assoc])
      right_inv := fun h => Subtype.ext (by simp [mul_assoc]) }
  have comm : Φ.val * E = E * Φ.val := by
    have : Φ.val * E * (Φ⁻¹).val = E := by
      rw [hE, Finset.mul_sum, Finset.sum_mul]
      exact Fintype.sum_equiv cj _ _ fun x => by simp [cj, mul_assoc]
    calc Φ.val * E = Φ.val * E * ((Φ⁻¹).val * Φ.val) := by
          rw [← Units.val_mul]; simp
      _ = E * Φ.val := by rw [← mul_assoc, this]
  have tE1 : (Φ.val * E).trace = n * Φ.val.trace := by
    have : ∀ x : H, (Φ.val * (x : GL (Fin 2) R).val).trace = Φ.val.trace := fun x => by
      simpa using t1 x x.2
    rw [hE, Finset.mul_sum, Matrix.trace_sum]
    simp_rw [this]
    simp [hn, Finset.card_univ]
  have tE2 : ((Φ * Φ).val * E).trace = n * (Φ * Φ).val.trace := by
    have : ∀ x : H, ((Φ * Φ).val * (x : GL (Fin 2) R).val).trace = (Φ * Φ).val.trace := fun x => by
      simpa using t2 x x.2
    rw [hE, Finset.mul_sum, Matrix.trace_sum]
    simp_rw [this]
    simp [hn, Finset.card_univ]
  set D : Matrix (Fin 2) (Fin 2) R := n • 1 - E with hD
  have DD : D * D = n • D := by
    rw [hD, sub_mul, mul_sub, mul_sub, EE, smul_sub]
    simp [smul_smul]
  have cD : Φ.val * D = D * Φ.val := by
    rw [hD, mul_sub, sub_mul, comm]; simp
  have M2 : (Φ.val * D) * (Φ.val * D) = n • ((Φ * Φ).val * D) := by
    rw [Units.val_mul, mul_assoc, ← mul_assoc D, ← cD, mul_assoc Φ.val D, DD]
    simp [mul_assoc]
  have z : (Φ.val * D) * (Φ.val * D) = 0 := sq_zero_of_tr (by
      rw [hD, mul_sub, Matrix.trace_sub, tE1]; simp) (by
      rw [M2, hD, Matrix.trace_smul, mul_sub, Matrix.trace_sub, tE2]; simp)
  have D0 : D = 0 := by
    rw [M2] at z
    have z' : (Φ * Φ).val * D = 0 := (smul_eq_zero.1 z).resolve_left n0
    calc D = ((Φ * Φ)⁻¹ * (Φ * Φ)).val * D := by simp
      _ = 0 := by rw [Units.val_mul, mul_assoc, z', mul_zero]
  have En : E = n • 1 := (sub_eq_zero.1 D0).symm
  intro h hh
  have := left ⟨h, hh⟩
  rw [En] at this
  simp only [Matrix.mul_smul, mul_one] at this
  exact Units.ext (smul_right_injective _ n0 this)
end mat
def lu (a q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | n + 2 => a * lu a q (n + 1) - q * lu a q n

theorem pow_add_pow_eq_lucas {R : Type*} [CommRing R] {A B : R} {a q : ℤ} (h1 : A + B = a) (h2 : A * B = q) (n : ℕ) :
    A ^ n + B ^ n = lu a q n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lu]
  | one => simpa [lu] using h1
  | more n i1 i2 =>
    simp only [lu, Int.cast_sub, Int.cast_mul, ← i1, ← i2, ← h1, ← h2]
    ring

theorem trace_pow_eq_lucas {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) {a q : ℤ} (h1 : M.trace = a) (h2 : M.det = q)
    (n : ℕ) : (M ^ n).trace = lu a q n := by
  have ch : M * M = (a : R) • M - (q : R) • 1 := by
    rw [← h1, ← h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  induction n using Nat.twoStepInduction with
  | zero => simp [lu, Matrix.trace_one]
  | one => simpa [lu] using h1
  | more n i1 i2 =>
    have : M ^ (n + 2) = (a : R) • M ^ (n + 1) - (q : R) • M ^ n := by
      rw [pow_add, pow_two, ch, mul_sub, pow_succ]
      simp
    rw [this, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, i2, i1]
    simp [lu]

def rt (c : ℂ) : Multiset ℂ := (X ^ 2 - C c * X + 1 : ℂ[X]).roots

theorem roots_eq_pair {α β c : ℂ} (h1 : α + β = c) (h2 : α * β = 1) : rt c = {α, β} := by
  have : (X ^ 2 - C c * X + 1 : ℂ[X]) = (X - C α) * (X - C β) := by
    rw [← h1, ← C_1, ← h2]
    simp only [C_add, C_mul]
    ring
  rw [rt, this]
  have := roots_multiset_prod_X_sub_C ({α, β} : Multiset ℂ)
  simpa using this

theorem exists_roots_eq_pair (c : ℂ) : ∃ α β, α + β = c ∧ α * β = 1 ∧ rt c = {α, β} := by
  have hd : (X ^ 2 - C c * X + 1 : ℂ[X]).degree ≠ 0 := by
    have h2 : (X ^ 2 - C c * X + 1 : ℂ[X]).natDegree = 2 := by compute_degree!
    intro h
    have := natDegree_eq_zero_iff_degree_le_zero.2 h.le
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hd
  simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hα
  have a0 : α ≠ 0 := fun e => by simp [e] at hα
  refine ⟨α, α⁻¹, ?_, mul_inv_cancel₀ a0, roots_eq_pair ?_ (mul_inv_cancel₀ a0)⟩ <;>
  · field_simp
    linear_combination hα
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.TwoPowerRootsOfUnity

def IsTwoPowerRootOfUnity (x : Qb) : Prop := ∃ n : ℕ, x ^ 2 ^ n = 1

lemma IsTwoPowerRootOfUnity.inv {x : Qb} (h : IsTwoPowerRootOfUnity x) : IsTwoPowerRootOfUnity x⁻¹ := by
  obtain ⟨n, e⟩ := h; exact ⟨n, by rw [inv_pow, e, inv_one]⟩

lemma IsTwoPowerRootOfUnity.map {x : Qb} (h : IsTwoPowerRootOfUnity x) (g : G) : IsTwoPowerRootOfUnity (g x) := by
  obtain ⟨n, e⟩ := h; exact ⟨n, by rw [← map_pow, e, map_one]⟩

lemma eq_or_eq_neg_of_sq_eq₂ {x y : Qb} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := sq_eq_sq_iff_eq_or_eq_neg.1 h

lemma conj_ex : ∃ (ι : Qb →+* ℂ) (c : G), ∀ x, ι (c x) = conj (ι x) := by
  let ι : Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra Qb ℂ := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  refine ⟨ι.toRingHom, (Complex.conjAe.restrictScalars ℚ).restrictNormal Qb, fun x => ?_⟩
  exact AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) Qb x

lemma complexConj_rootOfUnity_eq_inv {ι : Qb →+* ℂ} {c : G} (h : ∀ x, ι (c x) = conj (ι x)) {x : Qb} (hx : IsTwoPowerRootOfUnity x) : c x = x⁻¹ := by
  obtain ⟨n, e⟩ := hx
  apply ι.injective
  have e1 : ι x ^ 2 ^ n = 1 := by rw [← map_pow, e, map_one]
  have e2 : ‖ι x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one e1 (by positivity)
  rw [h, map_inv₀, Complex.inv_eq_conj e2]

lemma pos_roots (ι : Qb →+* ℂ) (q : ℕ) (hq : 1 < q) : ∃ a : ℕ → Qb, a 0 = q ∧ (∀ n, a (n + 1) ^ 2 = a n) ∧
    ∀ n, ∃ r : ℝ, 0 < r ∧ ι (a n) = r := by
  let S := {x : Qb // ∃ r : ℝ, 0 < r ∧ ι x = r}
  have st : ∀ x : S, ∃ y : S, y.1 ^ 2 = x.1 := fun ⟨x, r, hr, e⟩ => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (n := 2) (by norm_num)
    have e1 : ι y ^ 2 = ((Real.sqrt r : ℝ) : ℂ) ^ 2 := by
      rw [← map_pow, hy, e, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
    have hs := Real.sqrt_pos.2 hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with e2 | e2
    · exact ⟨⟨y, _, hs, e2⟩, hy⟩
    · exact ⟨⟨-y, _, hs, by rw [map_neg, e2, neg_neg]⟩, by simpa using hy⟩
  choose f hf using st
  let s0 : S := ⟨q, (q : ℝ), by exact_mod_cast (by omega : 0 < q), by simp⟩
  let a : ℕ → S := fun n => Nat.rec s0 (fun _ x => f x) n
  exact ⟨fun n => (a n).1, rfl, fun n => hf (a n), fun n => (a n).2⟩

lemma neg_roots : ∃ z : ℕ → Qb, z 0 = -1 ∧ ∀ n, z (n + 1) ^ 2 = z n := by
  have st : ∀ x : Qb, ∃ y : Qb, y ^ 2 = x := fun x => IsAlgClosed.exists_pow_nat_eq x (by norm_num)
  choose f hf using st
  exact ⟨fun n => Nat.rec (-1) (fun _ x => f x) n, rfl, fun n => hf _⟩

lemma pow_tower {a : ℕ → Qb} (h : ∀ n, a (n + 1) ^ 2 = a n) (n : ℕ) : a n ^ 2 ^ n = a 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ 2 n, mul_comm, pow_mul, h, ih]

lemma not_all_z {z : ℕ → Qb} (h0 : z 0 = -1) (h : ∀ n, z (n + 1) ^ 2 = z n) (K : Fld) [FiniteDimensional ℚ K] :
    ∃ n, z n ∉ K := by
  by_contra! hc
  have hn := Nat.lt_two_pow_self (n := Module.finrank ℚ K)
  set n := Module.finrank ℚ K
  have e1 : z n ^ 2 ^ n = -1 := by rw [pow_tower h, h0]
  have ne : (-1 : Qb) ≠ 1 := by norm_num
  have ho : orderOf (z n) = 2 ^ (n + 1) := orderOf_eq_prime_pow (p := 2) (by rw [e1]; exact ne)
    (by rw [pow_succ, pow_mul, e1]; norm_num)
  have hp : IsPrimitiveRoot (z n) (2 ^ (n + 1)) := ho ▸ IsPrimitiveRoot.orderOf (z n)
  have hm := Polynomial.cyclotomic_eq_minpoly_rat hp (by positivity)
  have hd : (minpoly ℚ (z n)).natDegree ≤ n := by
    have e : minpoly ℚ (z n) = minpoly ℚ (⟨z n, hc n⟩ : K) :=
      minpoly.algebraMap_eq (algebraMap K Qb).injective ⟨z n, hc n⟩
    rw [e]; exact minpoly.natDegree_le (A := ℚ) (⟨z n, hc n⟩ : K)
  rw [← hm, Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow_succ Nat.prime_two] at hd
  simp at hd
  omega

lemma not_all_a {a : ℕ → Qb} {q : ℕ} (hq : 1 < q) (h0 : a 0 = q) (h : ∀ n, a (n + 1) ^ 2 = a n) (K : Fld)
    [FiniteDimensional ℚ K] : ∃ n, a n ∉ K := by
  by_contra! hc
  set D := Module.finrank ℚ K
  have hD : 0 < D := Module.finrank_pos
  have hn := Nat.lt_two_pow_self (n := q ^ D)
  set n := q ^ D
  let y : K := ⟨a n, hc n⟩
  have e1 : y ^ 2 ^ n = algebraMap ℚ K q := by
    apply Subtype.ext
    simp only [y]
    simpa [h0] using pow_tower h n
  have e2 : (Algebra.norm ℚ y) ^ 2 ^ n = (n : ℚ) := by
    rw [← map_pow, e1, Algebra.norm_algebraMap]
    simp [n, D]
  have hi : IsIntegral ℤ (Algebra.norm ℚ y) := by
    refine IsIntegral.of_pow (n := 2 ^ n) (by positivity) ?_
    have e0 : (n : ℚ) = algebraMap ℤ ℚ (n : ℤ) := by simp
    rw [e2, e0]; exact isIntegral_algebraMap
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e3 : t ^ 2 ^ n = (n : ℤ) := by
    have : ((t ^ 2 ^ n : ℤ) : ℚ) = ((n : ℤ) : ℚ) := by
      push_cast; rw [← e2, ← ht]; simp
    exact_mod_cast this
  have n1 : 1 < n := Nat.one_lt_pow hD.ne' hq
  have t2 : 2 ≤ |t| := by
    by_contra! c
    have : |t| = 0 ∨ |t| = 1 := by have := abs_nonneg t; omega
    have e4 : |t| ^ 2 ^ n = (n : ℤ) := by rw [← abs_pow, e3]; simp
    rcases this with c | c <;> rw [c] at e4
    · rw [zero_pow (by positivity)] at e4; omega
    · rw [one_pow] at e4; omega
  have e5 : (2 : ℤ) ^ 2 ^ n ≤ (n : ℤ) := by
    have := pow_le_pow_left₀ (by norm_num) t2 (2 ^ n)
    rwa [← abs_pow, e3, Nat.abs_cast] at this
  have e6 : (n : ℤ) < 2 ^ n := by exact_mod_cast hn
  have e7 : (2 : ℤ) ^ n ≤ 2 ^ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self (n := n)).le
  omega

end TotallyRealModularity.TwoPowerRootsOfUnity
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.TwoPowerRootsOfUnity

lemma inv_app (c : G) {x y : Qb} (h : c y = x) : c⁻¹ x = y := by
  rw [← h]; exact c.symm_apply_apply y

lemma conj_same {c : G} (hc : ∀ x, IsTwoPowerRootOfUnity x → c x = x⁻¹) (g : G) {x : Qb} (hx : IsTwoPowerRootOfUnity x) : (c * g * c⁻¹) x = g x := by
  have e1 : c⁻¹ x = x⁻¹ := inv_app c (by rw [hc _ hx.inv, inv_inv])
  change c (g (c⁻¹ x)) = g x
  rw [e1, map_inv₀, hc _ (hx.map g).inv, inv_inv]

lemma comm_fix {c : G} (hc : ∀ x, IsTwoPowerRootOfUnity x → c x = x⁻¹) (g : G) {x : Qb} (hx : IsTwoPowerRootOfUnity x) :
    (g * (c * g * c⁻¹)⁻¹) x = x := by
  set g' := c * g * c⁻¹
  have hy : IsTwoPowerRootOfUnity (g'⁻¹ x) := hx.map _
  change g (g'⁻¹ x) = x
  rw [← conj_same hc g hy]
  exact g'.apply_symm_apply x

lemma moved {c : G} (hc : ∀ x, IsTwoPowerRootOfUnity x → c x = x⁻¹) {a : ℕ → Qb} {q : ℕ} (hq : 1 < q) (h0 : a 0 = q)
    (h : ∀ n, a (n + 1) ^ 2 = a n) (ha : ∀ n, c (a n) = a n) {N : Fld} (hN : IsGaloisOverRat₂ N) {g : G} (hg : g ∈ Gal N) {n : ℕ}
    (hm : g (a n) ≠ a n) : ∃ u ∈ Gal N, (∀ x, IsTwoPowerRootOfUnity x → u x = x) ∧ u (a (n + 1)) ≠ a (n + 1) := by
  set A := a (n + 1) with hA
  have hA0 : A ≠ 0 := by
    intro e
    have := pow_tower h (n + 1)
    rw [← hA, e, zero_pow (by positivity), h0] at this
    have : (q : Qb) = 0 := this.symm
    have : q = 0 := by exact_mod_cast this
    omega
  set ρ := g A / A with hρ
  have e1 : g A = ρ * A := by rw [hρ, div_mul_cancel₀ _ hA0]
  have hrt : IsTwoPowerRootOfUnity ρ := ⟨n + 1, by
    have := pow_tower h (n + 1)
    rw [hρ, div_pow, ← map_pow, ← hA] at *
    rw [this, h0, map_natCast, div_self]
    exact_mod_cast (by omega : q ≠ 0)⟩
  have hρ2 : ρ ^ 2 ≠ 1 := by
    intro e
    apply hm
    rw [← h n, map_pow, ← hA, e1, mul_pow, e, one_mul]
  set g' := c * g * c⁻¹ with hg'
  have hcA : c⁻¹ A = A := inv_app c (ha (n + 1))
  have e2 : g' A = ρ⁻¹ * A := by
    change c (g (c⁻¹ A)) = _
    rw [hcA, e1, map_mul, hc _ hrt, ha]
  refine ⟨g * g'⁻¹, (Gal N).mul_mem hg ((Gal N).inv_mem (hN c g hg)), fun x hx => comm_fix hc g hx, fun e => hρ2 ?_⟩
  have e3 : (g * g'⁻¹) (g' A) = g A := by
    change g (g'⁻¹ (g' A)) = _
    rw [show g'⁻¹ (g' A) = A from g'.symm_apply_apply A]
  rw [e2, map_mul, comm_fix hc g hrt.inv, e, e1] at e3
  have hρ0 : ρ ≠ 0 := by
    intro e0; rw [e0] at e1; simp at e1; exact hA0 e1
  have e4 := mul_right_cancel₀ hA0 e3
  field_simp at e4
  rw [← e4]

lemma pow_fix {a : ℕ → Qb} {q : ℕ} (h0 : a 0 = q) (h : ∀ n, a (n + 1) ^ 2 = a n) (g : G) (n : ℕ) :
    ∃ s, (g ^ 2 ^ s) (a n) = a n := by
  induction n with
  | zero => exact ⟨0, by rw [h0]; simp⟩
  | succ n ih =>
    obtain ⟨s, e⟩ := ih
    refine ⟨s + 1, ?_⟩
    have e1 : ((g ^ 2 ^ s) (a (n + 1))) ^ 2 = a (n + 1) ^ 2 := by rw [← map_pow, h, e]
    have e2 : g ^ 2 ^ (s + 1) = (g ^ 2 ^ s) * (g ^ 2 ^ s) := by rw [pow_succ, pow_mul, sq]
    rw [e2]
    change (g ^ 2 ^ s) ((g ^ 2 ^ s) (a (n + 1))) = _
    rcases eq_or_eq_neg_of_sq_eq₂ e1 with e3 | e3 <;> rw [e3]
    · exact e3
    · rw [map_neg, e3, neg_neg]

lemma pow_fix' {g : G} {x : Qb} {s : ℕ} (e : (g ^ 2 ^ s) x = x) (t : ℕ) : (g ^ 2 ^ (s + t)) x = x := by
  induction t with
  | zero => simpa using e
  | succ t ih =>
    have e2 : g ^ 2 ^ (s + (t + 1)) = (g ^ 2 ^ (s + t)) * (g ^ 2 ^ (s + t)) := by
      rw [← add_assoc, pow_succ 2 (s + t), pow_mul, sq]
    rw [e2]
    change (g ^ 2 ^ (s + t)) ((g ^ 2 ^ (s + t)) x) = _
    rw [ih, ih]

lemma lev_step {z : ℕ → Qb} (h0 : z 0 = -1) (h : ∀ n, z (n + 1) ^ 2 = z n) {g : G} (hi : g (z 1) = z 1) {n : ℕ}
    (hl : g (z n) = -z n) : (g * g) (z (n + 1)) = -z (n + 1) := by
  have i2 : z 1 ^ 2 = -1 := by rw [h 0, h0]
  have e1 : (g (z (n + 1))) ^ 2 = (z 1 * z (n + 1)) ^ 2 := by
    rw [← map_pow, h, hl, mul_pow, i2, h]; ring
  change g (g (z (n + 1))) = _
  rcases eq_or_eq_neg_of_sq_eq₂ e1 with e | e <;> rw [e] <;> simp only [map_mul, map_neg, hi, e] <;>
    linear_combination z (n + 1) * i2

lemma lev_pow {z : ℕ → Qb} (h0 : z 0 = -1) (h : ∀ n, z (n + 1) ^ 2 = z n) {g : G} (hi : g (z 1) = z 1) {n : ℕ}
    (hl : g (z n) = -z n) (s : ℕ) : (g ^ 2 ^ s) (z 1) = z 1 ∧ (g ^ 2 ^ s) (z (n + s)) = -z (n + s) := by
  induction s with
  | zero => simpa using ⟨hi, hl⟩
  | succ s ih =>
    have e2 : g ^ 2 ^ (s + 1) = (g ^ 2 ^ s) * (g ^ 2 ^ s) := by rw [pow_succ, pow_mul, sq]
    rw [e2]
    exact ⟨by change (g ^ 2 ^ s) ((g ^ 2 ^ s) (z 1)) = _; rw [ih.1, ih.1], lev_step h0 h ih.1 ih.2⟩

lemma half_pow {a : ℕ → Qb} {u : G} (h : ∀ n, a (n + 1) ^ 2 = a n) (hu : ∀ x, IsTwoPowerRootOfUnity x → u x = x) {W : ℕ}
    (h0 : ∀ n, a n ≠ 0) (hl : u (a (W + 1)) = -a (W + 1)) (i : ℕ) :
    (u ^ 2 ^ i) (a (W + 1 + i)) = -a (W + 1 + i) := by
  have hp : ∀ k (x : Qb), IsTwoPowerRootOfUnity x → (u ^ k) x = x := by
    intro k x hx
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; change (u ^ k) (u x) = x; rw [hu x hx, ih]
  induction i with
  | zero => simpa using hl
  | succ i ih =>
    set A := a (W + 1 + (i + 1)) with hA
    have e0 : A ^ 2 = a (W + 1 + i) := h _
    have hA0 : A ≠ 0 := h0 _
    set v := u ^ 2 ^ i with hv
    set τ := v A / A with hτ
    have e1 : v A = τ * A := by rw [hτ, div_mul_cancel₀ _ hA0]
    have e2 : τ ^ 2 = -1 := by
      have : (v A) ^ 2 = -A ^ 2 := by rw [← map_pow, e0, ih]
      rw [e1, mul_pow] at this
      exact mul_right_cancel₀ (pow_ne_zero 2 hA0) (by rw [this]; ring)
    have hr : IsTwoPowerRootOfUnity τ := ⟨2, by rw [show 2 ^ 2 = 2 * 2 by norm_num, pow_mul, e2]; norm_num⟩
    have e3 : u ^ 2 ^ (i + 1) = v * v := by rw [pow_succ, pow_mul, sq]
    rw [e3]
    change v (v A) = _
    rw [e1, map_mul, hp _ _ hr, e1]
    linear_combination A * e2

lemma correct {a : ℕ → Qb} {u σ : G} {N : Fld} (h : ∀ n, a (n + 1) ^ 2 = a n) (h0 : ∀ n, a n ≠ 0)
    (hu : ∀ x, IsTwoPowerRootOfUnity x → u x = x) (huN : u ∈ Gal N) {W : ℕ} (hl : u (a (W + 1)) = -a (W + 1)) (hσ : σ ∈ Gal N)
    (hf : σ (a W) = a W) (i : ℕ) :
    ∃ τ ∈ Gal N, (∀ x, IsTwoPowerRootOfUnity x → τ x = σ x) ∧ τ (a (W + i)) = a (W + i) := by
  have hp : ∀ k (x : Qb), IsTwoPowerRootOfUnity x → (u ^ k) x = x := by
    intro k x hx
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; change (u ^ k) (u x) = x; rw [hu x hx, ih]
  induction i with
  | zero => exact ⟨σ, hσ, fun _ _ => rfl, hf⟩
  | succ i ih =>
    obtain ⟨τ, hτ, e1, e2⟩ := ih
    have e3 : (τ (a (W + 1 + i))) ^ 2 = a (W + 1 + i) ^ 2 := by
      rw [← map_pow, show W + 1 + i = W + i + 1 by omega, h, e2]
    have e4 : W + (i + 1) = W + 1 + i := by omega
    rw [e4]
    rcases eq_or_eq_neg_of_sq_eq₂ e3 with e | e
    · exact ⟨τ, hτ, e1, e⟩
    · refine ⟨u ^ 2 ^ i * τ, (Gal N).mul_mem ((Gal N).pow_mem huN _) hτ, fun x hx => ?_, ?_⟩
      · change (u ^ 2 ^ i) (τ x) = _
        rw [e1 x hx, hp _ _ (hx.map σ)]
      · change (u ^ 2 ^ i) (τ (a (W + 1 + i))) = _
        rw [e, map_neg, half_pow h hu h0 hl i, neg_neg]

theorem core (q : ℕ) (hq : 1 < q) (N : Fld) (fN : FiniteDimensional ℚ N) :
    ∃ (b : ℕ) (z a : Qb) (σ : G), σ ∈ Gal N ∧ z ^ 2 ^ b = -1 ∧ a ^ 2 ^ b = q ∧ σ z = -z ∧ σ a = a := by
  obtain ⟨ι, c, hι⟩ := conj_ex
  obtain ⟨a, a0, ha, hr⟩ := pos_roots ι q hq
  obtain ⟨z, z0, hz⟩ := neg_roots
  have hc : ∀ x, IsTwoPowerRootOfUnity x → c x = x⁻¹ := fun x hx => complexConj_rootOfUnity_eq_inv hι hx
  have hca : ∀ n, c (a n) = a n := fun n => by
    obtain ⟨r, -, e⟩ := hr n
    apply ι.injective
    rw [hι, e, Complex.conj_ofReal]
  have hne : ∀ n, a n ≠ 0 := fun n e => by
    obtain ⟨r, h1, e1⟩ := hr n
    rw [e, map_zero] at e1
    have : r = 0 := by exact_mod_cast e1.symm
    exact h1.ne' this
  have fA : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z 1}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (z 1))
  obtain ⟨M, fM, hNM, hM⟩ := exists_normal (N ⊔ IntermediateField.adjoin ℚ {z 1})
  have hMN : N ≤ M := le_sup_left.trans hNM
  have hiM : z 1 ∈ M := hNM (le_sup_right (a := N) (IntermediateField.mem_adjoin_simple_self ℚ (z 1)))
  have hMG : Gal M ≤ Gal N := Gal_anti hMN
  have hex := not_all_z z0 hz M
  set k := Nat.find hex
  have hk : z k ∉ M := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra hc2
    have : k = 0 ∨ k = 1 := by omega
    rcases this with e | e <;> rw [e] at hk
    · exact hk (by rw [z0]; exact M.neg_mem M.one_mem)
    · exact hk hiM
  have hk1 : z (k - 1) ∈ M := not_not.1 (Nat.find_min hex (by omega))
  obtain ⟨g₀, hg₀, hgm⟩ : ∃ g ∈ Gal M, g (z k) ≠ z k := by
    by_contra! c2; exact hk (mem_of_fixed c2)
  have hl₀ : g₀ (z k) = -z k := by
    have e : (g₀ (z k)) ^ 2 = z k ^ 2 := by
      have e1 := hz (k - 1)
      rw [show k - 1 + 1 = k by omega] at e1
      rw [← map_pow, e1, mem_Gal.1 hg₀ _ hk1]
    exact (eq_or_eq_neg_of_sq_eq₂ e).resolve_left hgm
  have hi₀ : g₀ (z 1) = z 1 := mem_Gal.1 hg₀ _ hiM
  obtain ⟨n, hn⟩ := not_all_a hq a0 ha M
  obtain ⟨g₁, hg₁, hgn⟩ : ∃ g ∈ Gal M, g (a n) ≠ a n := by
    by_contra! c2; exact hn (mem_of_fixed c2)
  obtain ⟨u, huM, hu, hum⟩ := moved hc hq a0 ha hca hM hg₁ hgn
  have hex2 : ∃ n, u (a n) ≠ a n := ⟨_, hum⟩
  set E := Nat.find hex2
  have hE : u (a E) ≠ a E := Nat.find_spec hex2
  have hE0 : E ≠ 0 := fun e => hE (by rw [e, a0]; simp)
  obtain ⟨W, hW⟩ : ∃ W, E = W + 1 := ⟨E - 1, by omega⟩
  have hfW : u (a W) = a W := not_not.1 (Nat.find_min hex2 (by omega))
  have hl : u (a (W + 1)) = -a (W + 1) := by
    rw [hW] at hE
    have e : (u (a (W + 1))) ^ 2 = a (W + 1) ^ 2 := by rw [← map_pow, ha, hfW]
    exact (eq_or_eq_neg_of_sq_eq₂ e).resolve_left hE
  obtain ⟨s, hs⟩ := pow_fix a0 ha g₀ W
  have h2 := lev_pow z0 hz hi₀ hl₀ (s + W)
  have h3 := pow_fix' hs W
  obtain ⟨τ, hτ, t1, t2⟩ := correct (σ := g₀ ^ 2 ^ (s + W)) ha hne hu (hMG huM) hl
    (hMG ((Gal M).pow_mem hg₀ _)) h3 (k + (s + W) - W)
  have hb : W + (k + (s + W) - W) = k + (s + W) := by omega
  rw [hb] at t2
  have hzr : IsTwoPowerRootOfUnity (z (k + (s + W))) := ⟨k + (s + W) + 1, by
    rw [pow_succ, pow_mul, pow_tower hz, z0]; norm_num⟩
  refine ⟨k + (s + W), z (k + (s + W)), a (k + (s + W)), τ, hτ, by rw [pow_tower hz, z0], by rw [pow_tower ha, a0],
    by rw [t1 _ hzr]; exact h2.2, t2⟩

end TotallyRealModularity.TwoPowerRootsOfUnity
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.TwoPowerRootsOfUnity

lemma odd_of_frob {q b l : ℕ} {z a : Qb} {σ φ : G} {N' : Fld} {P : Ideal Zb} (hb1 : z ^ 2 ^ b = -1) (hb2 : a ^ 2 ^ b = q)
    (hs1 : σ z = -z) (hs2 : σ a = a) (hz : z ∈ N') (ha : a ∈ N') (hl : l.Prime) (hd : ¬ l ∣ 2 * q) (hP : P.IsMaximal)
    (hlP : (l : Zb) ∈ P) (hF : IsFrob ⊥ P φ) (hφ : σ⁻¹ * φ ∈ Gal N') : Odd (orderOf (q : ZMod (l ^ 2))) := by
  have fix : ∀ x ∈ N', φ x = σ x := fun x hx => by
    have e : σ⁻¹ (φ x) = x := mem_Gal.1 hφ x hx
    have : σ (σ⁻¹ (φ x)) = φ x := σ.apply_symm_apply _
    rw [← this, e]
  have hl2 : ¬ l ∣ 2 := fun h => hd (h.mul_right q)
  have hlq : ¬ l ∣ q := fun h => hd (h.mul_left 2)
  have iz : IsIntegral ℤ z := by
    refine IsIntegral.of_pow (n := 2 ^ b) (by positivity) ?_
    rw [hb1]; exact isIntegral_one.neg
  have ia : IsIntegral ℤ a := by
    refine IsIntegral.of_pow (n := 2 ^ b) (by positivity) ?_
    rw [hb2]; exact isIntegral_algebraMap (R := ℤ) (A := Qb) (x := (q : ℤ)) |> fun h => by simpa using h
  let Z : Zb := ⟨z, iz⟩
  let A : Zb := ⟨a, ia⟩
  have cardl := card_bot hl hP hlP
  have f1 := hF.2 Z
  have f2 := hF.2 A
  rw [cardl] at f1 f2
  have eZ : φ • Z = -Z := NumberField.RingOfIntegers.ext (by
    change φ z = -z
    rw [fix z hz, hs1])
  have eA : φ • A = A := NumberField.RingOfIntegers.ext (by
    change φ a = a
    rw [fix a ha, hs2])
  have : P.IsPrime := hP.isPrime
  let _ : Field (Zb ⧸ P) := Ideal.Quotient.field P
  let π : Zb →+* Zb ⧸ P := Ideal.Quotient.mk P
  have z1 : Z ^ 2 ^ b = -1 := NumberField.RingOfIntegers.ext (by
    change z ^ 2 ^ b = -1
    exact hb1)
  have a1 : A ^ 2 ^ b = q := NumberField.RingOfIntegers.ext (by
    change a ^ 2 ^ b = q
    rw [hb2])
  set w := π Z with hw
  set y := π A with hy
  have w1 : w ^ 2 ^ b = -1 := by rw [hw, ← map_pow, z1]; simp
  have y1 : y ^ 2 ^ b = (q : Zb ⧸ P) := by rw [hy, ← map_pow, a1]; simp
  have w2 : w ^ l = -w := by
    have := (Ideal.Quotient.eq_zero_iff_mem).2 f1
    rw [eZ, map_sub, map_neg, map_pow] at this
    linear_combination -this
  have y2 : y ^ l = y := by
    have := (Ideal.Quotient.eq_zero_iff_mem).2 f2
    rw [eA, map_sub, map_pow] at this
    linear_combination -this
  have two : (2 : Zb ⧸ P) ≠ 0 := fun e => by
    have : ((2 : ℤ) : Zb) ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast]; simpa using e
    exact hl2 (by exact_mod_cast (int_mem hl hP hlP 2).1 this)
  have qn : (q : Zb ⧸ P) ≠ 0 := fun e => by
    have : ((q : ℤ) : Zb) ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa using e
    exact hlq (by exact_mod_cast (int_mem hl hP hlP q).1 this)
  have m1 : (-1 : Zb ⧸ P) ≠ 1 := fun e => two (by linear_combination -e)
  have w0 : w ≠ 0 := fun e => by
    rw [e, zero_pow (by positivity)] at w1
    exact (neg_ne_zero.2 one_ne_zero) w1.symm
  have y0 : y ≠ 0 := fun e => by
    rw [e, zero_pow (by positivity)] at y1
    exact qn y1.symm
  obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by have := hl.pos; omega⟩
  have w3 : w ^ k = -1 := by
    rw [hk, pow_succ] at w2
    exact mul_right_cancel₀ w0 (by rw [w2]; ring)
  have y3 : y ^ k = 1 := by
    rw [hk, pow_succ] at y2
    exact mul_right_cancel₀ y0 (by rw [y2]; ring)
  have ho : orderOf w = 2 ^ (b + 1) := orderOf_eq_prime_pow (p := 2) (by rw [w1]; exact m1)
    (by rw [pow_succ, pow_mul, w1]; norm_num)
  have d1 : 2 ^ (b + 1) ∣ k * 2 := by
    rw [← ho]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, w3]; norm_num)
  have d2 : ¬ 2 ^ (b + 1) ∣ k := fun h => m1 (by
    rw [← w3]; exact orderOf_dvd_iff_pow_eq_one.1 (ho ▸ h))
  obtain ⟨m, hm⟩ : 2 ^ b ∣ k := by
    rw [pow_succ] at d1
    exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) d1
  have modd : Odd m := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨t, rfl⟩
    exact d2 ⟨t, by rw [hm, pow_succ]; ring⟩
  have q1 : (q : Zb ⧸ P) ^ m = 1 := by
    rw [← y1, ← pow_mul, ← hm, y3]
  have dv : (l : ℤ) ∣ (q : ℤ) ^ m - 1 := by
    refine (int_mem hl hP hlP _).1 ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have e : (Ideal.Quotient.mk P) (((q : ℤ) ^ m - 1 : ℤ) : Zb) = (q : Zb ⧸ P) ^ m - 1 := by simp
    rw [e, q1, sub_self]
  have dv2 := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := l) (a := (q : ℤ) ^ m) (b := 1) dv 1
  have q2 : (q : ZMod (l ^ 2)) ^ (m * l) = 1 := by
    have e : (((q : ℤ) ^ m) ^ l ^ 1 - 1 ^ l ^ 1 : ℤ) = ((q : ℤ) ^ (m * l) - 1) := by simp [pow_mul]
    rw [e, show ((l : ℤ) ^ (1 + 1)) = ((l ^ 2 : ℕ) : ℤ) by push_cast; rfl] at dv2
    have e2 := (CharP.intCast_eq_zero_iff (ZMod (l ^ 2)) (l ^ 2) _).2 dv2
    push_cast at e2
    exact sub_eq_zero.1 e2
  have lodd : Odd l := hl.odd_of_ne_two fun e => hl2 (by rw [e])
  exact Odd.of_dvd_nat (modd.mul lodd) (orderOf_dvd_of_pow_eq_one q2)

end TotallyRealModularity.TwoPowerRootsOfUnity
end
end
section
noncomputable section
namespace DworkFamily.F.FrobeniusOnRadicals

lemma split (c x : ℕ) (hx : 0 < x) : ∃ A R, x = A * R ∧ R.Coprime c ∧ ∀ l, l.Prime → l ∣ A → l ∣ c := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h1 : x = 1
    · exact ⟨1, 1, by simp [h1], by simp, fun l hl d => absurd (Nat.dvd_one.1 d) hl.ne_one⟩
    have hl := Nat.minFac_prime h1
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    set l := x.minFac with hld
    have y0 : 0 < y := by
      rcases Nat.eq_zero_or_pos y with e | e
      · rw [e] at hy
        omega
      · exact e
    have yx : y < x := by
      rw [hy]
      nlinarith [hl.two_le]
    obtain ⟨A, R, e, c1, c2⟩ := ih y yx y0
    by_cases d : l ∣ c
    · refine ⟨l * A, R, by rw [hy, e]; ring, c1, fun q hq dq => ?_⟩
      rcases (hq.dvd_mul).1 dq with g | g
      · rw [(Nat.prime_dvd_prime_iff_eq hq hl).1 g]
        exact d
      · exact c2 q hq g
    · exact ⟨A, l * R, by rw [hy, e]; ring, Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hl).2 d) c1, c2⟩

lemma pick {m R : ℕ} (r : ℕ) (hr : r.Coprime 8) (hm : Odd m) (R0 : 0 < R) (hR : R.Coprime (2 * m)) :
    ∃ t : ℕ, t.Coprime (8 * m ^ 2 * R) ∧ t ≡ r [MOD 8] ∧ t ≡ 1 + m [MOD m ^ 2] ∧ t ≡ R - 1 [MOD R] := by
  have c8 : Nat.Coprime 8 (m ^ 2) := by
    have := Nat.Coprime.pow 3 2 (Nat.coprime_two_left.2 hm)
    simpa using this
  have c2 : Nat.Coprime (8 * m ^ 2) R := by
    have h2 : R.Coprime 2 := Nat.Coprime.coprime_mul_right_right hR
    have h3 : R.Coprime m := Nat.Coprime.coprime_mul_left_right hR
    refine Nat.Coprime.symm (Nat.Coprime.mul_right ?_ (Nat.Coprime.pow_right 2 h3))
    have := Nat.Coprime.pow_right 3 h2
    simpa using this
  obtain ⟨t₁, a1, a2⟩ := Nat.chineseRemainder c8 r (1 + m)
  obtain ⟨t, b1, b2⟩ := Nat.chineseRemainder c2 t₁ (R - 1)
  have e1 : t ≡ r [MOD 8] := (b1.of_mul_right _).trans a1
  have e2 : t ≡ 1 + m [MOD m ^ 2] := (b1.of_mul_left _).trans a2
  refine ⟨t, ?_, e1, e2, b2⟩
  refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
  · rw [Nat.Coprime, e1.gcd_eq]
    exact hr
  · rw [Nat.Coprime, e2.gcd_eq]
    refine Nat.Coprime.pow_right 2 ?_
    simp
  · rw [Nat.Coprime, b2.gcd_eq]
    have : Nat.Coprime R (R - 1) := (Nat.coprime_self_sub_right (by omega)).2 (by simp)
    exact this.symm

lemma k_ex {e m u R A : ℕ} (hu : (u = 2 ∧ e % 8 = 7) ∨ (u = 4 ∧ e % 8 = 5)) (hm : Odd m) (hem : 1 + m ≤ e)
    (h1 : e ≡ 1 + m [MOD m ^ 2]) (h2 : R ∣ e + 1) (hR : R.Coprime (2 * m))
    (hA : ∀ l, l.Prime → l ∣ A → l ∣ 2 * m) :
    ∃ k, e - 1 = u * m * k ∧ Nat.Coprime k (A * R) ∧ Nat.Coprime k m ∧ Odd k := by
  obtain ⟨x, hx⟩ := (Nat.modEq_iff_dvd' hem).1 h1.symm
  have e1 : e - 1 = m * (1 + m * x) := by
    have : e - 1 = m + (e - (1 + m)) := by omega
    rw [this, hx]
    ring
  have cu : Nat.Coprime u m := by
    rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Nat.coprime_two_left.2 hm
    · have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hm)
      simpa using this
  have du : u ∣ e - 1 := by
    rcases hu with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  rw [e1] at du
  obtain ⟨k, hk⟩ := cu.dvd_of_dvd_mul_left du
  have ek : e - 1 = u * m * k := by
    rw [e1, hk]
    ring
  have ko : Odd k := by
    refine Nat.not_even_iff_odd.1 ?_
    rintro ⟨j, rfl⟩
    have e2 : e - 1 = u * (2 * (m * j)) := by
      rw [ek]
      ring
    rcases hu with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  have km : Nat.Coprime k m := by
    have g1 : Nat.gcd k m ∣ 1 + m * x := (Nat.gcd_dvd_left k m).trans (Dvd.intro_left _ hk.symm)
    have g2 : Nat.gcd k m ∣ m * x := (Nat.gcd_dvd_right k m).trans (Dvd.intro _ rfl)
    exact Nat.dvd_one.1 ((Nat.dvd_add_left g2).1 g1)
  have kR : Nat.Coprime k R := by
    set g := Nat.gcd k R with hg
    have g1 : g ∣ e - 1 := by
      rw [ek]
      exact (Nat.gcd_dvd_left k R).trans (Dvd.intro_left _ rfl)
    have g2 : g ∣ e + 1 := (Nat.gcd_dvd_right k R).trans h2
    have g3 : g ∣ 2 := by
      have : e + 1 = (e - 1) + 2 := by omega
      rw [this] at g2
      exact (Nat.dvd_add_right g1).1 g2
    have c2 : R.Coprime 2 := Nat.Coprime.coprime_mul_right_right hR
    exact Nat.dvd_one.1 (c2 ▸ Nat.dvd_gcd (Nat.gcd_dvd_right k R) g3)
  have kA : Nat.Coprime k A := by
    refine Nat.coprime_of_dvd fun l hl d1 d2 => ?_
    rcases (hl.dvd_mul).1 (hA l hl d2) with g | g
    · have : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 g
      rw [this] at d1
      exact (Nat.not_even_iff_odd.2 ko) (even_iff_two_dvd.2 d1)
    · have := Nat.dvd_gcd d1 g
      rw [km] at this
      exact hl.ne_one (Nat.dvd_one.1 this)
  exact ⟨k, ek, Nat.Coprime.mul_right kA kR, km, ko⟩

lemma fin {K : Type*} [CommRing K] {n p a m u k e : ℕ} {ω : K} (hn : n.Prime) (hpn : p ≠ n) (hp : p.Prime)
    (ho : Odd a) (hcan : a.Coprime n) (hna : ¬ p ^ a ≡ 1 [MOD n]) (hnm : n ∣ m) (ham : a ∣ m) (hmu : m.Coprime u)
    (ko : Odd k) (km : k.Coprime m) (kn : k.Coprime (n - 1)) (hω : IsPrimitiveRoot ω a) (ek : e - 1 = u * m * k)
    (H1 : (p : ZMod e) ^ (m * k) = 1) (H2 : ∀ k', e - 1 = m * k' → ∀ r, (p : ZMod e) ^ (k' * r) = 1 ↔ ω ^ r = 1) :
    a ∣ orderOf (p : ZMod e) ∧ Odd (orderOf (p : ZMod e)) ∧ Nat.Coprime (orderOf (p : ZMod e)) n ∧
      ¬ p ^ orderOf (p : ZMod e) ≡ 1 [MOD n] := by
  set f := orderOf (p : ZMod e) with hf
  have ek' : e - 1 = m * (u * k) := by
    rw [ek]
    ring
  have d1 : a ∣ f := by
    refine hω.dvd_of_pow_eq_one _ ((H2 _ ek' f).1 ?_)
    rw [mul_comm, pow_mul, hf, pow_orderOf_eq_one, one_pow]
  have d2 : f ∣ m * k := orderOf_dvd_of_pow_eq_one H1
  have d3 : f ∣ u * a * k := by
    have := orderOf_dvd_of_pow_eq_one ((H2 _ ek' a).2 hω.pow_eq_one)
    rwa [show u * k * a = u * a * k by ring] at this
  have d4 : f ∣ a * k := by
    have := Nat.dvd_gcd d2 d3
    rw [Nat.gcd_mul_right] at this
    obtain ⟨m', rfl⟩ := ham
    have c : Nat.Coprime m' u := Nat.Coprime.coprime_mul_left hmu
    rwa [mul_comm u a, Nat.gcd_mul_left, c, mul_one] at this
  have oak : Odd (a * k) := ho.mul ko
  have cn : Nat.Coprime (a * k) n := Nat.Coprime.mul_left hcan (Nat.Coprime.coprime_dvd_right hnm km)
  refine ⟨d1, Odd.of_dvd_nat oak d4, Nat.Coprime.coprime_dvd_left d4 cn, fun h => hna ?_⟩
  have : Fact n.Prime := ⟨hn⟩
  have p0 : (p : ZMod n) ≠ 0 := fun h0 => by
    have d := (ZMod.natCast_eq_zero_iff _ _).1 h0
    exact hpn ((Nat.prime_dvd_prime_iff_eq hn hp).1 d).symm
  have h1 : (p : ZMod n) ^ f = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    simpa using this
  have o1 : orderOf (p : ZMod n) ∣ f := orderOf_dvd_of_pow_eq_one h1
  have o2 : orderOf (p : ZMod n) ∣ n - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one p0)
  have c : Nat.Coprime (orderOf (p : ZMod n)) k := (Nat.Coprime.coprime_dvd_right o2 kn).symm
  have o3 : orderOf (p : ZMod n) ∣ a := c.dvd_of_dvd_mul_right (o1.trans d4)
  have h2 : (p : ZMod n) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.1 o3
  refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
  simpa using h2

lemma fin2 {K : Type*} [CommRing K] {n p a m u e R A : ℕ} {ω : K} (hn : n.Prime) (hpn : p ≠ n) (hp : p.Prime)
    (ho : Odd a) (hcan : a.Coprime n) (hna : ¬ p ^ a ≡ 1 [MOD n]) (hnm : n ∣ m) (ham : a ∣ m)
    (hu : (u = 2 ∧ e % 8 = 7) ∨ (u = 4 ∧ e % 8 = 5)) (hm : Odd m) (hem : 1 + m ≤ e)
    (h1 : e ≡ 1 + m [MOD m ^ 2]) (h2 : R ∣ e + 1) (hR : R.Coprime (2 * m))
    (hA : ∀ l, l.Prime → l ∣ A → l ∣ 2 * m) (hAR : n - 1 = A * R) (hω : IsPrimitiveRoot ω a)
    (H1 : ∀ k, e - 1 = u * m * k → (p : ZMod e) ^ (m * k) = 1)
    (H2 : ∀ k', e - 1 = m * k' → ∀ r, (p : ZMod e) ^ (k' * r) = 1 ↔ ω ^ r = 1) :
    a ∣ orderOf (p : ZMod e) ∧ Odd (orderOf (p : ZMod e)) ∧ Nat.Coprime (orderOf (p : ZMod e)) n ∧
      ¬ p ^ orderOf (p : ZMod e) ≡ 1 [MOD n] := by
  obtain ⟨k, ek, c1, c2, ko⟩ := k_ex hu hm hem h1 h2 hR hA
  have cu : Nat.Coprime m u := by
    rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact (Nat.coprime_two_left.2 hm).symm
    · have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hm)
      exact Nat.Coprime.symm (by simpa using this)
  exact fin hn hpn hp ho hcan hna hnm ham cu ko c2 (hAR ▸ c1) hω ek (H1 k ek) H2

end DworkFamily.F.FrobeniusOnRadicals
end
end
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
noncomputable section
namespace DworkFamily.F.FrobeniusOrderModulo

lemma prim_ex {m : ℕ} (hm : 0 < m) : ∃ ζ : Qb, IsPrimitiveRoot ζ m := by
  have : NeZero m := ⟨hm.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb m

lemma real_root (ι : Qb →+* ℂ) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    ∃ (a : Qb) (r : ℝ), 0 < r ∧ ι a = r ∧ r ^ n = p ∧ a ^ n = p := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a0, h0⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) hn
  obtain ⟨ξ, hξ⟩ := prim_ex hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set r : ℝ := (p : ℝ) ^ ((n : ℝ)⁻¹) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos hp' _
  have rn : r ^ n = p := Real.rpow_inv_natCast_pow hp'.le hn.ne'
  have rc : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have rnc : (r : ℂ) ^ n = p := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) rn
  have i0 : ι a0 ^ n = p := by rw [← map_pow, h0, map_natCast]
  have hξ' : IsPrimitiveRoot (ι ξ) n := hξ.map_of_injective ι.injective
  have pc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨i, -, e⟩ := hξ'.eq_pow_of_pow_eq_one (ξ := ι a0 / r) (by rw [div_pow, i0, rnc, div_self pc])
  have ξ0 : ξ ≠ 0 := hξ.ne_zero hn.ne'
  refine ⟨a0 * (ξ ^ i)⁻¹, r, r0, ?_, rn, ?_⟩
  · have x0 : ι ξ ^ i ≠ 0 := pow_ne_zero _ (hξ'.ne_zero hn.ne')
    have a00 : ι a0 ≠ 0 := fun h => by
      rw [h, zero_pow hn.ne'] at i0
      exact pc i0.symm
    rw [map_mul, map_inv₀, map_pow, e]
    field_simp
  · rw [mul_pow, h0, inv_pow, ← pow_mul, mul_comm i n, pow_mul, hξ.pow_eq_one, one_pow, inv_one, mul_one]

lemma comm_adj {M : ℕ} (hM : 0 < M) {ζ : Qb} (hz : IsPrimitiveRoot ζ M) (g h : G) {x : Qb}
    (hx : x ∈ IntermediateField.adjoin ℚ {ζ}) : g (h x) = h (g x) := by
  have : NeZero M := ⟨hM.ne'⟩
  have ex : ∀ g : G, ∃ u : ℕ, g ζ = ζ ^ u := fun g => by
    obtain ⟨i, -, e⟩ := hz.eq_pow_of_pow_eq_one (ξ := g ζ) (by rw [← map_pow, hz.pow_eq_one, map_one])
    exact ⟨i, e.symm⟩
  obtain ⟨u, hu⟩ := ex g
  obtain ⟨v, hv⟩ := ex h
  have e0 : g (h ζ) = h (g ζ) := by
    rw [hu, hv, map_pow, map_pow, hu, hv, ← pow_mul, ← pow_mul, mul_comm]
  refine IntermediateField.adjoin_induction ℚ (p := fun x _ => g (h x) = h (g x)) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ rfl
    exact e0
  · intro q
    simp
  · intro a b _ _ ea eb
    simp only [map_add, ea, eb]
  · intro a _ ea
    simp only [map_inv₀, ea]
  · intro a b _ _ ea eb
    simp only [map_mul, ea, eb]

lemma a_notin {M n p : ℕ} (hn : n.Prime) (hn2 : n ≠ 2) (hp : p.Prime) (hM : 0 < M) {ζ : Qb} (hz : IsPrimitiveRoot ζ M)
    {ι : Qb →+* ℂ} {c : G} (hc : ∀ x, ι (c x) = conj (ι x)) {a : Qb} {r : ℝ} (r0 : 0 < r) (har : ι a = r)
    (hr : r ^ n = p) (ha : a ^ n = p) : a ∉ IntermediateField.adjoin ℚ {ζ} := by
  intro hC
  have irr : Irrational r := by
    refine irrational_nrt_of_notint_nrt (m := (p : ℤ)) n (by simpa using hr) ?_ hn.pos
    rintro ⟨y, rfl⟩
    have e : y ^ n = (p : ℤ) := by exact_mod_cast hr
    have e2 : y.natAbs ^ n = p := by
      have := congrArg Int.natAbs e
      simpa [Int.natAbs_pow] using this
    exact Nat.Prime.not_prime_pow hn.two_le (e2 ▸ hp)
  have hq : a ∉ (⊥ : Fld) := fun h => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 h
    refine irr ⟨q, ?_⟩
    have e : ((q : ℝ) : ℂ) = (r : ℂ) := by
      rw [← har, eq_ratCast, map_ratCast]
      simp
    exact_mod_cast e
  rw [InfiniteGalois.mem_bot_iff_fixed] at hq
  push Not at hq
  obtain ⟨h, hh⟩ := hq
  have a0 : a ≠ 0 := fun e => by
    rw [e, zero_pow hn.ne_zero] at ha
    exact (by exact_mod_cast hp.ne_zero : (p : Qb) ≠ 0) ha.symm
  have pc : (p : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ca : c a = a := by
    apply ι.injective
    rw [hc, har, Complex.conj_ofReal]
  set ω : Qb := h a / a with hω
  have e1 : ω ^ n = 1 := by
    rw [hω, div_pow, ← map_pow, ha, map_natCast, div_self pc]
  have e2 : h a = ω * a := by rw [hω]; field_simp
  have e3 : c ω = ω⁻¹ := by
    apply ι.injective
    have i1 : ι ω ^ n = 1 := by rw [← map_pow, e1, map_one]
    have i2 := Complex.norm_eq_one_of_pow_eq_one i1 hn.ne_zero
    rw [hc, map_inv₀, Complex.inv_eq_conj i2]
  have e4 := comm_adj hM hz c h hC
  rw [ca, e2, map_mul, ca, e3] at e4
  have e5 : ω⁻¹ = ω := mul_right_cancel₀ a0 e4
  have w0 : ω ≠ 0 := fun e => by
    rw [e, zero_pow hn.ne_zero] at e1
    exact zero_ne_one e1
  have e6 : ω ^ 2 = 1 := by
    rw [sq]
    nth_rw 1 [← e5]
    exact inv_mul_cancel₀ w0
  obtain ⟨k, hk⟩ := hn.odd_of_ne_two hn2
  have e7 : ω = 1 := by
    rw [hk, pow_succ, pow_mul, e6, one_pow, one_mul] at e1
    exact e1
  apply hh
  rw [e2, e7, one_mul]

lemma exists_fix {M n p : ℕ} (hn : n.Prime) (hp : p.Prime) (hM : 0 < M) (hnM : n ∣ M) {ζ a a' : Qb}
    (hz : IsPrimitiveRoot ζ M) (hC : a ∉ IntermediateField.adjoin ℚ {ζ}) (ha : a ^ n = p) (ha' : a' ^ n = p) :
    ∃ h : G, (∀ x ∈ IntermediateField.adjoin ℚ {ζ}, h x = x) ∧ h a = a' := by
  have : Fact n.Prime := ⟨hn⟩
  have : NeZero n := ⟨hn.ne_zero⟩
  set C : Fld := IntermediateField.adjoin ℚ {ζ} with hCdef
  have zC : ζ ∈ C := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have pc : (p : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨d, rfl⟩ := hnM
  have hξ : IsPrimitiveRoot (ζ ^ d) n := hz.pow hM (by ring)
  have irr : Irreducible (X ^ n - Polynomial.C (p : C)) := by
    refine X_pow_sub_C_irreducible_of_prime hn fun b hb => hC ?_
    have hb' : (b : Qb) ^ n = p := by
      have := congrArg (fun x : C => (x : Qb)) hb
      simpa using this
    have b0 : (b : Qb) ≠ 0 := fun e => by
      rw [e, zero_pow hn.ne_zero] at hb'
      exact pc hb'.symm
    obtain ⟨i, -, e⟩ := hξ.eq_pow_of_pow_eq_one (ξ := a / b) (by rw [div_pow, ha, hb', div_self pc])
    have : a = (ζ ^ d) ^ i * b := by rw [e]; field_simp
    rw [this]
    exact mul_mem (pow_mem (pow_mem zC _) _) b.2
  have mon : (X ^ n - Polynomial.C (p : C)).Monic := monic_X_pow_sub_C _ hn.ne_zero
  have m1 := minpoly.eq_of_irreducible_of_monic irr (x := a) (by simp [ha]) mon
  have m2 := minpoly.eq_of_irreducible_of_monic irr (x := a') (by simp [ha']) mon
  have : Normal C Qb := Normal.tower_top_of_normal ℚ C Qb
  have cj : IsConjRoot C a' a := m2.symm.trans m1
  obtain ⟨τ, hτ⟩ := isConjRoot_iff_exists_algEquiv.1 cj
  exact ⟨τ.restrictScalars ℚ, fun x hx => τ.commutes ⟨x, hx⟩, hτ⟩

theorem exists_galois_pow_root_fix_radical {M n p t : ℕ} (hn : n.Prime) (hn2 : n ≠ 2) (hp : p.Prime) (hM : 0 < M) (hnM : n ∣ M)
    (ht : t.Coprime M) : ∃ (ζ a : Qb) (σ : G), IsPrimitiveRoot ζ M ∧ a ^ n = p ∧ σ ζ = ζ ^ t ∧ σ a = a := by
  obtain ⟨ζ, hz⟩ := prim_ex hM
  obtain ⟨ι, c, hc⟩ := TotallyRealModularity.TwoPowerRootsOfUnity.conj_ex
  obtain ⟨a, r, r0, har, hr, ha⟩ := real_root ι hn.pos hp.pos (n := n)
  have hC := a_notin hn hn2 hp hM hz hc r0 har hr ha
  have m1 := (cyclotomic_eq_minpoly_rat hz hM).symm
  have m2 := (cyclotomic_eq_minpoly_rat (hz.pow_of_coprime t ht) hM).symm
  have cj : IsConjRoot ℚ (ζ ^ t) ζ := m2.trans m1.symm
  obtain ⟨τ, hτ⟩ := isConjRoot_iff_exists_algEquiv.1 cj
  have e : (τ⁻¹ a) ^ n = p := by rw [← map_pow, ha, map_natCast]
  obtain ⟨h, h1, h2⟩ := exists_fix hn hp hM hnM hz hC ha e
  refine ⟨ζ, a, τ * h, hz, ha, ?_, ?_⟩
  · change τ (h ζ) = ζ ^ t
    rw [h1 _ (IntermediateField.mem_adjoin_simple_self ℚ ζ), hτ]
  · change τ (h a) = a
    rw [h2]
    exact τ.apply_symm_apply a

end DworkFamily.F.FrobeniusOrderModulo
end
end
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
noncomputable section
namespace DworkFamily.F.FrobeniusOnRadicals
open DworkFamily.F.FrobeniusOrderModulo

lemma fix_of_irr (C : Fld) {d : ℕ} (hd : d ≠ 0) {c : C} {x y : Qb} (irr : Irreducible (X ^ d - Polynomial.C c))
    (hx : x ^ d = c) (hy : y ^ d = c) : ∃ h : G, (∀ z ∈ C, h z = z) ∧ h x = y := by
  have mon : (X ^ d - Polynomial.C c).Monic := monic_X_pow_sub_C _ hd
  have m1 := minpoly.eq_of_irreducible_of_monic irr (x := x) (by simp [hx]) mon
  have m2 := minpoly.eq_of_irreducible_of_monic irr (x := y) (by simp [hy]) mon
  have : Normal C Qb := Normal.tower_top_of_normal ℚ C Qb
  have cj : IsConjRoot C y x := m2.symm.trans m1
  obtain ⟨τ, hτ⟩ := isConjRoot_iff_exists_algEquiv.1 cj
  exact ⟨τ.restrictScalars ℚ, fun x hx => τ.commutes ⟨x, hx⟩, hτ⟩

lemma mem_K {M m : ℕ} (hM : 0 < M) (hmM : m ∣ M) {ζ x : Qb} (hz : IsPrimitiveRoot ζ M) (hx : x ^ m = 1) :
    x ∈ IntermediateField.adjoin ℚ {ζ} := by
  have zC : ζ ∈ IntermediateField.adjoin ℚ {ζ} := IntermediateField.mem_adjoin_simple_self ℚ ζ
  obtain ⟨d, rfl⟩ := hmM
  have m0 : 0 < m := Nat.pos_of_mul_pos_right hM |> fun h => by
    rcases Nat.eq_zero_or_pos m with e | e
    · simp [e] at hM
    · exact e
  have : NeZero m := ⟨m0.ne'⟩
  have hξ : IsPrimitiveRoot (ζ ^ d) m := hz.pow hM (by ring)
  obtain ⟨i, -, e⟩ := hξ.eq_pow_of_pow_eq_one hx
  rw [← e]
  exact pow_mem (pow_mem zC _) _

lemma no_root {M l p : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hp : p.Prime) (hM : 0 < M) (hlM : l ∣ M) {ζ y : Qb}
    (hz : IsPrimitiveRoot ζ M) (hy : y ∈ IntermediateField.adjoin ℚ {ζ}) : y ^ l ≠ p := by
  intro e
  obtain ⟨ι, c, hc⟩ := TotallyRealModularity.TwoPowerRootsOfUnity.conj_ex
  obtain ⟨a, r, r0, har, hr, ha⟩ := real_root ι hl.pos hp.pos (n := l)
  have hC := a_notin hl hl2 hp hM hz hc r0 har hr ha
  have pc : (p : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  have y0 : y ≠ 0 := fun h => by
    rw [h, zero_pow hl.ne_zero] at e
    exact pc e.symm
  refine hC ?_
  have : a = (a / y) * y := by field_simp
  rw [this]
  exact mul_mem (mem_K hM hlM hz (m := l) (by rw [div_pow, ha, e, div_self pc])) hy

lemma odd_fix {M m p : ℕ} (hm : Odd m) (hp : p.Prime) (hM : 0 < M) (hmM : m ∣ M) {ζ b b' : Qb}
    (hz : IsPrimitiveRoot ζ M) (hb : b ^ m = p) (hb' : b' ^ m = p) :
    ∃ h : G, (∀ x ∈ IntermediateField.adjoin ℚ {ζ}, h x = x) ∧ h b = b' := by
  set C : Fld := IntermediateField.adjoin ℚ {ζ} with hCdef
  have irr : Irreducible (X ^ m - Polynomial.C (p : C)) := by
    refine X_pow_sub_C_irreducible_of_odd hm fun l hl hd y hy => ?_
    have l2 : l ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 hd)
    refine no_root hl l2 hp hM (hd.trans hmM) hz y.2 ?_
    have := congrArg (fun x : C => (x : Qb)) hy
    simpa using this
  have m0 : m ≠ 0 := fun e => by simp [e] at hm
  exact fix_of_irr C m0 irr (by simpa using hb) (by simpa using hb')

lemma not_rat {p : ℕ} (hp : p.Prime) {ι : Qb →+* ℂ} {a : Qb} {r : ℝ} (har : ι a = r) (hr : r ^ 2 = p) :
    ∃ h : G, h a ≠ a := by
  have irr : Irrational r := by
    refine irrational_nrt_of_notint_nrt (m := (p : ℤ)) 2 (by simpa using hr) ?_ (by norm_num)
    rintro ⟨y, rfl⟩
    have e : y ^ 2 = (p : ℤ) := by exact_mod_cast hr
    have e2 : y.natAbs ^ 2 = p := by
      have := congrArg Int.natAbs e
      simpa [Int.natAbs_pow] using this
    exact Nat.Prime.not_prime_pow le_rfl (e2 ▸ hp)
  have hq : a ∉ (⊥ : Fld) := fun h => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 h
    refine irr ⟨q, ?_⟩
    have e : ((q : ℝ) : ℂ) = (r : ℂ) := by
      rw [← har, eq_ratCast, map_ratCast]
      simp
    exact_mod_cast e
  rw [InfiniteGalois.mem_bot_iff_fixed] at hq
  push Not at hq
  exact hq

lemma pm {w : Qb} {p : ℕ} (hw : w ^ 2 = p) (g : G) : g w = w ∨ g w = -w := by
  have : (g w) ^ 2 = w ^ 2 := by rw [← map_pow, hw, map_natCast]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 this

lemma comm2 {M p : ℕ} (hM : 0 < M) {ζ w : Qb} (hz : IsPrimitiveRoot ζ M) (hw : w ^ 2 = p) (g h : G) {x : Qb}
    (hx : x ∈ IntermediateField.adjoin ℚ ({ζ, w} : Set Qb)) : g (h x) = h (g x) := by
  have ez : g (h ζ) = h (g ζ) := comm_adj hM hz g h (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have ew : g (h w) = h (g w) := by
    rcases pm hw g with e1 | e1 <;> rcases pm hw h with e2 | e2 <;> simp [e1, e2]
  refine IntermediateField.adjoin_induction ℚ (p := fun x _ => g (h x) = h (g x)) ?_ ?_ ?_ ?_ ?_ hx
  · rintro x (rfl | rfl)
    · exact ez
    · exact ew
  · intro q
    simp
  · intro a b _ _ ea eb
    simp only [map_add, ea, eb]
  · intro a _ ea
    simp only [map_inv₀, ea]
  · intro a b _ _ ea eb
    simp only [map_mul, ea, eb]

lemma b_notin {M p : ℕ} (hp : p.Prime) (hM : 0 < M) {ζ : Qb} (hz : IsPrimitiveRoot ζ M) {ι : Qb →+* ℂ} {c : G}
    (hc : ∀ x, ι (c x) = conj (ι x)) {b : Qb} {r : ℝ} (r0 : 0 < r) (hbr : ι b = r) (hr : r ^ 4 = p) (hb : b ^ 4 = p) :
    b ∉ IntermediateField.adjoin ℚ ({ζ, b ^ 2} : Set Qb) := by
  intro hC
  have hw : (b ^ 2) ^ 2 = (p : Qb) := by rw [← pow_mul, hb]
  have pc : (p : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨h, hh⟩ := not_rat hp (ι := ι) (a := b ^ 2) (r := r ^ 2) (by rw [map_pow, hbr]; simp)
    (by rw [← pow_mul]; exact hr)
  have h1 : h (b ^ 2) = -(b ^ 2) := (pm hw h).resolve_left hh
  set y := h b with hy
  have y2 : y ^ 2 = -(b ^ 2) := by rw [hy, ← map_pow, h1]
  have z2 : (ι y) ^ 2 = -((r : ℂ) ^ 2) := by
    rw [← map_pow, y2, map_neg, map_pow, hbr]
  have cz : conj (ι y) = -(ι y) := by
    have e : (conj (ι y)) ^ 2 = (ι y) ^ 2 := by
      rw [← map_pow, z2]
      simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
    · obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 e
      rw [hx] at z2
      have e3 : x ^ 2 = -(r ^ 2) := by exact_mod_cast z2
      nlinarith [sq_nonneg x, pow_pos r0 2]
    · exact e
  have cb : c b = b := by
    apply ι.injective
    rw [hc, hbr, Complex.conj_ofReal]
  have cy : c y = -y := by
    apply ι.injective
    rw [hc, cz, map_neg]
  have e4 := comm2 hM hz hw c h hC
  rw [cb, ← hy, cy] at e4
  have y0 : y = 0 := by
    have : (2 : Qb) * y = 0 := by
      rw [two_mul]
      nth_rw 1 [← e4]
      simp
    simpa using this
  rw [y0, zero_pow two_ne_zero] at y2
  have b0 : b ^ 2 = 0 := by simpa using y2.symm
  rw [b0, zero_pow two_ne_zero] at hw
  exact pc hw.symm

lemma exists_galois_fix_of_fix_sq {M p t : ℕ} (hp : p.Prime) (hM : 0 < M) {ζ : Qb} (hz : IsPrimitiveRoot ζ M) {ι : Qb →+* ℂ} {c : G}
    (hc : ∀ x, ι (c x) = conj (ι x)) {b : Qb} {r : ℝ} (r0 : 0 < r) (hbr : ι b = r) (hr : r ^ 4 = p) (hb : b ^ 4 = p)
    {τ : G} (h1 : τ ζ = ζ ^ t) (h2 : τ (b ^ 2) = b ^ 2) : ∃ σ : G, σ ζ = ζ ^ t ∧ σ b = b := by
  have e : (τ b) ^ 2 = b ^ 2 := by rw [← map_pow, h2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
  · exact ⟨τ, h1, e⟩
  set C : Fld := IntermediateField.adjoin ℚ ({ζ, b ^ 2} : Set Qb) with hCdef
  have hN := b_notin hp hM hz hc r0 hbr hr hb
  have wC : b ^ 2 ∈ C := IntermediateField.subset_adjoin ℚ _ (by simp)
  have zC : ζ ∈ C := IntermediateField.subset_adjoin ℚ _ (by simp)
  have irr : Irreducible (X ^ 2 - Polynomial.C (⟨b ^ 2, wC⟩ : C)) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun y hy => hN ?_
    have hy' : (y : Qb) ^ 2 = b ^ 2 := by
      have := congrArg (fun x : C => (x : Qb)) hy
      simpa using this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy' with e | e
    · have hy2 := y.2
      rw [e] at hy2
      exact hy2
    · have hy2 := neg_mem y.2
      have e' : -(y : Qb) = b := by rw [e]; simp
      rw [e'] at hy2
      exact hy2
  obtain ⟨h, f1, f2⟩ := fix_of_irr C two_ne_zero irr (x := b) (y := -b) rfl (by simp)
  refine ⟨τ * h, ?_, ?_⟩
  · change τ (h ζ) = ζ ^ t
    rw [f1 _ zC, h1]
  · change τ (h b) = b
    rw [f2, map_neg, e, neg_neg]

lemma pw {h : G} {x ξ : Qb} (h1 : h ξ = ξ) (h2 : h x = ξ * x) (i : ℕ) : (h ^ i) x = ξ ^ i * x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, h1, h2]
    ring

lemma comb {M m v p t : ℕ} (hm : Odd m) (hm1 : 1 < m) (hvm : v.Coprime m) (hp : p.Prime) (hM : 0 < M) (hmM : m ∣ M)
    (hvM : v ∣ M) {ζ b b₂ ω : Qb} (hz : IsPrimitiveRoot ζ M) (hb : b ^ m = p) (hb₂ : b₂ ^ v = p) (hω : ω ^ m = 1)
    {σ₂ : G} (s1 : σ₂ ζ = ζ ^ t) (s2 : σ₂ b₂ = b₂) :
    ∃ σ : G, σ ζ = ζ ^ t ∧ σ b₂ = b₂ ∧ σ b = ω * b := by
  have pc : (p : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  have m0 : m ≠ 0 := by omega
  have v0 : v ≠ 0 := by
    rintro rfl
    simp at hvm
    omega
  have b0 : b ≠ 0 := fun e => by
    rw [e, zero_pow m0] at hb
    exact pc hb.symm
  have b20 : b₂ ≠ 0 := fun e => by
    rw [e, zero_pow v0] at hb₂
    exact pc hb₂.symm
  set ρ := σ₂ b / b with hρ
  have ρm : ρ ^ m = 1 := by rw [hρ, div_pow, ← map_pow, hb, map_natCast, div_self pc]
  have ρ0 : ρ ≠ 0 := fun e => by
    rw [e, zero_pow m0] at ρm
    exact zero_ne_one ρm
  set μ := ω / ρ with hμ
  have μm : μ ^ m = 1 := by rw [hμ, div_pow, hω, ρm, div_one]
  obtain ⟨j, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime hvm hm1
  have μv : (μ ^ j) ^ v = μ := by
    rw [← pow_mul, mul_comm j v, ← Nat.div_add_mod (v * j) m, hj.2, pow_add, pow_mul, μm, one_pow, one_mul, pow_one]
  set ξ := μ ^ j with hξ
  have ξm : ξ ^ m = 1 := by rw [hξ, ← pow_mul, mul_comm, pow_mul, μm, one_pow]
  obtain ⟨h, f1, f2⟩ := odd_fix hm hp hM hmM hz hb (b' := ξ * b) (by rw [mul_pow, ξm, one_mul, hb])
  have ξK := mem_K hM hmM hz ξm
  have ρK := mem_K hM hmM hz ρm
  set ξ₂ := h b₂ / b₂ with hξ₂
  have ξ₂v : ξ₂ ^ v = 1 := by rw [hξ₂, div_pow, ← map_pow, hb₂, map_natCast, div_self pc]
  have e1 : (h ^ v) b = μ * b := by rw [pw (f1 _ ξK) f2, μv]
  have e2 : (h ^ v) b₂ = b₂ := by
    rw [pw (f1 _ (mem_K hM hvM hz ξ₂v)) (by rw [hξ₂]; field_simp), ξ₂v, one_mul]
  have e3 : ∀ x ∈ IntermediateField.adjoin ℚ {ζ}, (h ^ v) x = x := fun x hx => by
    have := pw (h := h) (x := x) (ξ := 1) (map_one h) (by rw [f1 _ hx, one_mul]) v
    simpa using this
  have zK : ζ ∈ IntermediateField.adjoin ℚ {ζ} := IntermediateField.mem_adjoin_simple_self ℚ ζ
  refine ⟨h ^ v * σ₂, ?_, ?_, ?_⟩
  · change (h ^ v) (σ₂ ζ) = ζ ^ t
    rw [s1, map_pow, e3 _ zK]
  · change (h ^ v) (σ₂ b₂) = b₂
    rw [s2, e2]
  · change (h ^ v) (σ₂ b) = ω * b
    have : σ₂ b = ρ * b := by rw [hρ]; field_simp
    rw [this, map_mul, e3 _ ρK, e1, hμ]
    field_simp

end DworkFamily.F.FrobeniusOnRadicals
end
end
