import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Envelope

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Large
open Matrix ProP.Count

variable {k A B : Type} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

structure IsCharacter (χ : A →ₗ[k] k) : Prop where
  comm : ∀ a b, χ (a * b) = χ (b * a)
  nilpotent : ∀ a, IsNilpotent a → χ a = 0
  idempotent : ∀ e, IsIdempotentElem e → ∃ m : ℕ, χ e = m ∧ (m = 0 → e = 0)

variable [FiniteDimensional k A]

open Polynomial in
variable (k) in
include k in
theorem exists_fitting (x : A) :
    ∃ (u : A) (n : ℕ), IsIdempotentElem (x * u * x) ∧ x * u * x * x ^ (n + 1) = x ^ (n + 1) := by
  obtain ⟨q, hq, prime⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _
    (minpoly.ne_zero (IsIntegral.of_finite k x)) 0
  generalize rootMultiplicity 0 (minpoly k x) = n at hq
  simp only [map_zero, sub_zero] at hq prime
  obtain ⟨u, v, e⟩ := (irreducible_X.coprime_iff_not_dvd.2 prime).pow_left (m := n + 2)
  have key (w : k[X]) : aeval x (X * (u * X ^ n) * X * (X ^ n * w)) = aeval x (X ^ n * w) := by
    rw [← sub_eq_zero, ← map_sub, ← minpoly.dvd_iff, hq]
    exact ⟨-v * w, by linear_combination X ^ n * w * e⟩
  refine ⟨aeval x (u * X ^ n), n, ?_, by simpa [pow_succ] using key X⟩
  have := key (X * u * X)
  rw [show X ^ n * (X * u * X) = X * (u * X ^ n) * X by ring] at this
  simpa [IsIdempotentElem] using this

variable [CharZero k] {χ : A →ₗ[k] k}

theorem IsCharacter.exists_primitive (hχ : IsCharacter χ) (π : A →ₐ[k] B) {z : A} (hz : IsIdempotentElem (π z))
    (ne : π z ≠ 0) : ∃ (e : A) (m : ℕ), m ≠ 0 ∧ π e = π z ∧
      ∀ a (t : k), π z * π a * π z = t • π z → χ (e * a) = m * t := by
  classical
  have lift : ∃ (m : ℕ) (e : A), IsIdempotentElem e ∧ π e = π z ∧ χ e = m := by
    obtain ⟨u, n, he, h⟩ := exists_fitting k z
    obtain ⟨m, hm, -⟩ := hχ.idempotent _ he
    exact ⟨m, _, he, by simpa [hz.pow_succ_eq, mul_assoc, hz.eq] using congrArg π h, hm⟩
  obtain ⟨e, he, image, rank⟩ := Nat.find_spec lift
  refine ⟨e, Nat.find lift, fun h => ?_, image, fun a t h => ?_⟩
  · obtain ⟨m, hm, zero⟩ := hχ.idempotent e he
    exact ne (by rw [← image, zero (by simpa [hm, h] using rank), map_zero])
  suffices IsNilpotent (e * a * e - t • e) by
    simpa [hχ.comm _ e, ← mul_assoc, he.eq, rank, sub_eq_zero, mul_comm t] using hχ.nilpotent _ this
  set x := e * a * e - t • e
  have left : e * x = x := by simp [x, mul_sub, ← mul_assoc, he.eq]
  have right : x * e = x := by simp [x, sub_mul, mul_assoc, he.eq]
  have kernel : π x = 0 := by simp [x, image, h]
  clear_value x
  obtain ⟨u, n, hu, power⟩ := exists_fitting k x
  have rest := hu.sub he (by rw [mul_assoc, right]) (by simp [← mul_assoc, left])
  obtain ⟨m, hm, zero⟩ := hχ.idempotent _ hu
  obtain ⟨m', hm', -⟩ := hχ.idempotent _ rest
  have le : Nat.find lift ≤ m' := Nat.find_le ⟨_, rest, by simp [kernel, image], hm'⟩
  rw [map_sub, rank, hm, sub_eq_iff_eq_add] at hm'
  norm_cast at hm'
  exact ⟨n + 1, by rw [← power, zero (by omega), zero_mul]⟩

variable {J : Type} [DecidableEq J] {r : ℕ}

omit [CharZero k] in
theorem single_rankOne_mul (i : J) (a : J → Module.End k (Mat r k)) (v w v' w' : Mat r k) :
    Pi.single i (rankOne v w) * a * Pi.single i (rankOne v' w') =
      (w * a i v').trace • Pi.single (M := fun _ => Module.End k (Mat r k)) i (rankOne v w') := by
  rw [← Pi.single_mul_left, ← Pi.single_mul, mul_rankOne, Module.End.mul_apply, rankOne_apply,
    map_smul, LinearMap.smul_apply, Pi.single_smul]

variable [Nontrivial (Fin r)] (hχ : IsCharacter χ) (π : A →ₐ[k] J → Module.End k (Mat r k))
  {T : Set (J → Mat r k)} (onto : envelope T ≤ π.range) {i : J}
include hχ onto

theorem IsCharacter.exists_dual (large : IsLargeAt T i) : ∃ m : ℕ, m ≠ 0 ∧ ∀ v w : Mat r k, v.trace = 0 →
    w.trace = 0 → ∃ y, π y = Pi.single i (rankOne v w) ∧ ∀ a, χ (y * a) = m * (w * π a i v).trace := by
  have lift {v w : Mat r k} (hv : v.trace = 0) (hw : w.trace = 0) : ∃ y, π y = Pi.single i (rankOne v w) :=
    onto (large.rankOne_mem hv hw)
  obtain ⟨v₀, w₀, hv₀, hw₀, one⟩ : ∃ v w : Mat r k, v.trace = 0 ∧ w.trace = 0 ∧ (w * v).trace = 1 :=
    have ⟨a, b, hab⟩ := exists_pair_ne (Fin r)
    ⟨single a b 1, single b a 1, by simp [hab, hab.symm]⟩
  obtain ⟨z, hz⟩ := lift hv₀ hw₀
  obtain ⟨e, m, hm, he, value⟩ := hχ.exists_primitive π (z := z)
    (by simpa [IsIdempotentElem, hz, one] using single_rankOne_mul i 1 v₀ w₀ v₀ w₀)
    fun h => by simpa [hz, rankOne_apply, one] using congrArg (fun a => (w₀ * a i v₀).trace) h
  refine ⟨m, hm, fun v w hv hw => ?_⟩
  obtain ⟨y, hy⟩ := lift hv hw₀
  obtain ⟨y', hy'⟩ := lift hv₀ hw
  refine ⟨y * e * y', ?_, fun a => ?_⟩
  · simp [hy, hy', he, hz, single_rankOne_mul, rankOne_apply, one]
  · rw [mul_assoc, mul_assoc, hχ.comm, mul_assoc, value _ _ (by rw [hz, single_rankOne_mul])]
    simp [hy, hy', rankOne_apply, one]

def pairing (f f' : Mat r k → Mat r k) : k :=
  ∑ a : Fin r × Fin r, (traceless (single a.2 a.1 1) * f' (f (single a.1 a.2 1))).trace

theorem IsCharacter.exists_formula (large : IsLargeAt T i) {K : Type} (s : Finset K) (b : k) (c : K → k)
    (α β : K → A) (inverse : ∀ y a, b * χ (y * a) = ∑ n ∈ s, c n * χ (y * α n) * χ (β n * a))
    (keeps : ∀ n j X, X.trace = 0 → (π (β n) j X).trace = 0)
    {f : Module.End k (Mat r k)} (hf : ∀ X, (f X).trace = 0) :
    ∃ m : ℕ, ∀ j, IsLargeAt T j → ∀ X : Mat r k, X.trace = 0 →
      ∑ n ∈ s, (c n * (m * pairing f (π (α n) i))) • π (β n) j X = b • if j = i then f X else 0 := by
  obtain ⟨m, -, h⟩ := hχ.exists_dual π onto large
  obtain ⟨y, image, value⟩ : ∃ y, π y = Pi.single i (f * traceless) ∧ ∀ a, χ (y * a) = m * pairing f (π a i) := by
    choose y image value using fun a : Fin r × Fin r =>
      h _ _ (hf (single a.1 a.2 1)) (trace_traceless (single a.2 a.1 1))
    refine ⟨∑ a, y a, ?_, by simp [Finset.sum_mul, value, pairing, Finset.mul_sum]⟩
    simp only [← sum_rankOne, image, ← LinearMap.single_apply k, map_sum]
  refine ⟨m, fun j hj X hX => ext_iff_trace_mul_left.2 fun w => ?_⟩
  obtain ⟨m', ne, h'⟩ := hχ.exists_dual π onto hj
  obtain ⟨y', -, value'⟩ := h' X _ hX (trace_traceless w)
  have result : traceless (π y j X) = if j = i then f X else 0 := by
    split_ifs with e <;> simp [image, e, traceless_eq_self hX, traceless_eq_self (hf X)]
  have := inverse y y'
  simp only [hχ.comm _ y', value', trace_traceless_mul, result, traceless_eq_self (keeps _ j X hX)] at this
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 ne) ?_
  simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul, mul_left_comm (m' : k), this, value]

end MainClauses.AnabelianReciprocity.ProP.Index.Large
