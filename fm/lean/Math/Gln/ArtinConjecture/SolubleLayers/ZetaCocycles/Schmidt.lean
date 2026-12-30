import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.Z.Schmidt
open Polynomial

theorem exists_aut {k : Type} [Field k] (i j : Qb →+* k) : ∃ g : GQ, ∀ x, i (g x) = j x := by
  have := charZero_of_injective_ringHom i.injective
  let _ := i.toAlgebra
  exact ⟨j.toRatAlgHom.restrictNormal' Qb, j.toRatAlgHom.restrictNormal_commutes Qb⟩

theorem exists_root (w : QPlace) {f : AlgebraicIntegers₃[X]} (m : f.Monic) (h : f.eval 0 ∈ w.ideal) : ∃ a ∈ w.ideal, f.eval a = 0 := by
  have s : f.Splits := .of_splits_map_of_injective (FaithfulSMul.algebraMap_injective AlgebraicIntegers₃ Qb) (IsAlgClosed.splits _) fun a k =>
    ⟨⟨a, isIntegral_trans (A := AlgebraicIntegers₃) a ⟨f, m, (eval_map _ _).symm.trans (isRoot_of_mem_roots k)⟩⟩, rfl⟩
  rw [s.eval_eq_prod_roots_of_monic m, w.isMaximal.isPrime.multiset_prod_mem_iff_exists_mem] at h
  obtain ⟨_, i, h⟩ := h
  obtain ⟨a, k, rfl⟩ := Multiset.mem_map.1 i
  exact ⟨a, by simpa using h, isRoot_of_mem_roots k⟩

theorem unique {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} (ne : 1 ∉ I) {a b} (ha : a ∈ I) (hb : b ∈ I) {q : ℕ} (l : 2 ≤ q) (e : a ^ q - a = b ^ q - b) : a = b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨c, h⟩ := sub_dvd_pow_sub_pow a b (n + 1)
  by_contra k
  have : c * a + b ^ n * b = 1 := mul_left_cancel₀ (sub_ne_zero.2 k) (by linear_combination e - a * h)
  exact ne (this ▸ add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb))

theorem eq_of_le {H : Subgroup GQ} (o : IsOpen (H : Set GQ)) {v w : QPlace} (le : v.D ⊓ H ≤ w.D) : v = w := by
  refine (QPlace.ext (w.isMaximal.eq_of_le v.isMaximal.ne_top fun e m => ?_)).symm
  obtain ⟨φ, f⟩ := v.exists_isFrob
  obtain ⟨n, n0, pw⟩ := Weil.exists_pow_mem (⟨H, o⟩ ⊓ ⟨_, stabilizer_isOpen_of_isIntegral (K := ℚ) (e : Qb)⟩)
  have l := Nat.one_lt_pow n0.ne' v.char_prime.one_lt
  obtain ⟨a, ha, z⟩ := exists_root w (f := X ^ v.char ^ n - (X + .C e)) (monic_X_pow_sub (by rw [degree_X_add_C]; exact Nat.one_lt_cast.2 l))
    (by simpa [zero_pow l.ne_bot] using m)
  replace z : a ^ v.char ^ n - a = e := by simpa [← sub_sub, sub_eq_zero] using z
  have fix : φ⁻¹ ^ n • a = a := unique w.isMaximal.isPrime.one_notMem
    ((congrArg QPlace.ideal (QPlace.mem_D.1 (le ⟨v.D.pow_mem (inv_mem f.mem_D) n, (pw _).1⟩))).le (Ideal.smul_mem_pointwise_smul _ _ _ ha)) ha l
    (by rw [← smul_pow', ← smul_sub, z]; exact Subtype.ext (pw φ⁻¹).2)
  have fr : ∀ n : ℕ, Ideal.Quotient.mk v.ideal (φ⁻¹ ^ n • a) = Ideal.Quotient.mk _ (a ^ v.char ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (f _), map_pow, ih, ← map_pow, ← pow_mul, pow_succ]
  rw [← z, ← Ideal.Quotient.eq, ← fr, fix]

end ArtinSoluble.Z.Schmidt
