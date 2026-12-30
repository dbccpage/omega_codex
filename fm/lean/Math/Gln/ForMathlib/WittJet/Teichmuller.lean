import Gln.ForMathlib.WittJet.Weight
later_mathlib

open Finset MvPolynomial

noncomputable section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

theorem sub_teichmuller_mem_ker_truncate (x : WittVector p A) :
    x - teichmuller p (x.coeff 0) ∈ RingHom.ker (truncate (p := p) 1) :=
  (RingHom.sub_mem_ker_iff _).2 (by ext; simp)

theorem coeff_add_of_forall_lt_coeff_eq_zero {j : ℕ} (x : WittVector p A) {z : WittVector p A}
    (zero : ∀ i < j, z.coeff i = 0) : (x + z).coeff j = x.coeff j + z.coeff j := by
  have upper : tail j x + z = verschiebung^[j] ((tail j x).shift j + z.shift j) := by
    rw [iterate_map_add, ← eq_iterate_verschiebung zero,
      ← eq_iterate_verschiebung fun i hi => by simp [tail, select, hi]]
  have disjoint (i) : (init j x).coeff i = 0 ∨ (tail j x + z).coeff i = 0 :=
    (le_or_gt j i).imp
      (by simp +contextual [init, select]) (upper ▸ iterate_verschiebung_coeff_eq_zero _)
  calc (x + z).coeff j = (init j x).coeff j + (tail j x + z).coeff (0 + j) := by
        rw [zero_add, ← coeff_add_of_disjoint _ _ _ disjoint, ← add_assoc, init_add_tail]
    _ = x.coeff j + z.coeff j := by
        rw [upper, iterate_verschiebung_coeff, add_coeff_zero]
        simp [init, tail, select, shift_coeff]

theorem coeff_teichmuller_mul (s : A) (x : WittVector p A) (j : ℕ) :
    (teichmuller p s * x).coeff j = s ^ p ^ j * x.coeff j := by
  have first : IsPoly p fun _ _ a ↦ teichmuller p (a.coeff 0) :=
    ⟨fun (i : ℕ) ↦ if i = 0 then X 0 else 0, fun _ _ a ↦ funext fun (i : ℕ) ↦ by
      cases i <;> simp [teichmuller_coeff_pos]⟩
  have left : IsPoly₂ p fun _ _ a x ↦ teichmuller p (a.coeff 0) * x := mulIsPoly₂.comp
  have right : IsPoly₂ p fun _ _ a x ↦ mk p fun (i : ℕ) ↦ a.coeff 0 ^ p ^ i * x.coeff i :=
    ⟨fun (i : ℕ) ↦ X (0, 0) ^ p ^ i * X (1, i), by simp [peval]⟩
  suffices teichmuller p s * x = mk p fun (i : ℕ) ↦ s ^ p ^ i * x.coeff i from congr(coeff $this j)
  refine left.ext right (fun R _ a x n ↦ ?_) A (teichmuller p s) x
  rw [map_mul, ghostComponent_teichmuller]
  simp only [ghostComponent_apply, aeval_wittPolynomial, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [WittVector.coeff_mk]
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (mem_range_succ_iff.mp hi)]
  ring

variable [CharP A p]

instance instGradedMonoidNatIdealKerTruncatedWittVectorRingHomTruncate : SetLike.GradedMonoid fun i ↦ RingHom.ker (truncate (p := p) (R := A) i) where
  one_mem := (mem_ker_truncate ..).2 (by simp)
  mul_mem i j x y hx hy := by
    rw [mem_ker_truncate] at *
    rw [eq_iterate_verschiebung hx, eq_iterate_verschiebung hy, iterate_verschiebung_mul]
    exact fun _ ↦ iterate_verschiebung_coeff_eq_zero _

theorem truncate_pow_prime_pow_eq_teichmuller (x : WittVector p A) (m : ℕ) :
    truncate (m + 1) (x ^ p ^ m) = truncate (m + 1) (teichmuller p (x.coeff 0 ^ p ^ m)) := by
  let I (i) := RingHom.ker (truncate (p := p) (R := A) i)
  have p_mem : (p : WittVector p A) ∈ I 1 := (mem_ker_truncate ..).2 (by simp [coeff_p_zero])
  have congruent : x ^ p ^ m ≡ teichmuller p (x.coeff 0) ^ p ^ m [SMOD I 1 ^ (m + 1)] :=
    (SModEq.sub_mem.2 (sub_teichmuller_mem_ker_truncate x)).pow_pow_add_one p_mem m
  simpa [I, sub_eq_zero] using Submodule.graded_pow_le I 1 (m + 1) (SModEq.sub_mem.1 congruent)

variable (p A) in
def ofPadicInt : ℤ_[p] →+* WittVector p A :=
  (map (ZMod.castHom dvd_rfl A)).comp (equiv p).symm.toRingHom

end WittVector

namespace WittJet

open WittVector

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]

def firstCoordPow (n : ℕ) : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp constantCoeff

theorem firstCoordPow_apply (n : ℕ) (a : WittVector p S) :
    firstCoordPow n a = a.coeff 0 ^ p ^ (n - 1) := rfl

end WittJet
