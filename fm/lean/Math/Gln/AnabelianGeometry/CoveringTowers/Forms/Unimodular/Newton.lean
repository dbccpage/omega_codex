import Gln.AnabelianGeometry.CoveringTowers.Algebra.Charpoly

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular

open Nat

variable {R S K ι κ : Type*} [CommRing R] [CommRing S] [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {n : ℕ}

section Newton

open MvPolynomial

theorem factorial_mul_esymm_mem {k : ℕ} (hk : k ≤ n) : (k ! : MvPolynomial (Fin n) ℤ) * esymm _ ℤ k ∈
    (aeval (R := ℤ) fun j : Fin n => psum (Fin n) ℤ (j + 1)).range := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  obtain _ | k := k
  · rw [esymm_zero, mul_one]
    exact natCast_mem _ _
  rw [factorial_succ, mul_comm (k + 1), cast_mul, mul_assoc, mul_esymm_eq_sum, mul_left_comm,
    Finset.mul_sum]
  refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun ⟨a, b⟩ hab => ?_)
  obtain ⟨hab, ha⟩ : a + b = k + 1 ∧ a ≤ k := by
    simpa only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Nat.lt_succ_iff] using hab
  obtain ⟨c, hc⟩ := factorial_dvd_factorial ha
  obtain rfl : b = k - a + 1 := by omega
  convert mul_mem (mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) a) (natCast_mem _ c))
    (ih a (by omega) (by omega))) (AlgHom.mem_range_self _ (X ⟨k - a, by omega⟩)) using 1
  rw [hc, cast_mul, aeval_X]
  ring

def newton (n : ℕ) (t : ℕ → R) : R :=
  aeval (fun j : Fin n => t (j + 1)) (factorial_mul_esymm_mem (le_refl n)).choose

theorem map_newton {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (t : ℕ → R) :
    f (newton n t) = newton n fun j => f (t j) :=
  comp_aeval_apply _ (f : R →+* S).toIntAlgHom _

theorem newton_congr {t t' : ℕ → R} (h : ∀ j ∈ Finset.Icc 1 n, t j = t' j) :
    newton n t = newton n t' := by
  simp only [newton, fun j : Fin n => h (j + 1) (Finset.mem_Icc.2 ⟨by omega, j.2⟩)]

theorem continuous_newton [TopologicalSpace R] [IsTopologicalRing R] {Y : Type*} [TopologicalSpace Y]
    {t : Y → ℕ → R} (h : ∀ j, Continuous fun y => t y j) : Continuous fun y => newton n (t y) := by
  simp only [newton, aeval_def, eval₂_eq_eval_map]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun _ => h _)

theorem newton_sum_pow {s : Multiset R} (hs : s.card = n) :
    newton n (fun j => (s.map (· ^ j)).sum) = n ! * s.prod := by
  obtain ⟨x, rfl⟩ : ∃ x : Fin n → R, Finset.univ.val.map x = s := by
    obtain ⟨l, rfl⟩ : ∃ l : List R, l = s := ⟨_, s.coe_toList⟩
    obtain rfl : l.length = n := hs
    exact ⟨l.get, by simp⟩
  have h : aeval (fun j : Fin n => psum (Fin n) ℤ (j + 1)) (factorial_mul_esymm_mem (le_refl n)).choose =
    _ := (factorial_mul_esymm_mem (le_refl n)).choose_spec
  have hn : Finset.univ.powersetCard n = {(.univ : Finset (Fin n))} := by
    simpa using Finset.powersetCard_self (.univ : Finset (Fin n))
  rw [newton]
  generalize (factorial_mul_esymm_mem (le_refl n)).choose = P at h
  replace h := congr(aeval x $h)
  rw [comp_aeval_apply] at h
  simpa [psum, esymm, hn, List.sum_ofFn, List.prod_ofFn] using h

end Newton

open Polynomial

theorem card_roots_charpoly [IsAlgClosed K] (A : Matrix ι ι K) :
    A.charpoly.roots.card = Fintype.card ι := by
  rw [IsAlgClosed.card_roots_eq_natDegree, A.charpoly_natDegree_eq_dim]

theorem newton_trace [IsAlgClosed K] (A : Matrix ι ι K) (hn : Fintype.card ι = n) :
    newton n (fun j => (A ^ j).trace) = n ! * A.det := by
  simp only [Charpoly.trace_pow_eq_sum_roots]
  rw [newton_sum_pow ((card_roots_charpoly A).trans hn), A.det_eq_prod_roots_charpoly]

theorem eval_eq_zero_of_sum [CharZero K] {s : Multiset K} {f : K[X]}
    (h : ∀ P : K[X], (s.map fun b => (f * P).eval b).sum = 0) {a : K} (ha : a ∈ s) : f.eval a = 0 := by
  classical
  have h₁ : eval a _ = 1 := Lagrange.eval_basis_self (Set.injOn_id _) (Multiset.mem_toFinset.2 ha)
  have := h (Lagrange.basis s.toFinset id a)
  rw [Multiset.sum_map_eq_nsmul_single a fun b hne hb => by
    have : eval b _ = 0 := Lagrange.eval_basis_of_ne (v := id) hne.symm (Multiset.mem_toFinset.2 hb)
    simp [this]] at this
  simpa [h₁, ha] using this

theorem sum_eval_eq_trace {s : Multiset K} {A M : Matrix ι ι K}
    (h : ∀ j : ℕ, (s.map (· ^ j)).sum = (M * A ^ j).trace) (P : K[X]) :
    (s.map fun b => P.eval b).sum = (M * aeval A P).trace := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [mul_add, hP, hQ]
  | monomial j c => simp [Multiset.sum_map_mul_left, h, ← Algebra.smul_def]

theorem subset_of_sum_pow [CharZero K] [IsAlgClosed K] {s t : Multiset K} {A M : Matrix ι ι K}
    (hs : ∀ j : ℕ, (A ^ j).trace = (s.map (· ^ j)).sum)
    (ht : ∀ j : ℕ, (t.map (· ^ j)).sum = (M * A ^ j).trace) : t ⊆ s := fun a ha => by
  have hA : a ∈ A.charpoly.roots := (mem_roots A.charpoly_monic.ne_zero).2 <|
    eval_eq_zero_of_sum (fun P => by rw [sum_eval_eq_trace ht]; simp [A.aeval_self_charpoly]) ha
  have hf (b : K) : (s.map fun c => X - C c).prod.eval b = 0 ↔ b ∈ s := by
    simp [eval_multiset_prod, sub_eq_zero]
  refine (hf a).1 (eval_eq_zero_of_sum (fun P => ?_) hA)
  rw [sum_eval_eq_trace (A := A) (M := 1) (by simp [Charpoly.trace_pow_eq_sum_roots]),
    ← sum_eval_eq_trace (s := s) (by simp [hs])]
  exact Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun b hb => by simp [(hf b).2 hb])

end MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular
