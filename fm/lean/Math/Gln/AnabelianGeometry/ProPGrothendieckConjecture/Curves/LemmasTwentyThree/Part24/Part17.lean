import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open MvPolynomial
theorem ringEquiv_pow_apply_eq_of_fixed {k : Type} [Field k] {τ : k ≃+* k} {c : k} (h : τ c = c) (j : ℕ) : (τ ^ j) c = c := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, RingAut.mul_apply, h, ih]
theorem exists_pow_ringEquiv_fixes_finset {p : ℕ} (hp : p.Prime) {k : Type} [Field k] (hk : ∀ c : k, ∃ n ≠ 0, c ^ p ^ n = c) (σ : k ≃+* k) (T : Finset k) : ∃ N ≠ 0, ∀ c ∈ T, (σ ^ N) c = c := by
  classical
  have one : ∀ c : k, ∃ N ≠ 0, (σ ^ N) c = c := fun c => by
    obtain ⟨n, n0, e⟩ := hk c
    have fin : {y : k | y ^ p ^ n = y}.Finite := (Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_pow_sub_X_ne_zero k n0 hp.one_lt)).subset fun y hy => by
      simp [Polynomial.IsRoot, sub_eq_zero, (hy : y ^ p ^ n = y)]
    have := fin.to_subtype
    obtain ⟨a, b, ab, eq⟩ := Finite.exists_ne_map_eq_of_infinite fun j : ℕ => (⟨(σ ^ j) c, by show _ ^ _ = _; rw [← map_pow, e]⟩ : {y : k | y ^ p ^ n = y})
    have eq' : (σ ^ a) c = (σ ^ b) c := congrArg Subtype.val eq
    have main : ∀ a b : ℕ, a < b → (σ ^ a) c = (σ ^ b) c → ∃ N ≠ 0, (σ ^ N) c = c := fun a b lt q =>
      ⟨b - a, by omega, (σ ^ a).injective (by rw [← RingAut.mul_apply, ← pow_add, Nat.add_sub_cancel' lt.le, q])⟩
    rcases lt_or_gt_of_ne ab with l | l
    exacts [main a b l eq', main b a l eq'.symm]
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert c T _ ih =>
    obtain ⟨N, N0, hN⟩ := one c
    obtain ⟨M, M0, hM⟩ := ih
    refine ⟨N * M, mul_ne_zero N0 M0, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [pow_mul]; exact ringEquiv_pow_apply_eq_of_fixed hN M
    · rw [mul_comm, pow_mul]; exact ringEquiv_pow_apply_eq_of_fixed (hM y hy) N
theorem aeval_ratios_map_eq_zero {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ} (m : Fin n → E) (i₀ : Fin n) (h0 : m i₀ ≠ 0) (σ : k →+* k)
    (h : ∀ e (H : MvPolynomial (Fin n) k), H.IsHomogeneous e → aeval m H = 0 → aeval m (map σ H) = 0) (P : MvPolynomial (Fin n) k)
    (z : aeval (fun i => m i / m i₀) P = 0) : aeval (fun i => m i / m i₀) (map σ P) = 0 := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, ∀ d ∈ P.support, d.degree ≤ D := ⟨P.support.sup fun d => d.degree, fun d hd => Finset.le_sup (f := fun d : Fin n →₀ ℕ => d.degree) hd⟩
  have key : ∀ c : (Fin n →₀ ℕ) → k, aeval m (∑ d ∈ P.support, monomial (d + Finsupp.single i₀ (D - d.degree)) (c d)) =
      m i₀ ^ D * aeval (fun i => m i / m i₀) (∑ d ∈ P.support, monomial d (c d)) := fun c => by
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), Finsupp.prod_single_index (h := fun i k => m i ^ k) (pow_zero _)]
    have : d.prod (fun i k => m i ^ k) = m i₀ ^ d.degree * d.prod fun i k => (m i / m i₀) ^ k := by
      rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← mul_pow, mul_div_cancel₀ _ h0]
    rw [this]
    conv_rhs => rw [← Nat.add_sub_cancel' (hD d hd), pow_add]
    ring
  have hh : ∀ c : (Fin n →₀ ℕ) → k, (∑ d ∈ P.support, monomial (d + Finsupp.single i₀ (D - d.degree)) (c d)).IsHomogeneous D := fun c =>
    IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ (by rw [map_add, Finsupp.degree_single, Nat.add_sub_cancel' (hD d hd)])
  have e1 : ∑ d ∈ P.support, monomial d (coeff d P) = P := support_sum_monomial_coeff P
  have e2 : map σ P = ∑ d ∈ P.support, monomial d (σ (coeff d P)) := by
    conv_lhs => rw [← e1]
    simp only [map_sum, map_monomial]
  have a1 := key fun d => coeff d P
  rw [e1, z, mul_zero] at a1
  have a2 := h D _ (hh _) a1
  simp only [map_sum, map_monomial] at a2
  have a3 := key fun d => σ (coeff d P)
  simp only [map_sum] at a3
  rw [a2] at a3
  rw [e2, map_sum]
  exact (mul_eq_zero.1 a3.symm).resolve_left (pow_ne_zero _ h0)
end ProPGrothendieck.CurveTowers.W
