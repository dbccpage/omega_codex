import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.Statement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem norm_frobenius_add_sub_le {p : ℕ} (hp : p.Prime) {N : ℝ} (x y : CC) (hx : ‖x‖ ≤ N) (hy : ‖y‖ ≤ N) :
    ‖(x + y) ^ p - x ^ p - y ^ p‖ ≤ ‖(p : CC)‖ * N ^ p := by
  have hN : 0 ≤ N := (norm_nonneg x).trans hx
  rw [add_pow_prime_eq' hp (x := x) (y := y)]
  have e : x ^ p + y ^ p + (p : CC) * ∑ k ∈ Finset.Ioo 0 p,
      x ^ k * y ^ (p - k) * ((p.choose k / p : ℕ) : CC) - x ^ p - y ^ p =
      (p : CC) * ∑ k ∈ Finset.Ioo 0 p, x ^ k * y ^ (p - k) * ((p.choose k / p : ℕ) : CC) := by
    ring
  rw [e, norm_mul]
  gcongr
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hN p)
  intro k hk
  have hk' : k ≤ p := (Finset.mem_Ioo.1 hk).2.le
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖x‖ ^ k * ‖y‖ ^ (p - k) * ‖((p.choose k / p : ℕ) : CC)‖ ≤ N ^ k * N ^ (p - k) * 1 := by
        gcongr
        exact IsUltrametricDist.norm_natCast_le_one CC _
    _ = N ^ p := by rw [mul_one, ← pow_add, Nat.add_sub_cancel' hk']

theorem norm_frobenius_sum_sub_le {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → CC) {N : ℝ}
    (hN : 0 ≤ N) (hf : ∀ i ∈ s, ‖f i‖ ≤ N) :
    ‖(∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p‖ ≤ ‖(p : CC)‖ * N ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_pow hp.ne_zero, sub_zero, norm_zero]
    positivity
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hS : ‖∑ i ∈ s, f i‖ ≤ N :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hN
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 := norm_frobenius_add_sub_le hp (f a) (∑ i ∈ s, f i) (hf a (Finset.mem_insert_self a s)) hS
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have e : (f a + ∑ i ∈ s, f i) ^ p - (f a ^ p + ∑ i ∈ s, f i ^ p) =
        ((f a + ∑ i ∈ s, f i) ^ p - f a ^ p - (∑ i ∈ s, f i) ^ p) +
          ((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

variable {p : ℕ} [Fact p.Prime]

theorem gaussField_norm_variable_eq_one (S : gaussFieldSetting p CC) (i : Fin S.g) : ‖S.y i‖ = 1 := by
  have h := S.gauss (MvPolynomial.X i)
  rw [MvPolynomial.eval₂_X] at h
  rw [h]
  unfold mvPolynomialGaussNorm
  simp [MvPolynomial.support_X, MvPolynomial.coeff_X]

theorem norm_gaussVariableRoot_eq_one (S : gaussFieldSetting p CC) {r : Fin S.g → ℕ → CC} (hr : isGaussVariableRootSystem S r)
    (i : Fin S.g) (m : ℕ) : ‖r i m‖ = 1 := by
  have hp := (Fact.out : p.Prime)
  induction m with
  | zero => rw [(hr i).1]; exact gaussField_norm_variable_eq_one S i
  | succ m ih =>
    have h := (hr i).2 m
    have h' : ‖r i (m + 1)‖ ^ p = 1 := by rw [← norm_pow, h, ih]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 h'

def coeffPowMvPolynomial {σ R : Type*} [CommSemiring R] (p : ℕ) (_hp : p ≠ 0) (P : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d ^ p)

theorem coeffPowMvPolynomial_coeff {σ R : Type*} [CommSemiring R] (p : ℕ) (hp : p ≠ 0)
    (P : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (coeffPowMvPolynomial p hp P).coeff d = P.coeff d ^ p := by
  classical
  unfold coeffPowMvPolynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, zero_pow hp]

theorem coeffPowMvPolynomial_support {σ R : Type*} [CommSemiring R] (p : ℕ) (hp : p ≠ 0)
    (P : MvPolynomial σ R) : (coeffPowMvPolynomial p hp P).support ⊆ P.support := by
  intro d hd
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [coeffPowMvPolynomial_coeff] at hd
  intro h0
  apply hd
  rw [h0, zero_pow hp]

theorem sup_nnnorm_coeff_eq_of_support_subset {C' : Subfield CC} {g : ℕ} (P : MvPolynomial (Fin g) C')
    (T : Finset (Fin g →₀ ℕ)) (hT : P.support ⊆ T) :
    P.support.sup (fun e => ‖((P.coeff e : C') : CC)‖₊) =
      T.sup (fun e => ‖((P.coeff e : C') : CC)‖₊) := by
  classical
  apply le_antisymm (Finset.sup_mono hT)
  apply Finset.sup_le
  intro e _
  by_cases h : e ∈ P.support
  · exact Finset.le_sup (f := fun e => ‖((P.coeff e : C') : CC)‖₊) h
  · rw [MvPolynomial.notMem_support_iff.1 h]
    simp

theorem gaussPropertyAllLevelsAt_thm (S : gaussFieldSetting p CC) : gaussPropertyAllLevelsAt S := by
  classical
  have hp := (Fact.out : p.Prime)
  intro r hr m
  induction m with
  | zero =>
    intro P
    have e : (fun i => r i 0) = S.y := funext fun i => (hr i).1
    rw [e]
    exact S.gauss P
  | succ m ih =>
    intro P
    set N : ℝ := mvPolynomialGaussNorm P with hNdef
    have hN0 : 0 ≤ N := by rw [hNdef]; unfold mvPolynomialGaussNorm; exact NNReal.coe_nonneg _
    set f : (Fin S.g →₀ ℕ) → CC := fun d =>
      ((P.coeff d : S.C') : CC) * ∏ i, r i (m + 1) ^ d i with hf
    have hcoef : ∀ d, ‖((P.coeff d : S.C') : CC)‖ ≤ N := by
      intro d
      by_cases h : d ∈ P.support
      · rw [hNdef]; unfold mvPolynomialGaussNorm
        have := Finset.le_sup (f := fun e => ‖((P.coeff e : S.C') : CC)‖₊) h
        exact_mod_cast this
      · rw [MvPolynomial.notMem_support_iff.1 h]; simpa using hN0
    have hprod : ∀ (n : ℕ) (d : Fin S.g →₀ ℕ), ‖∏ i, r i n ^ d i‖ = 1 := by
      intro n d
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro i _
      rw [norm_pow, norm_gaussVariableRoot_eq_one S hr i n, one_pow]
    have hfN : ∀ d, ‖f d‖ ≤ N := by
      intro d
      rw [hf, norm_mul, hprod, mul_one]
      exact hcoef d
    have hA : MvPolynomial.eval₂ S.C'.subtype (fun i => r i (m + 1)) P =
        ∑ d ∈ P.support, f d := by
      rw [MvPolynomial.eval₂_eq']
      rfl
    have hB : MvPolynomial.eval₂ S.C'.subtype (fun i => r i m) (coeffPowMvPolynomial p hp.ne_zero P) =
        ∑ d ∈ P.support, f d ^ p := by
      rw [MvPolynomial.eval₂_eq']
      rw [Finset.sum_subset (coeffPowMvPolynomial_support p hp.ne_zero P)]
      · apply Finset.sum_congr rfl
        intro d _
        rw [hf, coeffPowMvPolynomial_coeff, mul_pow, ← Finset.prod_pow, map_pow]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        rw [← pow_mul, mul_comm, pow_mul, (hr i).2 m]
      · intro d _ hd
        rw [MvPolynomial.notMem_support_iff.1 hd]
        simp
    have hgn : mvPolynomialGaussNorm (coeffPowMvPolynomial p hp.ne_zero P) = N ^ p := by
      rw [hNdef]
      unfold mvPolynomialGaussNorm
      rw [sup_nnnorm_coeff_eq_of_support_subset _ P.support (coeffPowMvPolynomial_support p hp.ne_zero P)]
      have e1 : (fun e => ‖(((coeffPowMvPolynomial p hp.ne_zero P).coeff e : S.C') : CC)‖₊) =
          (fun x : NNReal => x ^ p) ∘ (fun e => ‖((P.coeff e : S.C') : CC)‖₊) := by
        funext e
        simp [coeffPowMvPolynomial_coeff]
      rw [e1, ← Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x : NNReal => x ^ p)
        (fun a b (h : a ≤ b) => pow_le_pow_left₀ (show (0 : NNReal) ≤ a from bot_le) h p)
        (by simp [hp.ne_zero])]
      simp
    have hBn : ‖∑ d ∈ P.support, f d ^ p‖ = N ^ p := by
      rw [← hB, ih, hgn]
    have hAN : ‖∑ d ∈ P.support, f d‖ ≤ N :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hN0 (fun d _ => hfN d)
    have hfr := norm_frobenius_sum_sub_le hp P.support f hN0 (fun d _ => hfN d)
    rw [hA]
    rcases hN0.lt_or_eq with hpos | hzero
    · have hp1 : ‖(p : CC)‖ < 1 := by
        rw [S.norm_p]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
      have hlt : ‖(∑ d ∈ P.support, f d) ^ p - ∑ d ∈ P.support, f d ^ p‖ <
          ‖∑ d ∈ P.support, f d ^ p‖ := by
        rw [hBn]
        calc _ ≤ ‖(p : CC)‖ * N ^ p := hfr
          _ < 1 * N ^ p := by gcongr
          _ = N ^ p := one_mul _
      have heq : ‖(∑ d ∈ P.support, f d) ^ p‖ = ‖∑ d ∈ P.support, f d ^ p‖ := by
        have e2 : (∑ d ∈ P.support, f d) ^ p = ∑ d ∈ P.support, f d ^ p +
            ((∑ d ∈ P.support, f d) ^ p - ∑ d ∈ P.support, f d ^ p) := by ring
        rw [e2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
          max_eq_left hlt.le]
      rw [norm_pow, hBn] at heq
      exact (pow_left_inj₀ (norm_nonneg _) hN0 hp.ne_zero).1 heq
    · rw [← hzero] at hAN ⊢
      exact le_antisymm hAN (norm_nonneg _)

theorem gaussPropertyAllLevels_thm : gaussPropertyAllLevels.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact gaussPropertyAllLevelsAt_thm S

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
