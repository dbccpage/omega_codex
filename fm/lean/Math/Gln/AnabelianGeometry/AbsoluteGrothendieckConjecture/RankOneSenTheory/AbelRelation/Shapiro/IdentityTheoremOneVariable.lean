import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.FourierAnalysis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.CyclotomicCharacterSurjective

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.SenOperatorRankOne.Stmt Filter Topology Polynomial

variable {p : ℕ} [Fact p.Prime]

def evalOneVarPadicSeries (t : ℂ_[p]) (F : PowerSeries ℤ_[p]) : ℂ_[p] :=
  ∑' m : ℕ, (rankOneBaseCp p).ι (PowerSeries.coeff m F) * t ^ m

theorem evalOneVarPadicSeries_term_le (t : ℂ_[p]) (F : PowerSeries ℤ_[p]) (m : ℕ) :
    ‖(rankOneBaseCp p).ι (PowerSeries.coeff m F) * t ^ m‖ ≤ ‖t‖ ^ m := by
  rw [norm_mul, norm_pow, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]
  calc ‖PowerSeries.coeff m F‖ * ‖t‖ ^ m ≤ 1 * ‖t‖ ^ m :=
        mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (pow_nonneg (norm_nonneg _) _)
    _ = ‖t‖ ^ m := one_mul _

theorem evalOneVarPadicSeries_summable {t : ℂ_[p]} (ht : ‖t‖ < 1) (F : PowerSeries ℤ_[p]) :
    Summable fun m => ‖(rankOneBaseCp p).ι (PowerSeries.coeff m F) * t ^ m‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (evalOneVarPadicSeries_term_le t F)
    (summable_geometric_of_lt_one (norm_nonneg _) ht)

theorem evalOneVarPadicSeries_mul {t : ℂ_[p]} (ht : ‖t‖ < 1) (F G : PowerSeries ℤ_[p]) :
    evalOneVarPadicSeries t (F * G) = evalOneVarPadicSeries t F * evalOneVarPadicSeries t G := by
  unfold evalOneVarPadicSeries
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (evalOneVarPadicSeries_summable ht F)
    (evalOneVarPadicSeries_summable ht G)]
  refine tsum_congr fun m => ?_
  rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [map_mul, ← hx, pow_add]
  ring

theorem evalOneVarPadicSeries_add {t : ℂ_[p]} (ht : ‖t‖ < 1) (F G : PowerSeries ℤ_[p]) :
    evalOneVarPadicSeries t (F + G) = evalOneVarPadicSeries t F + evalOneVarPadicSeries t G := by
  unfold evalOneVarPadicSeries
  rw [← (evalOneVarPadicSeries_summable ht F).of_norm.tsum_add (evalOneVarPadicSeries_summable ht G).of_norm]
  refine tsum_congr fun m => ?_
  rw [map_add, map_add, add_mul]

theorem evalOneVarPadicSeries_poly (t : ℂ_[p]) (P : ℤ_[p][X]) :
    evalOneVarPadicSeries t (P : PowerSeries ℤ_[p]) = (P.map (rankOneBaseCp p).ι).eval t := by
  unfold evalOneVarPadicSeries
  rw [tsum_eq_sum (s := Finset.range (P.natDegree + 1)) (fun m hm => by
      rw [Finset.mem_range, not_lt] at hm
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero,
        zero_mul]),
    Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (Polynomial.natDegree_map_le) (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_coe, Polynomial.coeff_map]

def torsionPolynomial₂ (n : ℕ) : ℤ_[p][X] := (X + 1) ^ (p ^ n) - 1

theorem torsionPolynomial₂_natDegree (n : ℕ) : (torsionPolynomial₂ (p := p) n).natDegree = p ^ n := by
  unfold torsionPolynomial₂
  have h1 : ((X + 1 : ℤ_[p][X]) ^ (p ^ n)).natDegree = p ^ n := by
    have : (X + 1 : ℤ_[p][X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ_[p])
    rw [natDegree_pow, this, mul_one]
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h1, natDegree_one]; exact Nat.pos_of_ne_zero (prime_pow_ne_zero n)), h1]

theorem torsionPolynomial₂_coeff (n k : ℕ) (hk : k < p ^ n) :
    (torsionPolynomial₂ (p := p) n).coeff k = if k = 0 then 0 else ((p ^ n).choose k : ℤ_[p]) := by
  unfold torsionPolynomial₂
  rw [coeff_sub, coeff_X_add_one_pow, coeff_one]
  by_cases h0 : k = 0
  · subst h0
    simp
  · simp [h0]

theorem torsionPolynomial₂_dist (n : ℕ) :
    (torsionPolynomial₂ (p := p) n).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  refine ⟨⟨fun {k} hk => ?_⟩, ?_⟩
  · rw [torsionPolynomial₂_natDegree] at hk
    rw [torsionPolynomial₂_coeff n k hk, PadicInt.maximalIdeal_eq_span_p]
    split_ifs with h0
    · exact Ideal.zero_mem _
    · obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_pow h0 (Nat.ne_of_lt hk)
      rw [hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · unfold torsionPolynomial₂
    refine Monic.sub_of_left ((monic_X_add_C 1).pow _) ?_
    have : (X + 1 : ℤ_[p][X]).degree = 1 := by simpa using degree_X_add_C (1 : ℤ_[p])
    rw [degree_one, degree_pow, this, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.pos_of_ne_zero (prime_pow_ne_zero n)

theorem eq_zero_of_evalOneVarPadicSeries_torsion (F : PowerSeries ℤ_[p])
    (hF : ∀ (n : ℕ) (t : ℂ_[p]), (1 + t) ^ (p ^ n) = 1 → evalOneVarPadicSeries t F = 0) : F = 0 := by
  classical
  have hdiv : ∀ n, ∃ q : PowerSeries ℤ_[p], F = (torsionPolynomial₂ (p := p) n : PowerSeries ℤ_[p]) * q := by
    intro n
    have hD := torsionPolynomial₂_dist (p := p) n
    have hW := hD.isWeierstrassDivisorAt'
    have hdm := hW.isWeierstrassDivisionAt_div_mod F
    set q := hW.div F
    set r := hW.mod F
    have hord : (((torsionPolynomial₂ (p := p) n : PowerSeries ℤ_[p])).map
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p]))).order.toNat = p ^ n := by
      have hnm : PowerSeries.constantCoeff (1 : PowerSeries ℤ_[p]) ∉
          IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [PowerSeries.constantCoeff_one]
        exact IsLocalRing.notMem_maximalIdeal.2 isUnit_one
      have := hD.coe_natDegree_eq_order_map (torsionPolynomial₂ (p := p) n : PowerSeries ℤ_[p]) 1
        hnm (mul_one _).symm
      rw [← this, torsionPolynomial₂_natDegree, ENat.toNat_natCast]
    have hdeg := hdm.degree_lt
    rw [hord] at hdeg
    obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.exists_isPrimitiveRoot_prime_pow₃ (p := p) n
    have hr0 : r = 0 := by
      have hinj : Function.Injective (fun k : Fin (p ^ n) => ζ ^ (k : ℕ) - 1) := by
        intro a b hab
        simp only [sub_left_inj] at hab
        exact Fin.ext (hζ.pow_inj a.2 b.2 hab)
      have hmap : r.map (rankOneBaseCp p).ι = 0 := by
        refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj (fun k => ?_) ?_
        · have ht : (1 + (ζ ^ (k : ℕ) - 1)) ^ (p ^ n) = 1 := by
            rw [add_sub_cancel, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
          have hnorm : ‖ζ ^ (k : ℕ) - 1‖ < 1 := by
            have := AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_sub_one_lt_one_of_pow_prime_pow_eq_one₂ n (1 + (ζ ^ (k : ℕ) - 1)) ht
            rwa [add_sub_cancel_left] at this
          have h1 := hF n _ ht
          rw [hdm.eq_mul_add, evalOneVarPadicSeries_add hnorm, evalOneVarPadicSeries_mul hnorm, evalOneVarPadicSeries_poly,
            evalOneVarPadicSeries_poly] at h1
          have hom : ((torsionPolynomial₂ (p := p) n).map (rankOneBaseCp p).ι).eval (ζ ^ (k : ℕ) - 1) = 0 := by
            unfold torsionPolynomial₂
            simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
              Polynomial.map_one, eval_sub, eval_pow, eval_add, eval_X, eval_one, sub_add_cancel]
            rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
          rw [hom, zero_mul, zero_add] at h1
          exact h1
        · rw [Fintype.card_fin]
          calc (r.map (rankOneBaseCp p).ι).natDegree ≤ r.natDegree := natDegree_map_le
            _ < p ^ n := by
              by_cases hr : r = 0
              · rw [hr, natDegree_zero]; exact Nat.pos_of_ne_zero (prime_pow_ne_zero n)
              · rw [degree_eq_natDegree hr] at hdeg
                exact_mod_cast hdeg
      exact Polynomial.map_injective _ ((AddMonoidHomClass.isometry_of_norm (rankOneBaseCp p).ι AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe).injective) (by rw [hmap, Polynomial.map_zero])
    refine ⟨q, ?_⟩
    rw [hdm.eq_mul_add]
    show _ * q + ((r : ℤ_[p][X]) : PowerSeries ℤ_[p]) = _
    rw [hr0, Polynomial.coe_zero, add_zero]
  ext m
  rw [map_zero]
  by_contra hm
  have hfac : (m.factorial : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hpos : 0 < ‖PowerSeries.coeff m F‖ * ‖(m.factorial : ℤ_[p])‖ :=
    mul_pos (norm_pos_iff.2 hm) (norm_pos_iff.2 hfac)
  obtain ⟨n0, hn0⟩ := PadicInt.exists_pow_neg_lt p hpos
  set n := max n0 (m + 1) with hn
  have hmn : m < p ^ n := by
    calc m < m + 1 := Nat.lt_succ_self m
      _ ≤ n := le_max_right _ _
      _ < p ^ n := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  obtain ⟨q, hq⟩ := hdiv n
  have hbound : ‖PowerSeries.coeff m F‖ * ‖(m.factorial : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [hq, PowerSeries.coeff_mul]
    have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal m,
        ‖PowerSeries.coeff x.1 (torsionPolynomial₂ (p := p) n : PowerSeries ℤ_[p]) *
          PowerSeries.coeff x.2 q‖ * ‖(m.factorial : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
      intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hx1 : x.1 < p ^ n := by omega
      rw [Polynomial.coeff_coe, torsionPolynomial₂_coeff n x.1 hx1, norm_mul]
      split_ifs with h0
      · simp only [norm_zero, zero_mul]
        exact zpow_nonneg (Nat.cast_nonneg _) _
      ·
        have hid : (p ^ n).choose x.1 * x.1 = p ^ n * (p ^ n - 1).choose (x.1 - 1) := by
          have := Nat.add_one_mul_choose_eq (p ^ n - 1) (x.1 - 1)
          rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (prime_pow_ne_zero n)),
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)] at this
          exact this.symm
        have hdvd : x.1 ∣ m.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero h0) (by omega)
        obtain ⟨c, hc⟩ := hdvd
        have hfx : ‖(m.factorial : ℤ_[p])‖ ≤ ‖(x.1 : ℤ_[p])‖ := by
          rw [hc, Nat.cast_mul, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
        have hk : ‖((p ^ n).choose x.1 : ℤ_[p])‖ * ‖(x.1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
          rw [← norm_mul, ← Nat.cast_mul, hid, Nat.cast_mul, norm_mul, Nat.cast_pow,
            PadicInt.norm_p_pow]
          exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg _) _) (PadicInt.norm_le_one _)
        calc ‖((p ^ n).choose x.1 : ℤ_[p])‖ * ‖PowerSeries.coeff x.2 q‖ * ‖(m.factorial : ℤ_[p])‖
            ≤ ‖((p ^ n).choose x.1 : ℤ_[p])‖ * 1 * ‖(x.1 : ℤ_[p])‖ := by
              gcongr
              exact PadicInt.norm_le_one _
          _ ≤ (p : ℝ) ^ (-(n : ℤ)) := by rw [mul_one]; exact hk
    have hs := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (s := Finset.HasAntidiagonal.antidiagonal m)
      (f := fun x => PowerSeries.coeff x.1 (torsionPolynomial₂ (p := p) n : PowerSeries ℤ_[p]) *
        PowerSeries.coeff x.2 q)
      (div_nonneg (zpow_nonneg (Nat.cast_nonneg p) _) (norm_nonneg (m.factorial : ℤ_[p])))
      (fun x hx => by
        rw [le_div_iff₀ (norm_pos_iff.2 hfac)]
        exact hterm x hx)
    rwa [le_div_iff₀ (norm_pos_iff.2 hfac)] at hs
  have hle : (p : ℝ) ^ (-(n : ℤ)) ≤ (p : ℝ) ^ (-(n0 : ℤ)) := by
    apply zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have : n0 ≤ n := le_max_left _ _
    omega
  linarith

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
