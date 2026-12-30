import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.TateAlgebra
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {σ : Type}
  [Fintype σ] [DecidableEq σ]

theorem tateAlgebras_lemma12 (x y : K) (n : ℕ) :
    (x + y) ^ n / (n.factorial : K) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
      (x ^ q.1 / (q.1.factorial : K)) * (y ^ q.2 / (q.2.factorial : K)) := by
  rw [(Commute.all x y).add_pow', Finset.sum_div]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  subst hq
  have key : ((q.1 + q.2).factorial : K) =
      ((q.1 + q.2).choose q.1 : K) * (q.1.factorial * q.2.factorial) := by
    rw [Nat.choose_symm_add, ← mul_assoc]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial q.1 q.2).symm
  have h1 : (((q.1 + q.2).choose q.1 : ℕ) : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  rw [key, nsmul_eq_mul, mul_div_mul_left _ _ h1, div_mul_div_comm]

def tateAlgebrasDef3 (lam : σ → K) : MvPowerSeries σ K :=
  fun I => ∏ i, lam i ^ I i / ((I i).factorial : K)

theorem tateAlgebras_lemma19 (lam : σ → K) (I : σ →₀ ℕ) :
    MvPowerSeries.coeff I (tateAlgebrasDef3 lam) = ∏ i, lam i ^ I i / ((I i).factorial : K) := rfl

theorem tateAlgebras_lemma18 (lam mu : σ → K) :
    tateAlgebrasDef3 (lam + mu) = tateAlgebrasDef3 lam * tateAlgebrasDef3 mu := by
  classical
  ext J
  rw [coeff_mul, tateAlgebras_lemma19]
  simp_rw [Pi.add_apply, tateAlgebras_lemma12, Finset.prod_univ_sum, tateAlgebras_lemma19]
  refine Finset.sum_nbij' (fun x => (Finsupp.equivFunOnFinite.symm fun i => (x i).1,
      Finsupp.equivFunOnFinite.symm fun i => (x i).2)) (fun q i => (q.1 i, q.2 i))
      ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i
    simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hx i
  · intro q hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← hq]
    rfl
  · intro x _
    funext i
    simp
  · intro q _
    ext i <;> simp
  · intro x _
    simp [Finset.prod_mul_distrib]

theorem tateAlgebras_lemma24 : tateAlgebrasDef3 (0 : σ → K) = 1 := by
  classical
  ext J
  rw [tateAlgebras_lemma19, coeff_one]
  split_ifs with hJ
  · subst hJ; simp
  · obtain ⟨i, hi⟩ : ∃ i, J i ≠ 0 := by
      by_contra h
      exact hJ (Finsupp.ext fun i => by
        by_contra h'
        exact h ⟨i, h'⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

theorem tateAlgebras_lemma20 (lam : σ → K) : MvPowerSeries.constantCoeff (tateAlgebrasDef3 lam) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, tateAlgebras_lemma19]
  simp

theorem tateAlgebras_lemma23 (s : Finset σ) (f : σ → σ → K) :
    tateAlgebrasDef3 (∑ i ∈ s, f i) = ∏ i ∈ s, tateAlgebrasDef3 (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using tateAlgebras_lemma24
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, tateAlgebras_lemma18, ih]

theorem tateAlgebras_lemma31 (p : ℕ) [Fact p.Prime] : 0 < expConvergenceRadius p := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact Real.rpow_pos_of_pos this _

theorem tateAlgebras_lemma30 (p : ℕ) [Fact p.Prime] : expConvergenceRadius p ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine Real.rpow_le_one_of_one_le_of_nonpos hp1.le ?_
  rw [neg_div]
  exact neg_nonpos.mpr (div_nonneg zero_le_one (by linarith))

theorem tateAlgebras_lemma29 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) {m : ℕ}
    (hm : ¬ p ∣ m) : ‖(m : K)‖ = 1 := by
  have hpp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K m) ?_
  by_contra h
  rw [not_le] at h
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hpp).2 hm)
  have hC : (a : K) * (p : K) + (b : K) * (m : K) = 1 := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this
    exact this
  have h1 : ‖(a : K) * (p : K)‖ < 1 := by
    rw [norm_mul, hp]
    calc ‖(a : K)‖ * (p : ℝ)⁻¹ ≤ 1 * (p : ℝ)⁻¹ := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one K a
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ hp1
  have h2 : ‖(b : K) * (m : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(b : K)‖ * ‖(m : K)‖ ≤ 1 * ‖(m : K)‖ := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one K b
      _ < 1 := by rw [one_mul]; exact h
  have := IsUltrametricDist.norm_add_le_max ((a : K) * (p : K)) ((b : K) * (m : K))
  rw [hC, norm_one] at this
  exact absurd this (not_le.2 (max_lt h1 h2))

theorem tateAlgebras_lemma26 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ) (hn : 1 ≤ n) :
    expConvergenceRadius p ^ (n - 1) ≤ ‖((n.factorial : ℕ) : K)‖ := by
  have hpp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hdec := Nat.ordProj_mul_ordCompl_eq_self n.factorial p
  have hnd := Nat.not_dvd_ordCompl hpp hne
  have hv : n.factorial.factorization p = padicValNat p n.factorial :=
    Nat.factorization_def _ hpp
  have hnorm : ‖(n.factorial : K)‖ = (p : ℝ) ^ (-(padicValNat p n.factorial : ℝ)) := by
    conv_lhs => rw [← hdec]
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hp, tateAlgebras_lemma29 p hp hnd,
      mul_one, hv, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
  have hom : expConvergenceRadius p ^ (n - 1) = (p : ℝ) ^ (-((n - 1 : ℕ) : ℝ) / ((p : ℝ) - 1)) := by
    rw [expConvergenceRadius, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hnorm, hom]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := n) (by omega)
  have hle : (p - 1) * padicValNat p n.factorial ≤ n - 1 := by omega
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hpp.one_lt.le]; simp
  have hle' : ((p : ℝ) - 1) * (padicValNat p n.factorial : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [← hcast]; exact_mod_cast hle
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hpos]
  linarith

theorem tateAlgebras_lemma27 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ) :
    expConvergenceRadius p ^ n ≤ ‖((n.factorial : ℕ) : K)‖ := by
  rcases Nat.eq_zero_or_pos n with h0 | h1
  · subst h0; simp
  · exact (pow_le_pow_of_le_one (tateAlgebras_lemma31 p).le (tateAlgebras_lemma30 p) (Nat.sub_le n 1)).trans
      (tateAlgebras_lemma26 p hp n h1)

theorem tateAlgebras_lemma33 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) (x : K) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (m : ℕ) :
    ‖x ^ (m + 1) / ((m + 1).factorial : K)‖ * ρ ^ (m + 1) ≤
      ‖x‖ * ρ * (‖x‖ * ρ / expConvergenceRadius p) ^ m := by
  have hom := tateAlgebras_lemma31 p
  have ht : 0 ≤ ‖x‖ * ρ := mul_nonneg (norm_nonneg x) hρ
  have hf := tateAlgebras_lemma26 p hp (m + 1) (by omega)
  rw [Nat.add_sub_cancel] at hf
  calc ‖x ^ (m + 1) / ((m + 1).factorial : K)‖ * ρ ^ (m + 1)
      = (‖x‖ * ρ) ^ (m + 1) / ‖(((m + 1).factorial : ℕ) : K)‖ := by
        rw [norm_div, norm_pow, mul_pow]; ring
    _ ≤ (‖x‖ * ρ) ^ (m + 1) / expConvergenceRadius p ^ m :=
        div_le_div_of_nonneg_left (pow_nonneg ht _) (pow_pos hom m) hf
    _ = ‖x‖ * ρ * (‖x‖ * ρ / expConvergenceRadius p) ^ m := by rw [div_pow]; ring

theorem tateAlgebras_lemma34 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) (x : K) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (n : ℕ) :
    ‖x ^ n / (n.factorial : K)‖ * ρ ^ n ≤ (‖x‖ * ρ / expConvergenceRadius p) ^ n := by
  have hom := tateAlgebras_lemma31 p
  rcases n with _ | m
  · simp
  · have hq : 0 ≤ ‖x‖ * ρ / expConvergenceRadius p := div_nonneg (mul_nonneg (norm_nonneg x) hρ) hom.le
    calc ‖x ^ (m + 1) / ((m + 1).factorial : K)‖ * ρ ^ (m + 1)
        ≤ ‖x‖ * ρ * (‖x‖ * ρ / expConvergenceRadius p) ^ m := tateAlgebras_lemma33 p hp x hρ m
      _ = expConvergenceRadius p * (‖x‖ * ρ / expConvergenceRadius p) ^ (m + 1) := by
          rw [pow_succ]; field_simp
      _ ≤ 1 * (‖x‖ * ρ / expConvergenceRadius p) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (tateAlgebras_lemma30 p) (pow_nonneg hq _)
      _ = _ := one_mul _

theorem tateAlgebras_lemma32 {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Filter.Tendsto (fun I : σ →₀ ℕ => q ^ (∑ i, I i)) Filter.cofinite (nhds 0) := by
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).comp ?_
  rw [Filter.tendsto_atTop]
  intro N
  refine Filter.eventually_cofinite.mpr ((Set.finite_Iic
    (Finsupp.equivFunOnFinite.symm (fun _ : σ => N))).subset ?_)
  intro I hI
  simp only [Set.mem_ofPred_eq, not_le] at hI
  rw [Set.mem_Iic, Finsupp.le_def]
  intro i
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le (I j)) (Finset.mem_univ i)).trans hI.le

section Conv

variable (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) {r : σ → ℝ} (hr : ∀ i, 0 < r i)
include hp hr

theorem w16fa_norm_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    expConvergenceRadius p ^ (n - 1) ≤ ‖((n.factorial : ℕ) : K)‖ :=
  tateAlgebras_lemma26 p hp n hn

theorem tateAlgebras_lemma21 (lam : σ → K) (h : ∀ i, ‖lam i‖ * r i < expConvergenceRadius p) :
    MvPowerSeries.IsRestricted r (tateAlgebrasDef3 lam) := by
  have hom := tateAlgebras_lemma31 p
  set q : σ → ℝ := fun i => ‖lam i‖ * r i / expConvergenceRadius p with hqdef
  have hq0 : ∀ i, 0 ≤ q i := fun i => div_nonneg (mul_nonneg (norm_nonneg _) (hr i).le) hom.le
  have hq1 : ∀ i, q i < 1 := fun i => (div_lt_one hom).2 (h i)
  obtain ⟨Q, hQ0, hQ1, hqQ⟩ : ∃ Q : ℝ, 0 ≤ Q ∧ Q < 1 ∧ ∀ i, q i ≤ Q := by
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · exact ⟨0, le_rfl, one_pos, fun i => (IsEmpty.false i).elim⟩
    · obtain ⟨i0, hi0⟩ := Finite.exists_max q
      exact ⟨q i0, hq0 i0, hq1 i0, hi0⟩
  unfold MvPowerSeries.IsRestricted
  refine squeeze_zero (fun I => mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun i _ => pow_nonneg (hr i).le _)) (fun I => ?_)
    (tateAlgebras_lemma32 hQ0 hQ1)
  rw [tateAlgebras_lemma19, Finsupp.prod_fintype _ _ (fun i => pow_zero _), norm_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _)
    (pow_nonneg (hr i).le _)) (fun i _ => ?_)
  exact (tateAlgebras_lemma34 p hp (lam i) (hr i).le (I i)).trans
    (pow_le_pow_left₀ (hq0 i) (hqQ i) _)

theorem tateAlgebras_lemma22 (lam : σ → K) (h : ∀ i, ‖lam i‖ * r i < expConvergenceRadius p) (b : ℝ)
    (hb : ∀ i, ‖lam i‖ * r i ≤ b) (hb0 : 0 ≤ b) :
    ∀ I : σ →₀ ℕ, ‖MvPowerSeries.coeff I (tateAlgebrasDef3 lam - 1)‖ * I.prod (r · ^ ·) ≤ b := by
  classical
  have hom := tateAlgebras_lemma31 p
  intro I
  rw [map_sub, MvPowerSeries.coeff_one]
  split_ifs with hI
  · subst hI
    simp [tateAlgebras_lemma19, hb0]
  · rw [sub_zero, tateAlgebras_lemma19, norm_prod, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      ← Finset.prod_mul_distrib]
    obtain ⟨i, hi⟩ : ∃ i, I i ≠ 0 := by
      by_contra hc
      exact hI (Finsupp.ext fun i => by
        by_contra h'
        exact hc ⟨i, h'⟩)
    have hle1 : ∀ j, ‖lam j ^ I j / ((I j).factorial : K)‖ * r j ^ I j ≤ 1 := fun j =>
      (tateAlgebras_lemma34 p hp (lam j) (hr j).le (I j)).trans (pow_le_one₀
        (div_nonneg (mul_nonneg (norm_nonneg _) (hr j).le) hom.le) ((div_lt_one hom).2 (h j)).le)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    obtain ⟨m, hm⟩ : ∃ m, I i = m + 1 := Nat.exists_eq_succ_of_ne_zero hi
    have hti : ‖lam i ^ I i / ((I i).factorial : K)‖ * r i ^ I i ≤ b := by
      rw [hm]
      refine (tateAlgebras_lemma33 p hp (lam i) (hr i).le m).trans ?_
      have hq : ‖lam i‖ * r i / expConvergenceRadius p ≤ 1 := ((div_lt_one hom).2 (h i)).le
      calc ‖lam i‖ * r i * (‖lam i‖ * r i / expConvergenceRadius p) ^ m ≤ ‖lam i‖ * r i * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (div_nonneg (mul_nonneg (norm_nonneg _)
              (hr i).le) hom.le) hq) (mul_nonneg (norm_nonneg _) (hr i).le)
        _ ≤ b := by rw [mul_one]; exact hb i
    calc ‖lam i ^ I i / ((I i).factorial : K)‖ * r i ^ I i *
          ∏ j ∈ Finset.univ.erase i, ‖lam j ^ I j / ((I j).factorial : K)‖ * r j ^ I j
        ≤ b * 1 := mul_le_mul hti (Finset.prod_le_one₀ (fun j _ => mul_nonneg (norm_nonneg _)
            (pow_nonneg (hr j).le _)) fun j _ => hle1 j)
          (Finset.prod_nonneg fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg (hr j).le _)) hb0
      _ = b := mul_one b

end Conv

theorem tateAlgebras_lemma13 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {R : Type} [NormedCommRing R] [NormedAlgebra K R] [NormOneClass R] (y : R) (k : ℕ) :
    ‖((k.factorial : K)⁻¹) • y ^ k‖ ≤ (‖y‖ / expConvergenceRadius p) ^ k := by
  have hom := tateAlgebras_lemma31 p
  rw [norm_smul, norm_inv, div_pow, div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ (pow_pos hom k) (tateAlgebras_lemma27 p hp k)) (norm_pow_le y k)
    (norm_nonneg _) (inv_nonneg.2 (pow_pos hom k).le)

theorem tateAlgebras_lemma14 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {R : Type} [NormedCommRing R] [NormedAlgebra K R] [NormOneClass R] (y : R)
    (hy : ‖y‖ < expConvergenceRadius p) (m : ℕ) :
    ‖(((m + 1).factorial : K)⁻¹) • y ^ (m + 1)‖ ≤ ‖y‖ := by
  have hom := tateAlgebras_lemma31 p
  have hf := tateAlgebras_lemma26 (K := K) p hp (m + 1) (by omega)
  rw [Nat.add_sub_cancel] at hf
  have hq0 : 0 ≤ ‖y‖ / expConvergenceRadius p := div_nonneg (norm_nonneg y) hom.le
  have hq1 : ‖y‖ / expConvergenceRadius p ≤ 1 := ((div_lt_one hom).2 hy).le
  rw [norm_smul, norm_inv]
  calc ‖(((m + 1).factorial : ℕ) : K)‖⁻¹ * ‖y ^ (m + 1)‖
      ≤ (expConvergenceRadius p ^ m)⁻¹ * ‖y‖ ^ (m + 1) :=
        mul_le_mul (inv_anti₀ (pow_pos hom m) hf) (norm_pow_le y _) (norm_nonneg _)
          (inv_nonneg.2 (pow_pos hom m).le)
    _ = ‖y‖ * (‖y‖ / expConvergenceRadius p) ^ m := by rw [div_pow, pow_succ]; ring
    _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1) (norm_nonneg y)
    _ = ‖y‖ := mul_one _

theorem tateAlgebras_lemma7 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {R : Type} [NormedCommRing R] [NormedAlgebra K R] [NormOneClass R] (y : R)
    (hy : ‖y‖ < expConvergenceRadius p) :
    Summable fun k : ℕ => ‖((k.factorial : K)⁻¹) • y ^ k‖ := by
  have hom := tateAlgebras_lemma31 p
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) (tateAlgebras_lemma13 p hp y)
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg y) hom.le) ((div_lt_one hom).2 hy))

theorem tateAlgebras_lemma17 {R : Type} [CommRing R] (D : R →+ R)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) (y : R) (k : ℕ) :
    D (y ^ (k + 1)) = ((k + 1 : ℕ) : R) * (y ^ k * D y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, hD, ih]
    push_cast
    ring

section Banach

variable (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹)
  {R : Type} [NormedCommRing R] [NormedAlgebra K R] [IsUltrametricDist R] [NormOneClass R]
  [CompleteSpace R]

def tateAlgebrasDef1 (y : R) : R := ∑' k : ℕ, ((k.factorial : K)⁻¹) • y ^ k

include hp

theorem tateAlgebras_lemma10 (y : R) (hy : ‖y‖ < expConvergenceRadius p) :
    Summable fun k : ℕ => ((k.factorial : K)⁻¹) • y ^ k :=
  (tateAlgebras_lemma7 p hp y hy).of_norm

theorem tateAlgebras_lemma11 : tateAlgebrasDef1 (K := K) (0 : R) = 1 := by
  unfold tateAlgebrasDef1
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    rw [zero_pow hk, smul_zero]

theorem tateAlgebras_lemma1 (y z : R) (hy : ‖y‖ < expConvergenceRadius p) (hz : ‖z‖ < expConvergenceRadius p) :
    tateAlgebrasDef1 (K := K) (y + z) = tateAlgebrasDef1 (K := K) y * tateAlgebrasDef1 (K := K) z := by
  unfold tateAlgebrasDef1
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (tateAlgebras_lemma7 p hp y hy)
    (tateAlgebras_lemma7 p hp z hz)]
  refine tsum_congr fun n => ?_
  rw [(Commute.all y z).add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  subst hq
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  congr 1
  have key : ((q.1 + q.2).factorial : K) =
      ((q.1 + q.2).choose q.1 : K) * (q.1.factorial * q.2.factorial) := by
    rw [Nat.choose_symm_add, ← mul_assoc]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial q.1 q.2).symm
  have h1 : (((q.1 + q.2).choose q.1 : ℕ) : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  have h2 : ((q.1.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : ((q.2.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [key]
  field_simp

theorem tateAlgebras_lemma9 (y : R) (hy : ‖y‖ < expConvergenceRadius p) :
    ‖tateAlgebrasDef1 (K := K) y - 1‖ ≤ ‖y‖ := by
  have hs := tateAlgebras_lemma10 p hp y hy
  unfold tateAlgebrasDef1
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg y)
    fun k => tateAlgebras_lemma14 p hp y hy k

theorem tateAlgebras_lemma6 (y : R) (hy : ‖y‖ < expConvergenceRadius p) : ‖tateAlgebrasDef1 (K := K) y‖ = 1 := by
  have h1 : ‖tateAlgebrasDef1 (K := K) y - 1‖ < ‖(1 : R)‖ := by
    rw [norm_one]
    exact (tateAlgebras_lemma9 p hp y hy).trans_lt (hy.trans_le (tateAlgebras_lemma30 p))
  have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
  rw [sub_add_cancel, max_eq_right h1.le, norm_one] at h2
  exact h2

theorem tateAlgebras_lemma5 (y : R) (hy : ‖y‖ < expConvergenceRadius p) :
    tateAlgebrasDef1 (K := K) (-y) * tateAlgebrasDef1 (K := K) y = 1 := by
  rw [← tateAlgebras_lemma1 p hp (-y) y (by rwa [norm_neg]) hy, neg_add_cancel, tateAlgebras_lemma11 p hp]

theorem tateAlgebras_lemma4 {R' : Type} [NormedCommRing R'] [NormedAlgebra K R'] [IsUltrametricDist R']
    [NormOneClass R'] [CompleteSpace R'] (φ : R →+* R') (hφ : ∀ (c : K) (x : R), φ (c • x) = c • φ x)
    (hb : ∀ x, ‖φ x‖ ≤ ‖x‖) (y : R) (hy : ‖y‖ < expConvergenceRadius p) :
    φ (tateAlgebrasDef1 (K := K) y) = tateAlgebrasDef1 (K := K) (φ y) := by
  have hc : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun x => by rw [one_mul]; exact hb x
  have hs := (tateAlgebras_lemma10 p hp y hy).hasSum.map φ hc
  unfold tateAlgebrasDef1
  rw [← hs.tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Function.comp_apply, hφ, map_pow]

theorem tateAlgebras_lemma2 (D : R →+ R) (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (hDs : ∀ (c : K) (x : R), D (c • x) = c • D x) (Cd : ℝ) (hb : ∀ x, ‖D x‖ ≤ Cd * ‖x‖)
    (y : R) (hy : ‖y‖ < expConvergenceRadius p) :
    D (tateAlgebrasDef1 (K := K) y) = D y * tateAlgebrasDef1 (K := K) y := by
  have hc : Continuous D := AddMonoidHomClass.continuous_of_bound D Cd hb
  have hs := tateAlgebras_lemma10 p hp y hy
  have hm := hs.hasSum.map D hc
  have hD1 : D 1 = 0 := by
    have h := hD 1 1
    simp only [one_mul, mul_one] at h
    have h' : D 1 + D 1 = D 1 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h'
  unfold tateAlgebrasDef1
  rw [← hm.tsum_eq, hm.summable.tsum_eq_zero_add]
  have hterm : ∀ k : ℕ, (D ∘ fun k : ℕ => ((k.factorial : K)⁻¹) • y ^ k) (k + 1) =
      (((k.factorial : K)⁻¹) • y ^ k) * D y := by
    intro k
    simp only [Function.comp_apply]
    rw [hDs, tateAlgebras_lemma17 D hD y k, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      smul_mul_assoc]
    congr 1
    rw [Nat.factorial_succ]
    have h2 : ((k.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h3 : ((k + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast at h3 ⊢
    field_simp
  rw [tsum_congr hterm, hs.tsum_mul_right (D y)]
  simp only [Function.comp_apply, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    hD1, zero_add]
  exact mul_comm _ _

end Banach

theorem tateAlgebras_lemma25 (r : σ → ℝ) (i : σ) :
    MvPowerSeries.IsRestricted r (MvPowerSeries.X i : MvPowerSeries σ K) :=
  MvPowerSeries.isRestricted_monomial r _ _

def tateAlgebrasDef2 (r : σ → ℝ) (I : σ →₀ ℕ) : polyradiusTateAlgebra₂ K σ r →+ K where
  toFun f := MvPowerSeries.coeff I f.val
  map_zero' := by simp
  map_add' f g := by simp

theorem tateAlgebras_lemma15 (r : σ → ℝ) (I : σ →₀ ℕ) (f : polyradiusTateAlgebra₂ K σ r) :
    tateAlgebrasDef2 r I f = MvPowerSeries.coeff I f.val := rfl

theorem tateAlgebras_lemma16 {r : σ → ℝ} [posPolyradius r] (I : σ →₀ ℕ) :
    Continuous (tateAlgebrasDef2 (K := K) r I) := by
  have hr := posPolyradius.pos (r := r)
  have hpos : 0 < I.prod (r · ^ ·) := Finset.prod_pos fun i _ => pow_pos (hr i) _
  refine AddMonoidHomClass.continuous_of_bound _ ((I.prod (r · ^ ·))⁻¹) fun f => ?_
  have h := mvPowerSeriesGaussNorm_coeff_le hr f I
  rw [← polyradiusTateAlgebra₂.norm_def] at h
  rw [tateAlgebras_lemma15, inv_mul_eq_div, le_div_iff₀ hpos]
  exact h

theorem tateAlgebras_lemma28 {r : σ → ℝ} [posPolyradius r] (i : σ) (c : K) :
    ‖(polyradiusTateAlgebra₂.C c * polyradiusTateAlgebra₂.mk (MvPowerSeries.X i) (tateAlgebras_lemma25 r i) :
      polyradiusTateAlgebra₂ K σ r)‖ ≤ ‖c‖ * r i := by
  classical
  have hr := posPolyradius.pos (r := r)
  rw [polyradiusTateAlgebra₂.norm_def, polyradiusTateAlgebra₂.val_mul, polyradiusTateAlgebra₂.val_C, mvPowerSeriesGaussNorm_C_mul hr c]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  rw [mvPowerSeriesGaussNorm_le_iff hr _ (r i) (hr i).le]
  intro I
  rw [polyradiusTateAlgebra₂.val_mk, MvPowerSeries.coeff_X]
  split_ifs with hI
  · subst hI
    rw [norm_one, one_mul, Finsupp.prod_single_index (by simp), pow_one]
  · rw [norm_zero, zero_mul]
    exact (hr i).le

theorem tateAlgebras_lemma8 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) [CompleteSpace K]
    {r : σ → ℝ} [posPolyradius r] (i : σ) (c : K)
    (hc : ‖(polyradiusTateAlgebra₂.C c * polyradiusTateAlgebra₂.mk (MvPowerSeries.X i) (tateAlgebras_lemma25 r i) :
      polyradiusTateAlgebra₂ K σ r)‖ < expConvergenceRadius p) :
    (tateAlgebrasDef1 (K := K) (polyradiusTateAlgebra₂.C c * polyradiusTateAlgebra₂.mk (MvPowerSeries.X i)
      (tateAlgebras_lemma25 r i) : polyradiusTateAlgebra₂ K σ r)).val = tateAlgebrasDef3 (Pi.single i c) := by
  classical
  set z : polyradiusTateAlgebra₂ K σ r := polyradiusTateAlgebra₂.C c * polyradiusTateAlgebra₂.mk (MvPowerSeries.X i)
    (tateAlgebras_lemma25 r i) with hz
  have hzv : ∀ k : ℕ, (z ^ k).val =
      MvPowerSeries.C (c ^ k) * MvPowerSeries.monomial (Finsupp.single i k) 1 := by
    intro k
    rw [← polyradiusTateAlgebra₂.valHom_apply, map_pow, polyradiusTateAlgebra₂.valHom_apply, hz, polyradiusTateAlgebra₂.val_mul,
      polyradiusTateAlgebra₂.val_C, polyradiusTateAlgebra₂.val_mk, mul_pow, ← map_pow, MvPowerSeries.X_pow_eq]
  ext I
  have hsum := ((tateAlgebras_lemma10 p hp z hc).hasSum.map (tateAlgebrasDef2 r I)
    (tateAlgebras_lemma16 I)).tsum_eq
  rw [← tateAlgebras_lemma15, tateAlgebrasDef1, ← hsum]
  have hterm : ∀ k : ℕ, (tateAlgebrasDef2 r I ∘ fun k : ℕ => ((k.factorial : K)⁻¹) • z ^ k) k =
      (k.factorial : K)⁻¹ * (c ^ k * if I = Finsupp.single i k then 1 else 0) := by
    intro k
    rw [Function.comp_apply, tateAlgebras_lemma15, Algebra.smul_def, polyradiusTateAlgebra₂.algebraMap_eq,
      polyradiusTateAlgebra₂.val_mul, polyradiusTateAlgebra₂.val_C, hzv, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
  rw [tsum_congr hterm, tateAlgebras_lemma19]
  by_cases hI : ∃ m, I = Finsupp.single i m
  · obtain ⟨m, rfl⟩ := hI
    rw [tsum_eq_single m]
    · rw [if_pos rfl, mul_one, Fintype.prod_eq_single i]
      · rw [Pi.single_eq_same, Finsupp.single_eq_same, div_eq_mul_inv, mul_comm]
      · intro j hj
        simp [hj]
    · intro k hk
      rw [if_neg, mul_zero, mul_zero]
      intro h
      exact hk ((Finsupp.single_injective i) h).symm
  · push_neg at hI
    have hall : ∀ k : ℕ,
        (k.factorial : K)⁻¹ * (c ^ k * if I = Finsupp.single i k then 1 else 0) = 0 :=
      fun k => by rw [if_neg (hI k), mul_zero, mul_zero]
    rw [tsum_congr hall, tsum_zero]
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ I j ≠ 0 := by
      by_contra h
      push_neg at h
      apply hI (I i)
      ext j
      by_cases hji : j = i
      · subst hji
        simp
      · rw [h j hji]
        simp [hji]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Pi.single_apply, if_neg hji, zero_pow hj, zero_div]

theorem tateAlgebras_lemma3 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) [CompleteSpace K]
    {r : σ → ℝ} [posPolyradius r] (lam : σ → K) (h : ∀ i, ‖lam i‖ * r i < expConvergenceRadius p)
    (y : polyradiusTateAlgebra₂ K σ r) (hy : y.val = ∑ i, MvPowerSeries.C (lam i) * MvPowerSeries.X i)
    (hyn : ‖y‖ < expConvergenceRadius p) :
    (tateAlgebrasDef1 (K := K) y).val = tateAlgebrasDef3 lam := by
  classical
  set yi : σ → polyradiusTateAlgebra₂ K σ r := fun i => polyradiusTateAlgebra₂.C (lam i) *
    polyradiusTateAlgebra₂.mk (MvPowerSeries.X i) (tateAlgebras_lemma25 r i) with hyi_def
  have hyi : ∀ i, ‖yi i‖ < expConvergenceRadius p := fun i => (tateAlgebras_lemma28 i (lam i)).trans_lt (h i)
  have hysum : y = ∑ i, yi i := by
    apply polyradiusTateAlgebra₂.ext
    rw [hy, ← polyradiusTateAlgebra₂.valHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [yi]
  have key : ∀ s : Finset σ, ‖∑ i ∈ s, yi i‖ < expConvergenceRadius p ∧
      tateAlgebrasDef1 (K := K) (∑ i ∈ s, yi i) = ∏ i ∈ s, tateAlgebrasDef1 (K := K) (yi i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using tateAlgebras_lemma31 p, by simpa using tateAlgebras_lemma11 p hp⟩
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hyi j) ih.1), ?_⟩
      rw [tateAlgebras_lemma1 p hp _ _ (hyi j) ih.1, ih.2]
  have hlam : lam = ∑ i, Pi.single i (lam i) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hysum, (key Finset.univ).2, ← polyradiusTateAlgebra₂.valHom_apply, map_prod]
  conv_rhs => rw [hlam, tateAlgebras_lemma23]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [polyradiusTateAlgebra₂.valHom_apply]
  exact tateAlgebras_lemma8 p hp i (lam i) (hyi i)

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
