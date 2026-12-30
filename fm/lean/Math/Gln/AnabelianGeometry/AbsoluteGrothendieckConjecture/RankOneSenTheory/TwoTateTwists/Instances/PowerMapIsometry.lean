import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem zero_lt_levelRadius (n : ℕ) : 0 < torsionPointRadius p n :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) n)).1

theorem one_gt_levelRadius (n : ℕ) : torsionPointRadius p n < 1 :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) n)).2

theorem levelRadius_pow_prime_pow_sub {m n : ℕ} (h : m ≤ n) : torsionPointRadius p n ^ (p ^ (n - m)) = torsionPointRadius p m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  unfold torsionPointRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  congr 1
  simp only [Nat.add_sub_cancel_left, Nat.cast_pow]
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) ≠ 0 := by linarith
  rw [show m + k + 1 = (m + 1) + k by ring, pow_add]
  field_simp

theorem inv_lt_rho (hp3 : 3 ≤ p) (m : ℕ) : (p : ℝ)⁻¹ < torsionPointRadius p m := by
  have hp : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  unfold torsionPointRadius
  rw [← Real.rpow_neg_one]
  apply Real.rpow_lt_rpow_of_exponent_lt (by linarith)
  have hD : 1 < (p : ℝ) ^ (m + 1) * ((p : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ (m + 1) := one_le_pow₀ (by linarith)
    nlinarith
  rw [neg_div, neg_lt_neg_iff, div_lt_one (by linarith)]
  exact hD

theorem padicComplex_norm_prime_eq_inv₄ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]

theorem padicComplex_norm_choose_prime_pow_le (k t : ℕ) (h0 : 0 < t) (hlt : t < p ^ k) :
    ‖((p ^ k).choose t : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_pow (Fact.out : p.Prime) (k := t) (n := k) (by omega) (by omega)
  rw [hc, Nat.cast_mul, norm_mul, padicComplex_norm_prime_eq_inv₄]
  calc (p : ℝ)⁻¹ * ‖(c : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one ℂ_[p] c) (by positivity)
    _ = (p : ℝ)⁻¹ := mul_one _

def polynomialToOneVarSeries : Polynomial ℂ_[p] →+* MvPowerSeries (Fin 1) ℂ_[p] :=
  (Polynomial.aeval (X 0 : MvPowerSeries (Fin 1) ℂ_[p])).toRingHom

theorem polynomialToOneVarSeries_coeff (P : Polynomial ℂ_[p]) (N : ℕ) :
    coeff (Finsupp.single 0 N) (polynomialToOneVarSeries P) = P.coeff N := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [polynomialToOneVarSeries, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
      Polynomial.coeff_monomial, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_C_mul, coeff_X_pow]
    by_cases h : N = k
    · subst h; simp
    · rw [if_neg (fun h' => h (Finsupp.single_injective 0 h')), if_neg (Ne.symm h), mul_zero]

variable (p) in
def onePlusXPowSubOnePoly (k : ℕ) : Polynomial ℂ_[p] := (1 + Polynomial.X) ^ (p ^ k) - 1

theorem onePlusXPowSubOneSeries_eq (k : ℕ) :
    polynomialToOneVarSeries (onePlusXPowSubOnePoly p k) = ((1 + X 0) ^ (p ^ k) - 1 : MvPowerSeries (Fin 1) ℂ_[p]) := by
  simp [polynomialToOneVarSeries, onePlusXPowSubOnePoly]

theorem onePlusXPowSubOnePoly_coeff (k N : ℕ) :
    (onePlusXPowSubOnePoly p k).coeff N = if N = 0 then 0 else ((p ^ k).choose N : ℂ_[p]) := by
  rw [onePlusXPowSubOnePoly, Polynomial.coeff_sub, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

theorem onePlusXPowSubOnePoly_monic (k : ℕ) : (onePlusXPowSubOnePoly p k).Monic ∧ (onePlusXPowSubOnePoly p k).natDegree = p ^ k := by
  have hq : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have hm : ((1 + Polynomial.X : Polynomial ℂ_[p]) ^ (p ^ k)).Monic := by
    rw [add_comm]; exact (Polynomial.monic_X_add_C 1).pow _
  have hd : ((1 + Polynomial.X : Polynomial ℂ_[p]) ^ (p ^ k)).natDegree = p ^ k := by
    rw [add_comm, Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
  have hlt : (1 : Polynomial ℂ_[p]).degree < ((1 + Polynomial.X : Polynomial ℂ_[p]) ^ (p ^ k)).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    exact_mod_cast hq
  exact ⟨hm.sub_of_left hlt, by rw [onePlusXPowSubOnePoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    (by rw [Polynomial.natDegree_one, hd]; exact hq), hd]⟩

theorem onePlusXPowSubOnePoly_pow_top (k j : ℕ) : ((onePlusXPowSubOnePoly p k) ^ j).coeff (p ^ k * j) = 1 := by
  obtain ⟨hm, hd⟩ := onePlusXPowSubOnePoly_monic (p := p) k
  have := (hm.pow j).coeff_natDegree
  rwa [Polynomial.natDegree_pow, hd, mul_comm] at this

theorem onePlusXPowSubOnePoly_pow_high (k j N : ℕ) (h : p ^ k * j < N) : ((onePlusXPowSubOnePoly p k) ^ j).coeff N = 0 := by
  obtain ⟨-, hd⟩ := onePlusXPowSubOnePoly_monic (p := p) k
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_pow, hd, mul_comm]
  exact h

theorem onePlusXPowSubOnePoly_pow_low (k j N : ℕ) (h : N < j) : ((onePlusXPowSubOnePoly p k) ^ j).coeff N = 0 := by
  have hX : Polynomial.X ∣ onePlusXPowSubOnePoly p k := by
    rw [Polynomial.X_dvd_iff, onePlusXPowSubOnePoly_coeff, if_pos rfl]
  have hXj : Polynomial.X ^ j ∣ (onePlusXPowSubOnePoly p k) ^ j := pow_dvd_pow_of_dvd hX j
  exact (Polynomial.X_pow_dvd_iff.1 hXj) N h

variable (p) in
abbrev onePlusXPowSubOneSeries (k : ℕ) : MvPowerSeries (Fin 1) ℂ_[p] := (1 + X 0) ^ (p ^ k) - 1

theorem onePlusXPowSubOneSeries_eq' (k : ℕ) : polynomialToOneVarSeries (onePlusXPowSubOnePoly p k) = onePlusXPowSubOneSeries p k := onePlusXPowSubOneSeries_eq k

theorem finsupp_prod_fin_one_const_pow (t : Fin 1 →₀ ℕ) (r : ℝ) :
    t.prod (fun i e => (fun _ : Fin 1 => r) i ^ e) = r ^ (t 0) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero r), Fin.prod_univ_one]

theorem coeff_onePlusXPowSubOneSeries (k : ℕ) (t : Fin 1 →₀ ℕ) :
    coeff t (onePlusXPowSubOneSeries p k) = (onePlusXPowSubOnePoly p k).coeff (t 0) := by
  have ht : t = Finsupp.single 0 (t 0) := Finsupp.unique_single t
  calc coeff t (onePlusXPowSubOneSeries p k) = coeff (Finsupp.single 0 (t 0)) (polynomialToOneVarSeries (onePlusXPowSubOnePoly p k)) := by
        rw [← ht, onePlusXPowSubOneSeries_eq']
    _ = _ := polynomialToOneVarSeries_coeff _ _

theorem onePlusXPowSubOneSeries_const (k : ℕ) : constantCoeff (onePlusXPowSubOneSeries p k) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_onePlusXPowSubOneSeries, onePlusXPowSubOnePoly_coeff]
  simp

theorem X_mem_tateAlgebraEqualRadius_one_var (r : ℝ) : (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := by
  show MvPowerSeries.IsRestricted _ _
  rw [MvPowerSeries.X_def]
  exact MvPowerSeries.isRestricted_monomial _ _ _

theorem onePlusXPowSubOneSeries_mem (k : ℕ) (r : ℝ) : onePlusXPowSubOneSeries p k ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
  sub_mem (pow_mem (add_mem (one_mem _) (X_mem_tateAlgebraEqualRadius_one_var r)) _) (one_mem _)

theorem onePlusXPowSubOneSeries_gauss (hp3 : 3 ≤ p) {m n : ℕ} (h : m ≤ n) :
    polyradiusGaussNorm (fun _ : Fin 1 => torsionPointRadius p n) (onePlusXPowSubOneSeries p (n - m)) ≤ torsionPointRadius p m := by
  have hm0 := (zero_lt_levelRadius (p := p) m).le
  have hn0 := (zero_lt_levelRadius (p := p) n).le
  have hn1 := (one_gt_levelRadius (p := p) n).le
  refine polyradiusGaussNorm_le_of_forall_le hm0 fun t => ?_
  rw [coeff_onePlusXPowSubOneSeries, finsupp_prod_fin_one_const_pow, onePlusXPowSubOnePoly_coeff]
  split_ifs with h0
  · rw [norm_zero, zero_mul]; exact hm0
  · by_cases hlt : t 0 < p ^ (n - m)
    · calc ‖(((p ^ (n - m)).choose (t 0) : ℕ) : ℂ_[p])‖ * torsionPointRadius p n ^ (t 0) ≤ (p : ℝ)⁻¹ * 1 :=
            mul_le_mul (padicComplex_norm_choose_prime_pow_le _ _ (Nat.pos_of_ne_zero h0) hlt) (pow_le_one₀ hn0 hn1)
              (pow_nonneg hn0 _) (by positivity)
        _ ≤ torsionPointRadius p m := by rw [mul_one]; exact (inv_lt_rho hp3 m).le
    · by_cases heq : t 0 = p ^ (n - m)
      · rw [heq, Nat.choose_self, Nat.cast_one, norm_one, one_mul, levelRadius_pow_prime_pow_sub h]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, norm_zero, zero_mul]; exact hm0

theorem gaussNorm_le_gaussNorm_subst_onePlusXPowSubOne (hp3 : 3 ≤ p) {m n : ℕ} (h : m ≤ n) {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : MvPowerSeries.IsRestricted (fun _ : Fin 1 => torsionPointRadius p m) f)
    (h1 : MvPowerSeries.IsRestricted (fun _ : Fin 1 => torsionPointRadius p n) (subst (fun _ : Fin 1 => onePlusXPowSubOneSeries p (n - m)) f)) :
    polyradiusGaussNorm (fun _ : Fin 1 => torsionPointRadius p m) f ≤
      polyradiusGaussNorm (fun _ : Fin 1 => torsionPointRadius p n) (subst (fun _ : Fin 1 => onePlusXPowSubOneSeries p (n - m)) f) := by
  classical
  have hq1 : 1 ≤ p ^ (n - m) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  set ρm := torsionPointRadius p m with hρm
  set ρn := torsionPointRadius p n with hρn
  have hρm0 : 0 < ρm := zero_lt_levelRadius m
  have hρn0 : 0 < ρn := zero_lt_levelRadius n
  set w : (Fin 1 →₀ ℕ) → ℝ := fun t => ‖coeff t f‖ * t.prod (fun i e => (fun _ : Fin 1 => ρm) i ^ e) with hw
  set M := polyradiusGaussNorm (fun _ : Fin 1 => ρm) f with hMdef
  have hwM : ∀ t, w t ≤ M := fun t => norm_coeff_mul_le_polyradiusGaussNorm hf t
  by_cases hM : M ≤ 0
  · exact hM.trans (polyradiusGaussNorm_nonneg _ _)
  push Not at hM
  have hfin : {t | ¬ (w t < M / 2)}.Finite :=
    Filter.eventually_cofinite.1 (hf.eventually (gt_mem_nhds (half_pos hM)))
  set A := hfin.toFinset with hAdef
  have hmemA : ∀ t, t ∈ A ↔ M / 2 ≤ w t := fun t => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt]
  have hA : ∃ t ∈ A, w t = M := by
    by_contra hcon
    push Not at hcon
    rcases A.eq_empty_or_nonempty with hAe | hAn
    · have hle : M ≤ M / 2 := polyradiusGaussNorm_le_of_forall_le (half_pos hM).le fun t => by
        by_contra hlt
        push Not at hlt
        have ht : t ∈ A := (hmemA t).2 hlt.le
        rw [hAe] at ht
        exact Finset.notMem_empty t ht
      linarith
    · obtain ⟨t0, ht0, hmax⟩ := A.exists_max_image w hAn
      have hle : M ≤ max (w t0) (M / 2) := polyradiusGaussNorm_le_of_forall_le (le_max_of_le_right (half_pos hM).le) fun t => by
        by_cases ht : t ∈ A
        · exact (hmax t ht).trans (le_max_left _ _)
        · have : w t < M / 2 := by
            by_contra hh; push Not at hh; exact ht ((hmemA t).2 hh)
          exact this.le.trans (le_max_right _ _)
      have h2 : w t0 < M := lt_of_le_of_ne (hwM t0) (hcon t0 ht0)
      have h3 : max (w t0) (M / 2) < M := max_lt h2 (by linarith)
      linarith
  set B := A.filter (fun t => w t = M) with hBdef
  have hBn : B.Nonempty := by
    obtain ⟨t, ht, hwt⟩ := hA
    exact ⟨t, Finset.mem_filter.2 ⟨ht, hwt⟩⟩
  obtain ⟨t0, ht0, hmax⟩ := B.exists_max_image (fun t => t 0) hBn
  set J := t0 0 with hJ
  have ht0J : t0 = Finsupp.single 0 J := Finsupp.unique_single t0
  have hwJ : ‖coeff (Finsupp.single 0 J) f‖ * ρm ^ J = M := by
    have := (Finset.mem_filter.1 ht0).2
    rw [ht0J] at this
    simp only [hw, finsupp_prod_fin_one_const_pow, Finsupp.single_eq_same] at this
    exact this
  have hlt : ∀ j, J < j → ‖coeff (Finsupp.single 0 j) f‖ * ρm ^ j < M := by
    intro j hj
    have hwj : w (Finsupp.single 0 j) = ‖coeff (Finsupp.single 0 j) f‖ * ρm ^ j := by
      simp only [hw, finsupp_prod_fin_one_const_pow, Finsupp.single_eq_same]
    rw [← hwj]
    refine lt_of_le_of_ne (hwM _) (fun heq => ?_)
    have hmem : Finsupp.single 0 j ∈ B :=
      Finset.mem_filter.2 ⟨(hmemA _).2 (by rw [heq]; linarith), heq⟩
    have := hmax _ hmem
    simp only [Finsupp.single_eq_same] at this
    omega
  set q := p ^ (n - m) with hq
  set P := onePlusXPowSubOneSeries p (n - m) with hP
  set e : Fin 1 →₀ ℕ := Finsupp.single 0 (q * J) with he
  have hs : HasSubst (fun _ : Fin 1 => P) := hasSubst_of_constantCoeff_zero fun _ => onePlusXPowSubOneSeries_const _
  have hprod : ∀ d : Fin 1 →₀ ℕ, (d.prod fun s e => (fun _ : Fin 1 => P) s ^ e) = P ^ (d 0) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_one]
  have hcoefP : ∀ j, coeff e (P ^ j) = ((onePlusXPowSubOnePoly p (n - m)) ^ j).coeff (q * J) := by
    intro j
    rw [hP, ← onePlusXPowSubOneSeries_eq', ← map_pow, he, polynomialToOneVarSeries_coeff]
  set F : (Fin 1 →₀ ℕ) → ℂ_[p] := fun d => coeff d f • coeff e (d.prod fun s e => (fun _ : Fin 1 => P) s ^ e)
    with hF
  have hsupp : Function.support F ⊆
      ↑((Finset.range (q * J + 1)).image (fun j => Finsupp.single (0 : Fin 1) j)) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨d 0, ?_, (Finsupp.unique_single d).symm⟩
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    apply hd
    simp only [hF, hprod, hcoefP]
    rw [onePlusXPowSubOnePoly_pow_low _ _ _ (by omega), smul_zero]
  have hc := coeff_subst hs f e
  rw [finsum_eq_sum_of_support_subset F hsupp,
    Finset.sum_image (fun a _ b _ hab => Finsupp.single_injective 0 hab)] at hc
  have hJmem : J ∈ Finset.range (q * J + 1) := by
    rw [Finset.mem_range]; nlinarith
  rw [← Finset.add_sum_erase _ _ hJmem] at hc
  have hFJ : F (Finsupp.single 0 J) = coeff (Finsupp.single 0 J) f := by
    simp only [hF, hprod, hcoefP, Finsupp.single_eq_same, smul_eq_mul]
    rw [hq, onePlusXPowSubOnePoly_pow_top, mul_one]
  set Rst := ∑ j ∈ (Finset.range (q * J + 1)).erase J, F (Finsupp.single 0 j) with hRst
  have hρe : e.prod (fun i e => (fun _ : Fin 1 => ρn) i ^ e) = ρm ^ J := by
    rw [finsupp_prod_fin_one_const_pow, he, Finsupp.single_eq_same, pow_mul, hq, levelRadius_pow_prime_pow_sub h]
  have hterm : ∀ j ∈ (Finset.range (q * J + 1)).erase J, ‖F (Finsupp.single 0 j)‖ * ρm ^ J < M := by
    intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hjl | hjg
    · have h0 : F (Finsupp.single 0 j) = 0 := by
        simp only [hF, hprod, hcoefP, Finsupp.single_eq_same]
        rw [onePlusXPowSubOnePoly_pow_high _ _ _ (by nlinarith), smul_zero]
      rw [h0, norm_zero, zero_mul]
      exact hM
    · have hb := AbsoluteGrothendieck.MultivariableSenOperator.Leaf.isRestricted_prod_pow_and_gaussNorm_le (fun _ : Fin 1 => ρm) (fun _ : Fin 1 => ρn)
        (fun _ => hρn0) (a := fun _ : Fin 1 => P) (fun _ => onePlusXPowSubOneSeries_mem _ ρn)
        (fun _ => onePlusXPowSubOneSeries_gauss hp3 h) (Finsupp.single 0 j)
      have hle := norm_coeff_mul_le_polyradiusGaussNorm hb.1 e
      have hbj : (Finsupp.single (0 : Fin 1) j).prod (fun i e => (fun _ : Fin 1 => ρm) i ^ e) = ρm ^ j := by
        rw [finsupp_prod_fin_one_const_pow, Finsupp.single_eq_same]
      calc ‖F (Finsupp.single 0 j)‖ * ρm ^ J
          = ‖coeff (Finsupp.single 0 j) f‖ *
              (‖coeff e ((Finsupp.single (0 : Fin 1) j).prod fun s e => (fun _ : Fin 1 => P) s ^ e)‖ *
                e.prod (fun i e => (fun _ : Fin 1 => ρn) i ^ e)) := by
            rw [hρe]
            simp only [hF, smul_eq_mul, norm_mul]
            ring
        _ ≤ ‖coeff (Finsupp.single 0 j) f‖ * ρm ^ j := by
            rw [← hbj]
            exact mul_le_mul_of_nonneg_left (hle.trans hb.2) (norm_nonneg _)
        _ < M := hlt j hjg
  have hρJ : 0 < ρm ^ J := pow_pos hρm0 J
  have hRle : ‖Rst‖ * ρm ^ J < M := by
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le
      ((Finset.range (q * J + 1)).erase J) (fun j => F (Finsupp.single 0 j))
    rcases ((Finset.range (q * J + 1)).erase J).eq_empty_or_nonempty with hem | hne
    · rw [hRst, hem, Finset.sum_empty, norm_zero, zero_mul]
      exact hM
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hρJ.le) (hterm i (hi hne))
  have hR : ‖Rst‖ < ‖coeff (Finsupp.single 0 J) f‖ := by
    rw [← hwJ] at hRle
    exact lt_of_mul_lt_mul_right hRle hρJ.le
  have hnorm : ‖coeff (Finsupp.single 0 J) f‖ ≤ ‖coeff e (subst (fun _ : Fin 1 => P) f)‖ := by
    rw [hc, hFJ]
    have h3 := IsUltrametricDist.norm_add_le_max (coeff (Finsupp.single 0 J) f + Rst) (-Rst)
    rw [add_neg_cancel_right, norm_neg] at h3
    rcases le_max_iff.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (not_le.2 hR)
  calc M = ‖coeff (Finsupp.single 0 J) f‖ * ρm ^ J := hwJ.symm
    _ ≤ ‖coeff e (subst (fun _ : Fin 1 => P) f)‖ * e.prod (fun i e => (fun _ : Fin 1 => ρn) i ^ e) := by
        rw [hρe]; exact mul_le_mul_of_nonneg_right hnorm hρJ.le
    _ ≤ polyradiusGaussNorm (fun _ : Fin 1 => ρn) (subst (fun _ : Fin 1 => P) f) := norm_coeff_mul_le_polyradiusGaussNorm h1 e

theorem gaussNorm_subst_onePlusXPowSubOne_eq (hp3 : 3 ≤ p) {m n : ℕ} (h : m ≤ n) {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p m)) :
    subst (fun _ : Fin 1 => onePlusXPowSubOneSeries p (n - m)) f ∈ tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ : Fin 1 => torsionPointRadius p n) (subst (fun _ : Fin 1 => onePlusXPowSubOneSeries p (n - m)) f) =
        polyradiusGaussNorm (fun _ : Fin 1 => torsionPointRadius p m) f := by
  obtain ⟨h1, h2⟩ := AbsoluteGrothendieck.MultivariableSenOperator.Leaf.subst_gauss (fun _ : Fin 1 => torsionPointRadius p m)
    (fun _ => zero_lt_levelRadius m) (fun _ : Fin 1 => torsionPointRadius p n) (fun _ => zero_lt_levelRadius n)
    (a := fun _ : Fin 1 => onePlusXPowSubOneSeries p (n - m)) (fun _ => onePlusXPowSubOneSeries_const _)
    (fun _ => onePlusXPowSubOneSeries_mem _ _) (fun _ => onePlusXPowSubOneSeries_gauss hp3 h) hf
  exact ⟨h1, le_antisymm h2 (gaussNorm_le_gaussNorm_subst_onePlusXPowSubOne hp3 h hf h1)⟩

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
