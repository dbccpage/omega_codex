import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.IdentityTheoremOneVariable
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.Main

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly
  MvPowerSeries Filter Topology

variable {p : ℕ} [Fact p.Prime]

section Line

variable {R : Type*} [CommRing R] {h : ℕ} (i0 : Fin h)

def isOneVarSeriesOfOrder (f : MvPowerSeries (Fin h) R) (k : ℕ) (c : R) : Prop :=
  (∀ e, coeff e f ≠ 0 → ∃ m, k ≤ m ∧ e = Finsupp.single i0 m) ∧
    coeff (Finsupp.single i0 k) f = c

theorem isOneVarSeriesOfOrder_one : isOneVarSeriesOfOrder i0 (1 : MvPowerSeries (Fin h) R) 0 1 := by
  classical
  refine ⟨fun e he => ⟨0, le_rfl, ?_⟩, ?_⟩
  · rw [coeff_one] at he
    split_ifs at he with h0
    · rw [h0, Finsupp.single_zero]
    · exact absurd rfl he
  · rw [Finsupp.single_zero, coeff_one, if_pos rfl]

theorem isOneVarSeriesOfOrder_mul {f f' : MvPowerSeries (Fin h) R} {k k' : ℕ} {c c' : R}
    (hf : isOneVarSeriesOfOrder i0 f k c) (hf' : isOneVarSeriesOfOrder i0 f' k' c') :
    isOneVarSeriesOfOrder i0 (f * f') (k + k') (c * c') := by
  classical
  have key : ∀ e, ∀ x ∈ Finset.HasAntidiagonal.antidiagonal e, coeff x.1 f * coeff x.2 f' ≠ 0 →
      ∃ m m', k ≤ m ∧ k' ≤ m' ∧ x.1 = Finsupp.single i0 m ∧ x.2 = Finsupp.single i0 m' ∧
        e = Finsupp.single i0 (m + m') := by
    intro e x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨m, hm, hm1⟩ := hf.1 _ (left_ne_zero_of_mul hne)
    obtain ⟨m', hm', hm2⟩ := hf'.1 _ (right_ne_zero_of_mul hne)
    exact ⟨m, m', hm, hm', hm1, hm2, by rw [← hx, hm1, hm2, Finsupp.single_add]⟩
  refine ⟨fun e he => ?_, ?_⟩
  · rw [coeff_mul] at he
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨m, m', hm, hm', -, -, he⟩ := key e x hx hne
    exact ⟨m + m', by omega, he⟩
  · rw [coeff_mul, Finset.sum_eq_single (Finsupp.single i0 k, Finsupp.single i0 k'), hf.2, hf'.2]
    · intro x hx hxne
      by_contra hne
      obtain ⟨m, m', hm, hm', h1, h2, he⟩ := key _ x hx hne
      have hmm : k + k' = m + m' := Finsupp.single_injective i0 he
      apply hxne
      have : m = k := by omega
      have : m' = k' := by omega
      subst_vars
      exact Prod.ext h1 h2
    · intro hx
      exact absurd (by rw [Finset.HasAntidiagonal.mem_antidiagonal, Finsupp.single_add]) hx

theorem isOneVarSeriesOfOrder_pow {f : MvPowerSeries (Fin h) R} {k : ℕ} {c : R}
    (hf : isOneVarSeriesOfOrder i0 f k c) (m : ℕ) : isOneVarSeriesOfOrder i0 (f ^ m) (k * m) (c ^ m) := by
  induction m with
  | zero => rw [pow_zero, mul_zero, pow_zero]; exact isOneVarSeriesOfOrder_one i0
  | succ m ih => rw [pow_succ, pow_succ, mul_add, mul_one]; exact isOneVarSeriesOfOrder_mul i0 ih hf

theorem isOneVarSeriesOfOrder_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin h) R)
    (k : ι → ℕ) (c : ι → R) (hf : ∀ i ∈ s, isOneVarSeriesOfOrder i0 (f i) (k i) (c i)) :
    isOneVarSeriesOfOrder i0 (∏ i ∈ s, f i) (∑ i ∈ s, k i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, Finset.prod_empty]; exact isOneVarSeriesOfOrder_one i0
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb, Finset.prod_insert hb]
    exact isOneVarSeriesOfOrder_mul i0 (hf b (Finset.mem_insert_self b s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Line

theorem isOneVarSeriesOfOrder_binomialPower_sub_one {h : ℕ} (i0 : Fin h) (a : ℤ_[p]) :
    isOneVarSeriesOfOrder i0 (onePlusXPadicPow p i0 a - 1) 1 a := by
  classical
  have hc : ∀ e : Fin h →₀ ℕ, coeff e (onePlusXPadicPow p i0 a - 1) =
      (if e = Finsupp.single i0 (e i0) then Ring.choose a (e i0) else 0) - if e = 0 then 1 else 0 :=
    fun e => by
      rw [map_sub, onePlusXPadicPow, AbsoluteGrothendieck.MultivariableSenOperator.Leaf.coeff_substX, coeff_one]
      congr 1
      split_ifs <;> simp [coeff_padicBinomialSeries]
  refine ⟨fun e he => ?_, ?_⟩
  · rw [hc] at he
    by_cases h1 : e = Finsupp.single i0 (e i0)
    · refine ⟨e i0, ?_, h1⟩
      by_contra h0
      have h00 : e i0 = 0 := by omega
      have he0 : e = 0 := by rw [h1, h00, Finsupp.single_zero]
      apply he
      rw [if_pos h1, if_pos he0, h00, Ring.choose_zero_right, sub_self]
    · rw [if_neg h1] at he
      by_cases h0 : e = 0
      · exact absurd (by rw [h0]; simp) h1
      · rw [if_neg h0, sub_zero] at he
        exact absurd rfl he
  · rw [hc, Finsupp.single_eq_same, if_pos rfl, Ring.choose_one_right,
      if_neg (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero]

theorem multiIndexTotalDegree_single₂ {h : ℕ} (i0 : Fin h) (m : ℕ) : multiIndexTotalDegree (Finsupp.single i0 m) = m := by
  classical
  rw [multiIndexTotalDegree_eq_sum]
  simp [Finsupp.single_apply]

theorem torsionIdentityTheorem_holds : torsionIdentityTheorem p := by
  classical
  intro h g hg
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · ext J
    have hJ : J = 0 := Subsingleton.elim _ _
    subst hJ
    have := hg 0 0 (isTorsionPointOfLevel_zero 0)
    rw [taylor_eval_zero_eq_iota_constantCoeff] at this
    rw [coeff_zero_eq_constantCoeff_apply, map_zero]
    exact rankOneBaseCp_iota_injective₂ (by rw [this, map_zero])
  set i0 : Fin h := ⟨0, hpos⟩
  by_contra hg0
  have hex : ∃ d, ∃ J, multiIndexTotalDegree J = d ∧ coeff J g ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg0 (by ext J; rw [map_zero]; exact hc _ J rfl)
  set d := Nat.find hex with hd
  have hdmin : ∀ J, coeff J g ≠ 0 → d ≤ multiIndexTotalDegree J := fun J hJ =>
    Nat.find_min' hex ⟨J, rfl, hJ⟩
  obtain ⟨J0, hJ0d, hJ0⟩ := Nat.find_spec hex
  set S := (multiIndicesDegreeLe h d).filter fun J => multiIndexTotalDegree J = d with hS
  set P : MvPolynomial (Fin h) ℤ_[p] := ∑ J ∈ S, MvPolynomial.monomial J (coeff J g) with hP
  have hJ0S : J0 ∈ S := by
    rw [hS, Finset.mem_filter, mem_multiIndicesDegreeLe_iff]
    exact ⟨hJ0d.le, hJ0d⟩
  have hP0 : P ≠ 0 := by
    intro hP0
    have := congrArg (MvPolynomial.coeff J0) hP0
    rw [hP, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_zero] at this
    simp only [CompatibilityTheory.MvPolynomial.coeff_monomial] at this
    rw [Finset.sum_ite_eq' S J0, if_pos hJ0S] at this
    exact hJ0 this
  have : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  obtain ⟨la, hla⟩ : ∃ la : Fin h → ℤ_[p], MvPolynomial.eval la P ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP0 (MvPolynomial.funext fun x => by rw [hc x, map_zero])
  set A : Matrix (Fin h) (Fin h) ℤ_[p] := fun i j => if j = i0 then la i else 0 with hA
  set G := AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst p (fun _ => A) 1 g with hG
  have hPz : ∀ i, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries p (fun _ => A) 1 i = onePlusXPadicPow p i0 (la i) - 1 := fun i => by
    unfold AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries
    rw [Finset.prod_eq_single i0 (fun j _ hj => by rw [hA]; simp only [if_neg hj, padicBinomialPow_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [hA]
  have hcoef : coeff (Finsupp.single i0 d) G = MvPolynomial.eval la P := by
    rw [hG]
    unfold AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst
    rw [coeff_subst (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries_hasSubst _ _)]
    have hterm : ∀ J : Fin h →₀ ℕ, coeff J g • coeff (Finsupp.single i0 d)
        (J.prod fun s e => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries p (fun _ => A) 1 s ^ e) =
        if J ∈ S then coeff J g * ∏ i, la i ^ (J i) else 0 := by
      intro J
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), smul_eq_mul]
      simp only [hPz]
      have hL := isOneVarSeriesOfOrder_prod i0 Finset.univ (fun i => (onePlusXPadicPow p i0 (la i) - 1) ^ (J i))
        (fun i => 1 * J i) (fun i => la i ^ (J i))
        (fun i _ => isOneVarSeriesOfOrder_pow i0 (isOneVarSeriesOfOrder_binomialPower_sub_one i0 (la i)) (J i))
      have hsum : ∑ i, 1 * J i = multiIndexTotalDegree J := by rw [multiIndexTotalDegree_eq_sum]; simp
      rw [hsum] at hL
      by_cases hJ : coeff J g = 0
      · rw [hJ, zero_mul]
        split_ifs <;> simp
      by_cases hJS : J ∈ S
      · rw [if_pos hJS]
        have hJd : multiIndexTotalDegree J = d := (Finset.mem_filter.1 hJS).2
        rw [← hJd, hL.2]
      · rw [if_neg hJS]
        have hlt : d < multiIndexTotalDegree J := by
          rcases lt_or_eq_of_le (hdmin J hJ) with h1 | h1
          · exact h1
          · exact absurd (by rw [hS, Finset.mem_filter, mem_multiIndicesDegreeLe_iff]; exact ⟨h1.symm.le, h1.symm⟩) hJS
        by_contra hne
        obtain ⟨m, hm, he⟩ := hL.1 _ (right_ne_zero_of_mul hne)
        have := Finsupp.single_injective i0 he
        omega
    have hsupp : (Function.support fun J : Fin h →₀ ℕ => coeff J g • coeff (Finsupp.single i0 d)
        (J.prod fun s e => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries p (fun _ => A) 1 s ^ e)) ⊆ ↑S := by
      intro J hJ
      rw [Function.mem_support, hterm] at hJ
      by_contra hc
      exact hJ (if_neg hc)
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    rw [Finset.sum_congr rfl fun J hJ => by rw [hterm, if_pos hJ], hP, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  set H : PowerSeries ℤ_[p] := PowerSeries.mk fun m => coeff (Finsupp.single i0 m) G with hH
  have hzt : ∀ (n : ℕ) (t : ℂ_[p]), (1 + t) ^ (p ^ n) = 1 →
      isTorsionPointOfLevel p n (fun j => if j = i0 then t else 0) := fun n t ht j => by
    by_cases hj : j = i0
    · simp only [hj, if_true]; exact ht
    · simp [hj]
  have hval : ∀ (n : ℕ) (t : ℂ_[p]), (1 + t) ^ (p ^ n) = 1 → evalOneVarPadicSeries t H = 0 := by
    intro n t ht
    have h0 : padicSeriesTaylorCoeff p (fun j => if j = i0 then t else 0) G 0 = 0 := by
      rw [hG, eval_galoisSubst_torsionPoint (fun _ => A) 1 (hzt n t ht) g]
      exact hg n _ (tors_st _ (hzt n t ht))
    rw [← h0]
    unfold padicSeriesTaylorCoeff evalOneVarPadicSeries
    have hinj : Function.Injective (fun m : ℕ => Finsupp.single i0 m) := Finsupp.single_injective i0
    rw [← hinj.tsum_eq (fun J hJ => ?_)]
    · refine tsum_congr fun m => ?_
      rw [hH, PowerSeries.coeff_mk]
      congr 1
      rw [Finset.prod_eq_single i0 (fun j _ hj => by
        rw [Finsupp.single_apply, if_neg (Ne.symm hj)]; simp)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    · by_contra hr
      simp only [Function.mem_support, ne_eq] at hJ
      apply hJ
      obtain ⟨j, hj, hJj⟩ : ∃ j, j ≠ i0 ∧ J j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hr ⟨J i0, by
          ext j
          by_cases hj : j = i0
          · subst hj; simp
          · rw [Finsupp.single_apply, if_neg (Ne.symm hj), hc j hj]⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, zero_pow hJj]), mul_zero]
  have hH0 := eq_zero_of_evalOneVarPadicSeries_torsion H hval
  have : coeff (Finsupp.single i0 d) G = 0 := by
    have := congrArg (PowerSeries.coeff d) hH0
    rwa [hH, PowerSeries.coeff_mk, map_zero] at this
  exact hla (hcoef ▸ this)

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
