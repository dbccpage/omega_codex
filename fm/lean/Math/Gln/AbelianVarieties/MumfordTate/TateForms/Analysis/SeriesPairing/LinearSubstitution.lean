import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.Defs

open Complex Matrix Fintype Metric
noncomputable section
namespace MumfordTateTateForms.LU
variable {σ ι R R' : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing R']

theorem seriesPairing_eq_sum_of_support_subset (P : MvPolynomial σ R) (S : MvPowerSeries σ R) (t : Finset (σ →₀ ℕ)) (ht : P.support ⊆ t) :
    pr P S = ∑ d ∈ t, P.coeff d * ((∏ i, (d i).factorial : ℕ) * MvPowerSeries.coeff d S) := by
  unfold pr
  refine Finset.sum_subset ht fun d _ hd => ?_
  rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]

theorem seriesPairing_add (P Q : MvPolynomial σ R) (S) : pr (P + Q) S = pr P S + pr Q S := by
  rw [seriesPairing_eq_sum_of_support_subset (P + Q) S (P.support ∪ Q.support) MvPolynomial.support_add,
    seriesPairing_eq_sum_of_support_subset P S (P.support ∪ Q.support) Finset.subset_union_left,
    seriesPairing_eq_sum_of_support_subset Q S (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_add, add_mul]

theorem seriesPairing_C_mul (c : R) (P : MvPolynomial σ R) (S) : pr (.C c * P) S = c * pr P S := by
  rw [seriesPairing_eq_sum_of_support_subset (MvPolynomial.C c * P) S (P.support ∪ (MvPolynomial.C c * P).support) Finset.subset_union_right,
    seriesPairing_eq_sum_of_support_subset P S (P.support ∪ (MvPolynomial.C c * P).support) Finset.subset_union_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_C_mul, mul_assoc]

theorem seriesPairing_zero_left (S : MvPowerSeries σ R) : pr 0 S = 0 := by
  simp [pr]

theorem seriesPairing_sum {J : Type} (t : Finset J) (P : J → MvPolynomial σ R) (S) : pr (∑ j ∈ t, P j) S = ∑ j ∈ t, pr (P j) S := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [seriesPairing_zero_left]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, seriesPairing_add, ih]

theorem seriesPairing_monomial (d : σ →₀ ℕ) (c : R) (S) : pr (.monomial d c) S = c * ((∏ i, (d i).factorial : ℕ) * MvPowerSeries.coeff d S) := by
  rw [seriesPairing_eq_sum_of_support_subset _ S {d} MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem map_seriesPairing (f : R →+* R') (P : MvPolynomial σ R) (S) : f (pr P S) = pr (P.map f) (MvPowerSeries.map f S) := by
  rw [seriesPairing_eq_sum_of_support_subset (P.map f) _ P.support (MvPolynomial.support_map_subset (f := f) P), pr, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_mul, map_natCast, MvPolynomial.coeff_map, MvPowerSeries.coeff_map]

theorem seriesPairing_taylorSeries_exp (P : MvPolynomial σ ℂ) (l : σ → ℂ) : pr P (tc fun z => exp (l ⬝ᵥ z)) = MvPolynomial.eval l P := by
  rw [MvPolynomial.eval_eq', pr]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show (fun z : σ → ℂ => exp (l ⬝ᵥ z)) = fun z => exp (∑ k, l k * z k) from rfl, coeff_taylorSeries_exp, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : ((d i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

theorem seriesPairing_mul_X (Q : MvPolynomial σ ℂ) (i : σ) (S : MvPowerSeries σ ℂ) :
    pr (Q * MvPolynomial.X i) S = pr Q (MvPowerSeries.pderiv (R := ℂ) i S) := by
  conv_lhs => rw [Q.as_sum, Finset.sum_mul]
  conv_rhs => rw [Q.as_sum]
  rw [seriesPairing_sum, seriesPairing_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, seriesPairing_monomial, seriesPairing_monomial, MvPowerSeries.coeff_pderiv,
    Nat.cast_prod, Nat.cast_prod, prod_factorial_add_single]
  ring

theorem seriesPairing_taylorSeries_sum {J : Type} (P : MvPolynomial σ ℂ) (s : Finset J) (c : J → ℂ) (H : J → (σ → ℂ) → ℂ)
    (h : ∀ j ∈ s, AnalyticAt ℂ (H j) 0) :
    pr P (tc fun z => ∑ j ∈ s, c j * H j z) = ∑ j ∈ s, c j * pr P (tc (H j)) := by
  simp only [pr, taylorCoeff_sum s c H h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => by ring

theorem analyticAt_comp_mulVec_zero₂ (A : Matrix σ σ ℂ) (F : (σ → ℂ) → ℂ) (h : AnalyticAt ℂ F 0) :
    AnalyticAt ℂ (fun z => F (A *ᵥ z)) 0 := by
  let L : (σ → ℂ) →L[ℂ] (σ → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : (fun z => F (A *ᵥ z)) = F ∘ L := by funext w; simp [L]
  have h1 : AnalyticAt ℂ F (L 0) := by rw [map_zero]; exact h
  rw [hL]; exact h1.comp (L.analyticAt 0)

theorem eventually_analyticAt_mulVec (A : Matrix σ σ ℂ) (F : (σ → ℂ) → ℂ) (h : AnalyticAt ℂ F 0) :
    ∀ᶠ z in nhds (0 : σ → ℂ), AnalyticAt ℂ F (A *ᵥ z) := by
  let L : (σ → ℂ) →L[ℂ] (σ → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hc : Filter.Tendsto L (nhds 0) (nhds 0) := by simpa using L.continuous.tendsto 0
  exact (hc.eventually h.eventually_analyticAt).mono fun z hz => by simpa [L] using hz

theorem partialDeriv_comp_mulVec₃ (A : Matrix σ σ ℂ) (F : (σ → ℂ) → ℂ) (i : σ) (z : σ → ℂ)
    (hF : DifferentiableAt ℂ F (A *ᵥ z)) :
    partialDerivAt i (fun z => F (A *ᵥ z)) z = ∑ j, A j i * partialDerivAt j F (A *ᵥ z) := by
  let L : (σ → ℂ) →L[ℂ] (σ → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : (fun z => F (A *ᵥ z)) = F ∘ L := by funext w; simp [L]
  have hLz : L z = A *ᵥ z := by simp [L]
  have h1 : HasFDerivAt F (fderiv ℂ F (A *ᵥ z)) (L z) := by rw [hLz]; exact hF.hasFDerivAt
  have hd := h1.comp z L.hasFDerivAt
  have hv : L (Pi.single i 1) = ∑ j, A j i • (Pi.single j (1 : ℂ) : σ → ℂ) := by
    ext k; simp [L, Matrix.mulVec_single_one, Finset.sum_apply, Pi.single_apply]
  rw [partialDeriv_eq_fderiv_single, hL, hd.fderiv, ContinuousLinearMap.comp_apply, hv, map_sum]
  simp only [map_smul, smul_eq_mul, partialDeriv_eq_fderiv_single]

theorem seriesPairing_linearSubst (P : MvPolynomial σ ℂ) (A : Matrix σ σ ℂ) (F : (σ → ℂ) → ℂ) (h : AnalyticAt ℂ F 0) :
    pr (MvPolynomial.aeval (Aᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X) P) (tc F) = pr P (tc fun z => F (A *ᵥ z)) := by
  induction P using MvPolynomial.induction_on generalizing F with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.C_apply, seriesPairing_monomial, seriesPairing_monomial]
    simp only [taylorCoeff_zero₄, Matrix.mulVec_zero]
  | add p q hp hq => rw [map_add, seriesPairing_add, seriesPairing_add, hp F h, hq F h]
  | mul_X p i hp =>
    have hv : (Aᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X) i = ∑ j, MvPolynomial.C (A j i) * MvPolynomial.X j := by
      simp [Matrix.mulVec, dotProduct]
    have hG : AnalyticAt ℂ (fun z => F (A *ᵥ z)) 0 := analyticAt_comp_mulVec_zero₂ A F h
    have hH : ∀ j ∈ (Finset.univ : Finset σ), AnalyticAt ℂ (fun z => partialDerivAt j F (A *ᵥ z)) 0 :=
      fun j _ => analyticAt_comp_mulVec_zero₂ A _ (analyticAt_partialDeriv₂ h j)
    have e1 : ∀ j, pr (MvPolynomial.aeval (Aᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X) p *
        (MvPolynomial.C (A j i) * MvPolynomial.X j)) (tc F) = A j i * pr p (tc fun z => partialDerivAt j F (A *ᵥ z)) := fun j => by
      rw [mul_left_comm (MvPolynomial.aeval _ p), seriesPairing_C_mul, seriesPairing_mul_X, ← taylorSeries_partialDeriv_eq_pderiv h, hp _ (analyticAt_partialDeriv₂ h j)]
    rw [map_mul, MvPolynomial.aeval_X, hv, Finset.mul_sum, seriesPairing_sum]
    simp only [e1]
    have e2 := seriesPairing_taylorSeries_sum p Finset.univ (fun j => A j i) (fun j z => partialDerivAt j F (A *ᵥ z)) hH
    beta_reduce at e2
    rw [← e2, seriesPairing_mul_X, ← taylorSeries_partialDeriv_eq_pderiv hG]
    congr 1
    apply taylorSeries_congr₂
    filter_upwards [eventually_analyticAt_mulVec A F h] with z hz
    exact (partialDeriv_comp_mulVec₃ A F i z hz.differentiableAt).symm

end MumfordTateTateForms.LU
