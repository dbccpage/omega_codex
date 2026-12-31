import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.ReductionLifts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.PolyradiusSubstitution

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {σ τ : Type} {r : Red p K}

theorem restricted_subst_and_unitGaussNorm_subst_le [Fintype σ] {a : σ → MvPowerSeries τ K} (h0 : ∀ i, constantCoeff (a i) = 0)
    (hr : ∀ i, IsInUnitTateAlgebra (a i)) (hi : ∀ i, HasIntegralCoeffs₃ (a i)) {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) :
    IsInUnitTateAlgebra (subst a f) ∧ gn (subst a f) ≤ gn f :=
  isRestricted_subst_and_gaussNorm_subst_le (fun _ => one_pos) (fun _ => one_pos) h0 hr (fun i => (integralSeries_iff_unitGaussNorm_le_one (hr i)).mp (hi i)) hf

theorem isReduction_prod {ι : Type} (s : Finset ι) {f : ι → MvPowerSeries τ K}
    {P : ι → MvPolynomial τ r.k} (h : ∀ i ∈ s, IsRed r (f i) (P i)) :
    IsRed r (∏ i ∈ s, f i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isReduction_one (σ := τ) (r := r))
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact isReduction_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isReduction_aeval [Fintype σ] {a : σ → MvPowerSeries τ K} {A : σ → MvPolynomial τ r.k}
    (ha : ∀ i, IsRed r (a i) (A i)) (Q : MvPolynomial σ K) (P : MvPolynomial σ r.k)
    (hQ : IsRed r (Q : MvPowerSeries σ K) P) (hs : Q.support = P.support) :
    IsRed r (MvPolynomial.aeval a Q) (MvPolynomial.bind₁ A P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.bind₁, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', hs]
  refine isReduction_sum _ fun d _ => isReduction_mul ?_
    (isReduction_prod _ fun i _ => isReduction_pow (ha i) _)
  have hc : ‖MvPolynomial.coeff d Q‖ ≤ 1 := by
    have := hQ.2.1 d; rwa [MvPolynomial.coeff_coe] at this
  have e : r.res (MvPolynomial.coeff d Q) = MvPolynomial.coeff d P := by
    have := hQ.2.2 d; rwa [MvPolynomial.coeff_coe] at this
  have := isReduction_C (σ := τ) (r := r) hc
  rw [e] at this
  rw [MvPolynomial.algebraMap_eq]
  exact this

theorem isReduction_subst [Fintype σ] {a : σ → MvPowerSeries τ K} {A : σ → MvPolynomial τ r.k}
    (h0 : ∀ i, constantCoeff (a i) = 0) (ha : ∀ i, IsRed r (a i) (A i))
    {f : MvPowerSeries σ K} {P : MvPolynomial σ r.k} (hf : IsRed r f P) :
    IsRed r (MvPowerSeries.subst a f) (MvPolynomial.bind₁ A P) := by
  obtain ⟨Q, hQ, hs⟩ := exists_mvPolynomial_isReduction_support_eq r P
  have hsub : gn (f - (Q : MvPowerSeries σ K)) < 1 := unitGaussNorm_sub_lt_one_of_isReduction hf hQ
  have haS : HasSubst a := hasSubst_of_constantCoeff_zero h0
  have hr : ∀ i, IsInUnitTateAlgebra (a i) := fun i => (ha i).1
  have hi : ∀ i, HasIntegralCoeffs₃ (a i) := fun i => (ha i).2.1
  have hfQ := restricted_subst_and_unitGaussNorm_subst_le h0 hr hi (restrictedSeries_sub hf.1 hQ.1)
  have hQr : IsRed r (subst a (Q : MvPowerSeries σ K)) (MvPolynomial.bind₁ A P) := by
    rw [subst_coe]; exact isReduction_aeval ha Q P hQ hs
  refine isReduction_of_unitGaussNorm_sub_lt_one hQr (restricted_subst_and_unitGaussNorm_subst_le h0 hr hi hf.1).1 ?_
  rw [← subst_sub haS]; exact hfQ.2.trans_lt hsub

end

end AbsoluteGrothendieck.UltrametricPolydiscs
