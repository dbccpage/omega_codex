import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceForm.FormOnCycles

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det1
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : ChainFormData p)
attribute [local instance] instIsDomainPadicIntMvPowerSeries

theorem exists_prime_of_uniqueFactorization (hF : UniqueFactorizationMonoid (padicIntMvPowerSeries p A.h)) : ∃ π : padicIntMvPowerSeries p A.h, Prime π := by
  have h1 : (MvPowerSeries.C (p : ℤ_[p]) : padicIntMvPowerSeries p A.h) ≠ 0 := fun h => by
    have := congrArg MvPowerSeries.constantCoeff h
    simp only [MvPowerSeries.constantCoeff_C, map_zero] at this
    exact (PadicInt.irreducible_p (p := p)).ne_zero this
  have h2 : ¬ IsUnit (MvPowerSeries.C (p : ℤ_[p]) : padicIntMvPowerSeries p A.h) := fun h => by
    have := h.map MvPowerSeries.constantCoeff
    simp only [MvPowerSeries.constantCoeff_C] at this
    exact (PadicInt.irreducible_p (p := p)).not_isUnit this
  obtain ⟨π, hπ, -⟩ := WfDvdMonoid.exists_irreducible_factor h2 h1
  exact ⟨π, UniqueFactorizationMonoid.irreducible_iff_prime.1 hπ⟩

theorem b_sum_left {n : ℕ} (β : Fin n → padicIntMvPowerSeries p A.h) (v : Fin n → A.P) (w : A.P) :
    A.b (∑ i, β i • v i) w = ∑ i, β i * A.b (v i) w := by
  simp only [← formLeftLinearMap_apply, map_sum, map_smul, smul_eq_mul]

theorem gram_det_ne_zero_of_linearIndependent (hA : A.Ok) (h1 : Module.finrank (padicIntMvPowerSeries p A.h) A.rad = 1) {r : ℕ}
    (hr : Module.finrank (padicIntMvPowerSeries p A.h) A.J = r + 1) (m : Fin r → A.P) (hm : ∀ i, m i ∈ A.J)
    (hi : LinearIndependent (padicIntMvPowerSeries p A.h) (Fin.cons A.ρ m : Fin (r + 1) → A.P)) :
    (Matrix.of fun i j => A.b (m i) (m j)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, e⟩ := exists_vecMul_eq_zero_iff.2 h0
  have hz : ∑ i, v i • m i ∈ A.J := A.J.sum_mem fun i _ => A.J.smul_mem _ (hm i)
  have hrad : ∑ i, v i • m i ∈ A.rad := (ap_mem_rad A).2 ⟨hz, b_eq_zero_of_cycle_of_orthogonal A hA hr m hm hi _ (hA.2.2.2.2.2.2 _ hz)
    fun j => by rw [b_sum_left]; exact congrFun e j⟩
  have h2 : LinearIndependent (padicIntMvPowerSeries p A.h) ![A.ρ, ∑ i, v i • m i] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have := Fintype.linearIndependent_iff.1 hi (Fin.cons s fun i => t * v i) (by
      rw [Fin.sum_univ_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ, Finset.smul_sum, smul_smul] using hst)
    refine ⟨this 0, ?_⟩
    by_contra ht
    exact hv (funext fun i => (mul_eq_zero.1 (this i.succ)).resolve_left ht)
  have := le_finrank_of_linearIndependent_mem A.rad _ (fun i => by fin_cases i; exacts [ap_rho_mem_rad A hA, hrad]) h2
  exact absurd (this.trans_eq h1) (by norm_num)

theorem exists_traceFormData (hF : UniqueFactorizationMonoid (padicIntMvPowerSeries p A.h)) (hA : A.Ok)
    (hρ : ∀ π : padicIntMvPowerSeries p A.h, Prime π → ∃ i, ¬ π ∣ A.ρ i) (h1 : Module.finrank (padicIntMvPowerSeries p A.h) A.rad = 1) {r : ℕ}
    (hr : Module.finrank (padicIntMvPowerSeries p A.h) A.J = r + 1) : ∃ m a lam g, A.WedgeDeterminantFactorisation r m a lam g := by
  classical
  obtain ⟨π, hπ⟩ := exists_prime_of_uniqueFactorization A hF
  have h0 : A.ρ ≠ 0 := fun h => by
    obtain ⟨i, hi⟩ := hρ π hπ
    exact hi (by rw [h]; exact dvd_zero π)
  obtain ⟨m, hm, hi⟩ := exists_linearIndependent_cons_mem A.J A.ρ hA.2.2.2.2.2.1 h0 r hr.ge
  obtain ⟨I, hI⟩ := exists_columnMinor_ne_zero _ hi
  obtain ⟨inst⟩ : Nonempty (NormalizedGCDMonoid (padicIntMvPowerSeries p A.h)) := inferInstance
  obtain ⟨lam, hlam, hg⟩ := Finset.extract_gcd (s := Finset.univ)
    (columnMinor (Fin.cons A.ρ m : Fin (r + 1) → A.P)) ⟨I, Finset.mem_univ _⟩
  set a := Finset.univ.gcd (columnMinor (Fin.cons A.ρ m : Fin (r + 1) → A.P))
  have hN := fun I => hlam I (Finset.mem_univ I)
  have ha : a ≠ 0 := fun h => hI (by rw [hN, h, zero_mul])
  have hl : ∀ π : padicIntMvPowerSeries p A.h, Prime π → ∃ I, ¬ π ∣ lam I := by
    intro π hπ
    by_contra hc
    push Not at hc
    exact hπ.not_dvd_one (hg ▸ Finset.dvd_gcd fun I _ => hc I)
  have hd := fun i => hA.2.2.2.2.2.2 _ (hm i)
  have he : ∀ i j : Fin r, j.val = i.val → m j = m i := fun i j h => by rw [Fin.ext h]
  obtain ⟨g, hg⟩ := mul_inv_dvd_det_b_of_cycles A hF hA hρ (e := 0) m a lam ha hN hl rfl m m he he hd hd
  exact ⟨m, a, lam, g, hm, ha, fun h => gram_det_ne_zero_of_linearIndependent A hA h1 hr m hm hi (hg.trans (by rw [h, mul_zero])), hN, hl, hg⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det1
