import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Inverse
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.GeometricallyIrreduciblePrime
open Polynomial

theorem root_series {K : Type} [Field K] {σ : Type} [Finite σ] (F : (MvPowerSeries σ K)[X]) (hF : F.Monic) (θ : K)
    (h0 : (F.map MvPowerSeries.constantCoeff).eval θ = 0)
    (h1 : (F.map MvPowerSeries.constantCoeff).derivative.eval θ ≠ 0) :
    ∃ Θ : MvPowerSeries σ K, F.eval Θ = 0 ∧ MvPowerSeries.constantCoeff Θ = θ := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal K) K := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
  have := ArtinSoluble.CA.isAdicComplete_mvPowerSeries (R := K) σ
  have hm : ∀ x : MvPowerSeries σ K, x ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ↔ MvPowerSeries.constantCoeff x = 0 := fun x => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
  have e : ∀ G : (MvPowerSeries σ K)[X],
      MvPowerSeries.constantCoeff (G.eval (MvPowerSeries.C θ)) = (G.map MvPowerSeries.constantCoeff).eval θ := fun G => by
    rw [Polynomial.eval_map, ← Polynomial.eval₂_at_apply, MvPowerSeries.constantCoeff_C]
  obtain ⟨Θ, hr, hΘ⟩ := HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal (MvPowerSeries σ K)) F hF
    (MvPowerSeries.C θ) ((hm _).2 ((e F).trans h0))
    (IsUnit.map _ (MvPowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [isUnit_iff_ne_zero, e, ← Polynomial.derivative_map]; exact h1)))
  refine ⟨Θ, hr, sub_eq_zero.1 ?_⟩
  simpa using (hm _).1 hΘ

theorem series_indep {F K : Type} [Field F] [Field K] [Algebra F K] {σ : Type} (θ : K) (Θ : MvPowerSeries σ K)
    (hΘ : MvPowerSeries.constantCoeff Θ = θ) (hint : IsIntegral F θ) (P : (MvPowerSeries σ F)[X])
    (hdeg : P.degree < (minpoly F θ).degree)
    (h : (P.map (MvPowerSeries.map (algebraMap F K))).eval Θ = 0) : P = 0 := by
  classical
  set D := (minpoly F θ).natDegree with hD
  have hlt : ∀ k, D ≤ k → P.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_degree_lt (by
    refine hdeg.trans_le ?_
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)]
    exact_mod_cast hk)
  have key : ∀ (m : ℕ) (e : σ →₀ ℕ), e.degree = m → ∀ k, MvPowerSeries.coeff e (P.coeff k) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro e he k
      let q : F[X] := ∑ i ∈ Finset.range D, Polynomial.monomial i (MvPowerSeries.coeff e (P.coeff i))
      have hc : ∀ (i : ℕ) (t : MvPowerSeries σ K),
          MvPowerSeries.coeff e (MvPowerSeries.map (algebraMap F K) (P.coeff i) * t) =
            algebraMap F K (MvPowerSeries.coeff e (P.coeff i)) * MvPowerSeries.constantCoeff t := fun i t => by
        rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (e, 0)]
        · rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        · rintro ⟨a, b⟩ hab hne
          simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          have hb : b ≠ 0 := fun hb => hne (by subst hb; rw [add_zero] at hab; rw [hab])
          have hb' : b.degree ≠ 0 := fun z => hb ((Finsupp.degree_eq_zero_iff b).1 z)
          have : a.degree < m := by
            rw [← he, ← hab, map_add]; omega
          simp [MvPowerSeries.coeff_map, ih _ this a rfl i]
        · intro hn; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero e)) hn
      have hq : Polynomial.aeval θ q = 0 := by
        have h' := congrArg (MvPowerSeries.coeff e) h
        rw [map_zero, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' _ (n := D + P.natDegree + 1) (by omega), map_sum] at h'
        simp only [hc, map_pow, hΘ] at h'
        rw [← Finset.sum_subset (Finset.range_subset_range.2 (show D ≤ D + P.natDegree + 1 by omega))] at h'
        · simp only [q, map_sum, Polynomial.aeval_monomial]; exact h'
        · intro i _ hi
          simp [hlt i (by simpa using hi)]
      have hqd : q = 0 := by
        by_contra hne
        have h2 : (minpoly F θ).degree ≤ q.degree := minpoly.degree_le_of_ne_zero F θ hne hq
        rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), Polynomial.degree_eq_natDegree hne, Nat.cast_le] at h2
        have h3 : q.natDegree ≤ D - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
          (Polynomial.natDegree_monomial_le _).trans (by have := Finset.mem_range.1 hi; omega)
        have h4 : 0 < D := minpoly.natDegree_pos hint
        omega
      rcases lt_or_ge k D with hk | hk
      · have := congrArg (fun r : F[X] => r.coeff k) hqd
        simpa [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hk] using this
      · simp [hlt k hk]
  exact Polynomial.ext fun k => MvPowerSeries.ext fun e => by simpa using key _ e rfl k

end ArtinAllFieldsProofs.GeometricallyIrreduciblePrime
