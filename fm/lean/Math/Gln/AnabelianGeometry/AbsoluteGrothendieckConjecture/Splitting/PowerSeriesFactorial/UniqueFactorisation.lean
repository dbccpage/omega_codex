import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.Regularity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.PrimeElement

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime]

theorem prime_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {q : R} (hq : Prime q) :
    Prime (e q) := by
  refine ⟨by simpa using hq.ne_zero, fun hu => hq.not_isUnit (by simpa using hu.map e.symm),
    fun a b hab => ?_⟩
  have : q ∣ e.symm a * e.symm b := by simpa using map_dvd e.symm hab
  rcases hq.dvd_or_dvd this with h | h
  · left; simpa using map_dvd e h
  · right; simpa using map_dvd e h

theorem finsupp_cons_zero_eq_single {h : ℕ} (d : ℕ) : Finsupp.cons d (0 : Fin h →₀ ℕ) = Finsupp.single 0 d := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp
  · simp [Finsupp.single_apply]

theorem map_residue_finSuccEquiv_ne_zero {h : ℕ} {F : MvPowerSeries (Fin (h + 1)) ℤ_[p]} {d : ℕ}
    (hd : ¬ (p : ℤ_[p]) ∣ coeff (Finsupp.single 0 d) F) :
    (finSuccEquiv ℤ_[p] h F).map (residue (MvPowerSeries (Fin h) ℤ_[p])) ≠ 0 := by
  intro h0
  have := congrArg (PowerSeries.coeff d) h0
  rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, mem_maximalIdeal_iff_dvd_constantCoeff,
    ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv, finsupp_cons_zero_eq_single] at this
  exact hd this

theorem uniqueFactorizationMonoid_of_forall_lt (h : ℕ) (ih : ∀ h' < h, UniqueFactorizationMonoid (padicIntMvPowerSeries p h')) :
    UniqueFactorizationMonoid (padicIntMvPowerSeries p h) := by
  rw [UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime]
  intro P hP0 hP
  obtain ⟨f, hfP, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  by_cases hpP : (p : padicIntMvPowerSeries p h) ∈ P
  · exact ⟨_, hpP, prime_natCast_mvPowerSeries⟩
  obtain ⟨k, g, rfl, hg⟩ := seriesFactorial_primePowerFactor hf0
  have hgP : g ∈ P := (hP.mem_or_mem hfP).resolve_left (fun hk => hpP (hP.mem_of_pow_mem k hk))
  cases h with
  | zero =>
    exfalso
    have hu : IsUnit g := by
      rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
      by_contra hc
      apply hg
      rw [prime_dvd_iff_forall_dvd_coeff]
      intro e
      rw [Subsingleton.elim e 0]
      exact padicInt_not_isUnit_iff_dvd.mp hc
    exact hP.ne_top (P.eq_top_of_isUnit_mem hgP hu)
  | succ h =>
    haveI := ih h (Nat.lt_succ_self h)
    obtain ⟨N, d, hd⟩ := exists_not_dvd_coeff_push_shearMatrix hg
    let φ := (finSuccEquiv ℤ_[p] h).toRingEquiv
    let ψ : PowerSeries (MvPowerSeries (Fin h) ℤ_[p]) ≃+* padicIntMvPowerSeries p (h + 1) :=
      φ.symm.trans (shearAutomorphism (p := p) h N).symm
    have : P.IsPrime := hP
    have hQ : (P.comap ψ).IsPrime := Ideal.comap_isPrime ψ P
    have hGQ : finSuccEquiv ℤ_[p] h (shearAutomorphism h N g) ∈ P.comap ψ := by
      rw [Ideal.mem_comap]
      have : ψ (finSuccEquiv ℤ_[p] h (shearAutomorphism h N g)) = g := by
        simp [ψ, φ]
      rw [this]; exact hgP
    have hreg := map_residue_finSuccEquiv_ne_zero (h := h) (F := shearAutomorphism h N g) (by rw [shearAutomorphism_apply]; exact hd)
    obtain ⟨q, hqQ, hq⟩ := dist_prime hreg hGQ
    exact ⟨ψ q, Ideal.mem_comap.mp hqQ, prime_map_ringEquiv ψ hq⟩

theorem uniqueFactorizationMonoid_padicPowerSeries (h : ℕ) : UniqueFactorizationMonoid (padicIntMvPowerSeries p h) :=
  Nat.strong_induction_on h fun h ih => uniqueFactorizationMonoid_of_forall_lt h ih

end AbsoluteGrothendieck.WeightTowerSplitting.Fact
