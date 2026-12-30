import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.UniqueFactorisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.Elimination
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.ZeroCount

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def inverseShearPoint {h : ℕ} (N : ℕ) (ζ : Fin (h + 1) → ℂ_[p]) : Fin (h + 1) → ℂ_[p] :=
  fun i => ev p ζ (grp p (shearMatrixInv p h N i))

theorem tau_ev {h k : ℕ} (N : ℕ) {ζ : Fin (h + 1) → ℂ_[p]} (hζ : ζ ∈ Lev p (h + 1) k)
    (x : padicIntMvPowerSeries p (h + 1)) : ev p ζ ((shearAutomorphism h N).symm x) = ev p (inverseShearPoint N ζ) x := by
  have : (shearAutomorphism h N).symm x = push p (shearMatrixInv p h N) x := pushRingHom_apply _ x
  rw [this]
  exact ((IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) (h + 1)).2.2 k ζ hζ).2.2.1 _ _ x

theorem inverseShearPoint_mem_lev {h k : ℕ} (N : ℕ) {ζ : Fin (h + 1) → ℂ_[p]} (hζ : ζ ∈ Lev p (h + 1) k) :
    inverseShearPoint N ζ ∈ Lev p (h + 1) k := by
  intro i
  rw [inverseShearPoint, ((IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) (h + 1)).2.2 k ζ hζ).2.1, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, hζ j, one_pow]

theorem injOn_inverseShearPoint {h k : ℕ} (N : ℕ) : Set.InjOn (inverseShearPoint (p := p) (h := h) N) (Lev p (h + 1) k) := by
  intro ζ hζ ξ hξ he
  funext i
  have h1 := tau_ev N hζ (shearAutomorphism h N (grp p (Pi.single i 1)))
  have h2 := tau_ev N hξ (shearAutomorphism h N (grp p (Pi.single i 1)))
  rw [RingEquiv.symm_apply_apply, ev_grp_single₂ hζ] at h1
  rw [RingEquiv.symm_apply_apply, ev_grp_single₂ hξ] at h2
  rw [h1, h2, he]

theorem common_zeros_count_of_no_common_prime : Cnt_Cut p := by
  intro h ι _ f hh hf
  obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  have hU := uniqueFactorizationMonoid_padicPowerSeries (p := p) h
  obtain ⟨i0, hi0⟩ := hf _ prime_natCast_mvPowerSeries
  obtain ⟨N, d, hd⟩ := exists_not_dvd_coeff_push_shearMatrix hi0
  let ψ : PowerSeries (padicIntMvPowerSeries p h) ≃+* padicIntMvPowerSeries p (h + 1) :=
    (finSuccEquiv ℤ_[p] h).toRingEquiv.symm.trans (shearAutomorphism (p := p) h N).symm
  have hψ : ∀ x, ψ x = (shearAutomorphism h N).symm ((finSuccEquiv ℤ_[p] h).symm x) := fun _ => rfl
  have hreg : (ψ.symm (f i0)).map (IsLocalRing.residue (padicIntMvPowerSeries p h)) ≠ 0 :=
    map_residue_finSuccEquiv_ne_zero (h := h) (F := shearAutomorphism h N (f i0)) (by rw [shearAutomorphism_apply]; exact hd)
  obtain ⟨W, u, H⟩ := PowerSeries.exists_isWeierstrassFactorization hreg
  let I : Ideal (PowerSeries (padicIntMvPowerSeries p h)) := Ideal.span (Set.range fun i => ψ.symm (f i))
  have hfI : ∀ i, ψ.symm (f i) ∈ I := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hWI : (W : PowerSeries (padicIntMvPowerSeries p h)) ∈ I := by
    have := hfI i0
    rw [H.eq_mul] at this
    exact (Ideal.mul_unit_mem_iff_mem I H.isUnit).mp this
  obtain ⟨D, hD, hDI⟩ := exists_C_mem_of_distinguished_of_no_common_prime H.isDistinguishedAt hWI (fun q hq => by
    obtain ⟨i, hi⟩ := hf _ (prime_map_ringEquiv ψ hq)
    exact ⟨_, hfI i, fun hx => hi (by simpa using map_dvd ψ hx)⟩)
  obtain ⟨M, hM⟩ := zero_cnt hD
  refine ⟨W.natDegree * M, fun k => ?_⟩
  have h1 := cnt_fib k H.isDistinguishedAt.monic D
  have h2 := le_trans (Set.ncard_le_ncard_of_injOn
    (s := {ζ | ζ ∈ Lev p (h + 1) k ∧ ∀ i, ev p ζ (f i) = 0}) (inverseShearPoint N) (by
      rintro ζ ⟨hζ, hz⟩
      obtain ⟨E, hE, -, -⟩ := ((IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) (h + 1)).2.2 k ζ hζ).1
      have hk : I ≤ RingHom.ker (E.comp ψ.toRingHom) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        show E (ψ (ψ.symm (f i))) = 0
        rw [RingEquiv.apply_symm_apply, hE, hz]
      have hx : ∀ x ∈ I, ev p (inverseShearPoint N ζ) ((finSuccEquiv ℤ_[p] h).symm x) = 0 := fun x hx => by
        rw [← tau_ev N hζ, ← hψ, ← hE]
        exact hk hx
      exact ⟨inverseShearPoint_mem_lev N hζ, hx _ hWI, hx _ hDI⟩)
    ((injOn_inverseShearPoint (k := k) N).mono fun ζ hζ => hζ.1)
    ((lev_finite₂ (h + 1) k).subset fun ζ hζ => hζ.1)) h1
  refine le_trans (Nat.mul_le_mul_right _ h2) ?_
  rw [two_mul, pow_add, mul_add_one k h, pow_add, mul_assoc, mul_assoc, ← mul_assoc _ (p ^ k), ← mul_assoc M]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hM k))

end AbsoluteGrothendieck.WeightTowerSplitting.Fact
