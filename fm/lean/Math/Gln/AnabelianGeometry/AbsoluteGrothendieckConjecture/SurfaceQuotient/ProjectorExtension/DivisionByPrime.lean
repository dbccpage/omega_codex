import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.ChainsModPrime
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.SeriesDecomposition

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W : Subgroup F} {L : SurfaceTowerFloor p ρ W} {V : Subgroup F}
open MvPowerSeries

theorem constantCoeff_quotBoundary (A : Act L V) (t : TT L) : constantCoeff (A.dT t) = 0 := by
  obtain ⟨z, rfl⟩ := ex_cl_surj L t
  rw [A.degree_class]
  show constantCoeff (∑ j : ProPSurfaceGroupDuality.Gen L.g 0, ((L.ψ (L.s j) : padicIntMvPowerSeries p L.h) - 1) * z j) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_mul, map_sub, map_one, L.ψ_eq,
    show constantCoeff (th p (L.ab (L.s j))) = 1 from AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.grp_cc _, sub_self, zero_mul]

theorem exists_quotBoundary_eq_of_constantCoeff (A : Act L V) (s : padicIntMvPowerSeries p L.h) (hs : constantCoeff s = 0) : ∃ n : TT L, A.dT n = s := by
  choose y hy using exists_quotBoundary_chain_eq_X A
  refine ⟨∑ i : Fin L.h, AbsoluteGrothendieck.W71.Ti.firstVariableQuotient s i • A.D (y i), ?_⟩
  conv_rhs => rw [AbsoluteGrothendieck.W71.Ti.eq_C_add_sum_X_mul_firstVariableQuotient s, hs, map_zero, zero_add]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hy, smul_eq_mul, mul_comm]

theorem eq_of_smul_eq_smul_of_ne_zero (A : Act L V) {a : padicIntMvPowerSeries p L.h} (ha : a ≠ 0) {x y : TT L} (h : a • x = a • y) : x = y :=
  sub_eq_zero.mp ((A.tf a (x - y) (by rw [smul_sub, h, sub_self])).resolve_left ha)

theorem ex_not_dvd_X {h : ℕ} (i : Fin h) : ¬ (p : padicIntMvPowerSeries p h) ∣ X i := by
  rw [← ex_red_eq_zero, ex_red_X]
  exact ex_X_ne_zero i

theorem ex_mod_id {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (a d q : R) (g f m n n' s : M)
    (h1 : a • g - d • f = q • s) (h2 : f - a • m = q • n) :
    a • (g - d • (m - q • n')) = q • (s + d • (n + a • n')) := by
  linear_combination (norm := module) h1 + d • h2

theorem ex_step_m (A : Act L V) (hh : 3 ≤ L.h) (G : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L) (hd : ∀ t : TT L, A.dT (G t) = 0)
    (hG : ∀ t : TT L, A.dT t = 0 → ∃ s : TT L, G t = (p : padicIntMvPowerSeries p L.h) • s) :
    ∃ m : TT L, A.dT m = 0 ∧ ∀ t : TT L, ∃ s : TT L, G t - A.dT t • m = (p : padicIntMvPowerSeries p L.h) • s := by
  choose y hy using exists_quotBoundary_chain_eq_X A
  have hrl : ∀ a b : Fin L.h, ∃ s : TT L, (X a : padicIntMvPowerSeries p L.h) • G (A.D (y b)) -
      (X b : padicIntMvPowerSeries p L.h) • G (A.D (y a)) = (p : padicIntMvPowerSeries p L.h) • s := by
    intro a b
    rw [← map_smul, ← map_smul, ← map_sub]
    apply hG
    rw [map_sub, map_smul, map_smul, hy, hy, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  let i0 : Fin L.h := ⟨0, by omega⟩
  obtain ⟨m, n, hm⟩ := ex_T2 A (i0 := i0) (i1 := ⟨1, by omega⟩) (i2 := ⟨2, by omega⟩) (by simp [i0])
    (by simp [i0]) (by simp) _ _ _ (hrl _ _) (hrl _ _) (hrl _ _)
  have h1 := congrArg A.dT hm
  rw [map_sub, map_smul, map_smul, hd, smul_eq_mul, smul_eq_mul] at h1
  obtain ⟨s, hs⟩ := ex_p_dvd_X_mul i0 (a := A.dT m) ⟨-A.dT n, by linear_combination -h1⟩
  have hc : constantCoeff s = 0 := by
    have h2 := constantCoeff_quotBoundary A m
    rw [hs, map_mul, map_natCast] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨n', hn'⟩ := exists_quotBoundary_eq_of_constantCoeff A s hc
  refine ⟨m - (p : padicIntMvPowerSeries p L.h) • n', by rw [map_sub, map_smul, hn', hs, smul_eq_mul, sub_self], fun t => ?_⟩
  obtain ⟨s1, hs1⟩ := hG ((X i0 : padicIntMvPowerSeries p L.h) • t - A.dT t • A.D (y i0))
    (by rw [map_sub, map_smul, map_smul, hy, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  rw [map_sub, map_smul, map_smul] at hs1
  refine ex_T1 A (by omega) (X i0) (ex_not_dvd_X i0) _ (s1 + A.dT t • (n + (X i0 : padicIntMvPowerSeries p L.h) • n')) ?_
  exact ex_mod_id _ _ _ _ _ _ _ _ _ hs1 hm

theorem ex_step (A : Act L V) (hh : 3 ≤ L.h) (G : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L) (hd : ∀ t : TT L, A.dT (G t) = 0)
    (hG : ∀ t : TT L, A.dT t = 0 → ∃ s : TT L, G t = (p : padicIntMvPowerSeries p L.h) • s) :
    ∃ G' : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L, (∀ t : TT L, A.dT (G' t) = 0) ∧
      ∀ t : TT L, A.dT t = 0 → (p : padicIntMvPowerSeries p L.h) • G' t = G t := by
  obtain ⟨m, hm, hs⟩ := ex_step_m A hh G hd hG
  choose g hg using hs
  refine ⟨⟨⟨g, fun x y => eq_of_smul_eq_smul_of_ne_zero A ex_p_ne_zero ?_⟩, fun a x => eq_of_smul_eq_smul_of_ne_zero A ex_p_ne_zero ?_⟩, fun t => ?_,
    fun t ht => ?_⟩
  · rw [smul_add, ← hg, ← hg, ← hg, map_add, map_add, add_smul]
    abel
  · show (p : padicIntMvPowerSeries p L.h) • g (a • x) = (p : padicIntMvPowerSeries p L.h) • a • g x
    rw [smul_comm, ← hg, ← hg, map_smul, map_smul, smul_sub, smul_assoc]
  · have h := congrArg A.dT (hg t)
    rw [map_sub, map_smul, map_smul, hd, hm, smul_zero, sub_zero, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left ex_p_ne_zero
  · show (p : padicIntMvPowerSeries p L.h) • g t = G t
    rw [← hg, ht, zero_smul, sub_zero]

theorem ex_iter (A : Act L V) (hh : 3 ≤ L.h) (e : ℕ) : ∀ G : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L,
    (∀ t : TT L, A.dT (G t) = 0) → (∀ t : TT L, A.dT t = 0 → ∃ s : TT L, G t = (p : padicIntMvPowerSeries p L.h) ^ e • s) →
    ∃ G' : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L, (∀ t : TT L, A.dT (G' t) = 0) ∧
      ∀ t : TT L, A.dT t = 0 → (p : padicIntMvPowerSeries p L.h) ^ e • G' t = G t := by
  induction e with
  | zero => exact fun G hd _ => ⟨G, hd, fun t _ => by rw [pow_zero, one_smul]⟩
  | succ e ih =>
    intro G hd hG
    obtain ⟨G1, hd1, h1⟩ := ex_step A hh G hd fun t ht => by
      obtain ⟨s, hs⟩ := hG t ht
      exact ⟨_, by rw [hs, pow_succ', mul_smul]⟩
    obtain ⟨G2, hd2, h2⟩ := ih G1 hd1 fun t ht => by
      obtain ⟨s, hs⟩ := hG t ht
      exact ⟨s, eq_of_smul_eq_smul_of_ne_zero A ex_p_ne_zero (by rw [h1 t ht, hs, pow_succ', mul_smul])⟩
    exact ⟨G2, hd2, fun t ht => by rw [pow_succ', mul_smul, h2 t ht, h1 t ht]⟩

theorem exists_eq_prime_pow_smul_of_not_dvd (A : Act L V) (hh : 2 ≤ L.h) (a : padicIntMvPowerSeries p L.h) (ha : ¬ (p : padicIntMvPowerSeries p L.h) ∣ a) (e : ℕ) :
    ∀ t s : TT L, a • t = (p : padicIntMvPowerSeries p L.h) ^ e • s → ∃ s' : TT L, t = (p : padicIntMvPowerSeries p L.h) ^ e • s' := by
  induction e with
  | zero => exact fun t _ _ => ⟨t, by rw [pow_zero, one_smul]⟩
  | succ e ih =>
    intro t s h
    rw [pow_succ', mul_smul] at h
    obtain ⟨t1, rfl⟩ := ex_T1 A hh a ha t _ h
    obtain ⟨s', hs'⟩ := ih t1 s (eq_of_smul_eq_smul_of_ne_zero A ex_p_ne_zero (by rw [smul_comm, h]))
    exact ⟨s', by rw [hs', pow_succ', mul_smul]⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
