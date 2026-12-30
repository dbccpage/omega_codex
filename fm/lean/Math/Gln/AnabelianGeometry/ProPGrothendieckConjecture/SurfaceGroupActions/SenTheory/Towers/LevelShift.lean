import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.CyclotomicNorms

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
private theorem p0 (m : ℕ) : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
theorem exists_nnnorm_pow_eq_innerRadius (c : AnnulusChart X) (j : ℕ) : ∃ r : Qb p, (r = 0 ∨ r = X.ζ (c.a + j) - 1) ∧ ‖r‖₊ ^ p ^ j = ‖c.ϖ‖₊ := by
  rcases c.rad with h | h
  · exact ⟨0, .inl rfl, by simp [h, (Fact.out : p.Prime).ne_zero]⟩
  refine ⟨_, .inr rfl, NNReal.eq ?_⟩
  have a := c.pos
  have := (Fact.out : p.Prime).one_lt
  rw [h, NNReal.coe_pow, coe_nnnorm, coe_nnnorm, ← pow_left_inj₀ (by positivity) (by positivity) (mul_ne_zero (p0 (p := p) (c.a - 1)) (show p - 1 ≠ 0 by omega)), norm_primitiveRoot_sub_one_pow₂ a (X.ep _).1,
    ← pow_mul, ← mul_assoc, ← pow_add, ← norm_primitiveRoot_sub_one_pow₂ (show 1 ≤ c.a + j by omega) (X.ep _).1]
  congr 3; omega
theorem PP_eq_PP_pow {t : X.Ω} {n : ℕ} (h : n ≠ 0) {Z Z' : Set (Qb p)} (e : ∀ z, z ∈ Z' ↔ z ^ n ∈ Z) : X.PP t Z' = X.PP (t ^ n) Z := by
  ext V
  have : t ∈ V ↔ t ^ n ∈ V := by rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le h]
  rw [mem_PP_iff₂, mem_PP_iff₂, ← this]
  exact and_congr_right fun v => and_congr_right fun m => by rw [place_ev_pow v m, e]
theorem valuation_sub_const_eq_max_iff_pow {t : X.Ω} {n : ℕ} (h : n ≠ 0) {z : Qb p} (hz : IsPrimitiveRoot z n) (w : Valuation X.Ω NNReal) (hw : ∀ a, w (X.c a) = ‖a‖₊) {r : NNReal} (r0 : r ≠ 0) :
    (∀ a, w (t - X.c a) = max r ‖a‖₊) ↔ ∀ a, w (t ^ n - X.c a) = max (r ^ n) ‖a‖₊ := by
  have mx : ∀ a : Qb p, max (r ^ n) ‖a ^ n‖₊ = max r ‖a‖₊ ^ n := fun a => by rw [nnnorm_pow]; exact ((pow_left_mono n).map_max).symm
  constructor
  · intro k a
    obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.pos_of_ne_zero h)
    have e := congrArg (aeval t) (X_pow_sub_C_eq_prod hz (Nat.pos_of_ne_zero h) (rfl : a ^ n = a ^ n))
    simp only [map_sub, map_prod, aeval_X_pow, aeval_X, aeval_C, ← c_eq_algebraMap₂] at e
    have z1 : ‖z‖₊ = 1 := (pow_eq_one_iff_of_nonneg zero_le h).1 (by rw [← nnnorm_pow, hz.pow_eq_one, nnnorm_one])
    rw [e, map_prod, mx]
    simp [-map_mul, k, z1]
  · intro k a
    have t0 : w t = r := by simpa [pow_left_inj₀ zero_le zero_le h] using k 0
    have M0 : 0 < max r ‖a‖₊ := lt_max_of_lt_left (pos_iff_ne_zero.2 r0)
    refine le_antisymm (by simpa only [t0, hw] using w.map_sub t (X.c a)) ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have := k (a ^ (n + 1))
    rw [mx, map_pow, ← Commute.geom_sum₂_mul (Commute.all _ _), map_mul, pow_succ] at this
    refine le_of_mul_le_mul_left (this.ge.trans (mul_le_mul_left (w.map_sum_le fun i hi => ?_) _)) (pow_pos M0 n)
    rw [map_mul, map_pow, map_pow, t0, hw]
    refine (mul_le_mul' (pow_le_pow_left' (le_max_left _ ‖a‖₊) _) (pow_le_pow_left' (le_max_right r _) _)).trans_eq ?_
    rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
theorem exists_chart_levelShift (c : AnnulusChart X) (j : ℕ) : ∃ c' : AnnulusChart X, (∀ m, c'.τ m = c.τ (m + j)) ∧ c'.a = c.a + j ∧ c'.Y = c.Y ∧ c'.Y0 = c.Y0 ∧ c'.UnramifiedElements = c.UnramifiedElements ∧ c'.LiesOverEnd = c.LiesOverEnd := by
  obtain ⟨r, hr, nr⟩ := exists_nnnorm_pow_eq_innerRadius c j
  have q := p0 (p := p) j
  have r0 : r = 0 ↔ c.ϖ = 0 := by rw [← nnnorm_eq_zero, ← nnnorm_eq_zero (a := c.ϖ), ← nr, pow_eq_zero_iff q]
  let c' : AnnulusChart X := ⟨fun m => c.τ (m + j), tau_transcendental_Qb c _, fun m => by rw [add_right_comm, c.rt], c.a + j, c.pos.trans (Nat.le_add_right _ _), r, hr, expand ℤ (p ^ j) c.g,
    c.un.1.elim fun i hi => ⟨i * p ^ j, by rwa [coeff_expand_mul (Nat.pos_of_ne_zero q)]⟩, fun h => by simpa [coeff_expand (Nat.pos_of_ne_zero q)] using c.un.2 (mt r0.2 h)⟩
  have e : c'.τ 0 ^ p ^ j = c.τ 0 := tau_add_pow_prime_pow_eq_tau c 0 j
  have z : ∀ z, z ∈ c'.Z ↔ z ^ p ^ j ∈ c.Z := fun z => by
    have nr' : ‖c.ϖ‖ = ‖r‖ ^ p ^ j := by simpa using congrArg NNReal.toReal nr.symm
    simp only [AnnulusChart.Z, Set.mem_ofPred_eq, c', expand_aeval, nr', norm_pow, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) q, pow_le_one_iff_of_nonneg (norm_nonneg _) q]
  have y0 : c'.Y0 = c.Y0 := by rw [AnnulusChart.Y0, AnnulusChart.Y0, ← e]; exact PP_eq_PP_pow q fun a => by simp [z, (Fact.out : p.Prime).ne_zero]
  refine ⟨c', fun _ => rfl, rfl, by rw [AnnulusChart.Y, AnnulusChart.Y, ← e]; exact PP_eq_PP_pow q z, y0, ?_, ?_⟩
  · ext f
    refine forall_congr' fun V => ⟨fun h m s hs k => h (y0 ▸ m) s ?_ k, fun h m s hs k => h (y0 ▸ m) s ?_ k⟩ <;> rw [mem_Fx_insert_Cs_iff] at hs ⊢ <;> refine ⟨?_, hs.2⟩
    · rw [← y0] at m
      obtain ⟨i, -, g⟩ := exists_apply_tau_eq_zeta_pow_mul c (mem_chartGroup_iff_fixes_coord.2 hs.1) (0 + j)
      have := ev_smul_apply_of_fixes_c m.1 hs.2 m.2.1
      replace g : s (c'.τ 0) = X.c (X.ζ (0 + j) ^ i) * c'.τ 0 := by rw [map_pow]; exact g
      rw [k, g, place_ev_c_mul m.1 _ m.2.1, mul_eq_right₀ m.2.2.2] at this
      rw [g, this, map_one, one_mul]
    · rw [← e, map_pow, hs.1]
  · ext w
    refine and_congr_right fun hw => ?_
    have k := fun r => valuation_sub_const_eq_max_iff_pow (t := c'.τ 0) q (X.ep j).1 w hw (r := r)
    rw [e] at k
    constructor
    · rintro ⟨b, b0, rfl | rfl, h⟩
      · exact ⟨1, b0, .inl rfl, by simpa using (k _ (nnnorm_ne_zero_iff.2 b0)).1 h⟩
      · exact ⟨_, mt r0.2 b0, .inr rfl, nr ▸ (k _ (nnnorm_ne_zero_iff.2 b0)).1 h⟩
    · rintro ⟨b, b0, rfl | rfl, h⟩
      · exact ⟨1, b0, .inl rfl, (k _ (nnnorm_ne_zero_iff.2 b0)).2 (by simpa using h)⟩
      · exact ⟨r, mt r0.1 b0, .inr rfl, (k _ (nnnorm_ne_zero_iff.2 (mt r0.1 b0))).2 (nr ▸ h)⟩
end ProPGrothendieck.SenTheoryCharts
