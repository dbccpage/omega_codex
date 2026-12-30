import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative Subgroup Topology
open ProPGrothendieck.CurveTowers.T.K (isNearInDegree isNearInDegree_pow_refl m2_of' m2_tr m2_mu isNearInDegree_pow m2_dp)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p} (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)

variable (X) in
def twM (b : ℝ) : Prop := ∀ (L : IntermediateField (Qb p) X.T.KK) (θ η : Qb p) (G y g : X.T.KK) (σ : X.T.KK ≃ₐ[L] X.T.KK) (r : ℝ), IsRadicialStep X.v X.D L θ η G y g σ →
  X.v (X.D G) ^ 20 * ‖θ - 1‖ ^ 20 ≤ r ^ 20 * p → ∀ f ∈ L⟮y⟯, ∀ n : X.T.KK, n = ∏ i ∈ Finset.range p, (σ ^ i) f → X.v (X.D n / n) ≤ r → X.v (p * X.D y / y) ≤ r →
  X.v ((p * X.D f / f) ^ p - (p * X.D y / y) ^ (p - 1) * (X.D n / n)) ≤ (b * r) ^ p

include z
theorem tw_step {b c r : ℝ} (mp : twM X b) (bc : b ≤ c) (c0 : 2⁻¹ ≤ c) (c1 : c ≤ 1) (U W : OpenSubgroup X.P) (le : W.toSubgroup ≤ U.toSubgroup) {s y : X.T.KK}
    (sm : IsSmoothWithCoordinate X.v X.D (fx _ X.T.af U) s) (sr : X.v (X.D s) ≤ r) (h : y ^ p ∈ fx (Qb p) X.T.af U) (n : y ∉ fx (Qb p) X.T.af U) (st : ∀ a : U.toSubgroup, a.1 ∈ W ↔ X.T.af a y = y)
    (hin : ∀ u ∈ U, ∃ d ∈ X.TowerInertiaSet X.v, d ∈ U ∧ X.T.af d y = X.T.af u y) :
    ∃ s', IsSmoothWithCoordinate X.v X.D (fx _ X.T.af W) s' ∧ X.v (X.D s') ≤ r / X.v p ∧ ∀ [(W.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex] (l : W.toSubgroup.subgroupOf U.toSubgroup →* Multiplicative ℤ_[p]) w,
      Km X.T ζ (MonoidHom.comp l ((inclusion le).codRestrict (W.toSubgroup.subgroupOf U.toSubgroup) fun d => d.2)) 1 w →
      ∃ ν, Km X.T ζ (MonoidHom.transfer l) 1 ν ∧ isNearInDegree X.v r c p ((p * (p * X.D w / w)) ^ p) ((p * X.D y / y) ^ (p - 1) * (p * X.D ν / ν)) := by
  have pp := hp.out
  have y0 : y ≠ 0 := fun o => n (o ▸ zero_mem _)
  obtain ⟨θ, u, σ, t, e1, e2, ad, tf⟩ := tw_grp z U W h n st le
  obtain ⟨d, dI, dU, dy⟩ := hin u u.2
  obtain ⟨w', w1, w2, w3⟩ := m2E_logDeriv_norm_step X.gd.1 X.gd.2.1 sm sr c0 c1 t e1 y0 h dI dU (dy.trans e2) ad bc fun η G x g => mp _ θ η G x g σ r
  refine ⟨w', w1, w2, fun l w k => ⟨∏ i ∈ Finset.range p, (σ ^ i) w, tf l 1 w k, ?_⟩⟩
  have kN := tf l 1 w k
  generalize hN : ∏ i ∈ Finset.range p, (σ ^ i) w = ν at kN ⊢
  have b1 : X.v (p * X.D ν / ν) ≤ r := by
    have := (valuation_mul_logDeriv_le_of_pow_mem sm pp.ne_zero (by simpa using kummerRoot_pow_mem_fixedField₂ z kN)).trans sr
    exact this
  have E := w3 _ (kummerRoot_pow_mem_fixedField₂ z k) (ν ^ p ^ 1) (by rw [← hN, ← Finset.prod_pow]; simp only [map_pow]) (by
    rwa [m2_dp X.D ν (pow_ne_zero _ pp.ne_zero), Nat.cast_pow, pow_one])
  rwa [mul_div_assoc, m2_dp X.D ν (pow_ne_zero _ pp.ne_zero), m2_dp X.D w (pow_ne_zero _ pp.ne_zero), Nat.cast_pow, pow_one] at E

end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
