import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.W Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : A.P.Su p} {O : OpenSubgroup Y.Q} {e τ : O.toSubgroup →* Multiplicative ℤ_[p]} (ft : FT) {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} (na : IsNonarchimedean v)
  (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {s ξ μ : T.KK} {ρ σ : ℝ} (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af O) s) (ds : D s = 1) (l : IsLeadApproximation T v D ζ τ μ σ) (h : v μ = σ)
include ft na cv z sm ds l h
theorem valuation_af_eq_of_mem_fixed_layer (lo : ‖ζ 1 - 1‖ < σ) (k) (d : O.toSubgroup) {a} (o : a ∈ fx (Qb p) T.af (B.CharacterLevelSubgroup₂ τ k)) : v (T.af d a) = v a := by
  obtain ⟨I, hI, cI, kv⟩ := (K.lu_holds₂ p Y T v D ζ O s na cv z sm).1
  obtain ⟨g, gI, hg⟩ := exists_inertia_not_dvd_of_large_class ft na cv z sm ds l h lo
  obtain ⟨g, gI, hg⟩ := x_on l.1 cI (hI.ge gI) hg (τ d)
  rw [← mul_inv_cancel_left g.1 d, map_mul, RingAut.mul_apply, kv _ gI, (tower_mem_fixedField_iff T _ _).1 o (g.1⁻¹ * d) ((B.mem_Lk_iff τ k _).2 ⟨(g⁻¹ * d).2, show _ ∣ (τ (g⁻¹ * d)).toAdd by simp [hg]⟩)]
theorem x_in (l0 : IsLeadApproximation T v D ζ e ξ ρ) (w0 : v ξ = ρ) (lt : ρ < σ) (lo : ‖ζ 1 - 1‖ < ρ) {I : Subgroup Y.Q} (hI : (I : Set Y.Q) = A.P.DistinguishedElements T v) (cI : IsClosed (I : Set Y.Q)) :
    (∃ d : O.toSubgroup, d.1 ∈ I ∧ τ d = ofAdd 1) ∧ ∃ a : O.toSubgroup, a.1 ∈ I ∧ τ a = 1 ∧ ¬ (p : ℤ_[p]) ∣ (e a).toAdd := by
  obtain ⟨d, dI, hd⟩ := exists_inertia_not_dvd_of_large_class ft na cv z sm ds l h (lo.trans lt)
  choose u uI hu using x_on l.1 cI (hI.ge dI) hd
  refine ⟨⟨_, uI _, hu _⟩, ?_⟩
  obtain ⟨j, j1, c, j2⟩ : ∃ j : ℕ, j < p ^ 1 ∧ (p : ℤ_[p]) ^ 1 ∣ -(e (u (ofAdd 1))).toAdd - j := ⟨_, PadicInt.appr_lt _ 1, g2_as _ 1⟩
  rw [pow_one] at j1
  obtain ⟨y, yI, hy⟩ : ∃ y : O.toSubgroup, y.1 ∈ A.P.DistinguishedElements T v ∧ ¬ (p : ℤ_[p]) ∣ ((e * τ ^ j) y).toAdd := by
    obtain rfl | j0 := eq_or_ne j 0
    · rw [pow_zero, mul_one]; exact exists_inertia_not_dvd_of_large_class ft na cv z sm ds l0 w0 lo
    have wj : v (j * μ) = σ := by rw [map_mul, h, s0_nat cv, Padic.norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt j0.bot_lt j1)), one_mul]
    have : ∀ i : ℕ, IsLeadApproximation T v D ζ (e * τ ^ i) (ξ + i * μ) σ := fun i => by
      induction i with
      | zero => rw [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]; exact lead_mono_radius l0 lt.le
      | succ i q => rw [pow_succ, ← mul_assoc, Nat.cast_succ, add_one_mul, ← add_assoc]; exact w_ad na cv z sm q l
    exact exists_inertia_not_dvd_of_large_class ft na cv z sm ds (this j) ((abv_eq_of_abv_sub_lt₂ na (by rwa [add_sub_cancel_right, w0, wj])).trans wj) (lo.trans lt)
  obtain ⟨x, hz⟩ := g2_as (τ y).toAdd 1
  generalize (τ y).toAdd.appr 1 = n at hz
  refine ⟨y * (u (ofAdd 1) ^ n * u (ofAdd x) ^ p)⁻¹, I.mul_mem (hI.ge yI) (I.inv_mem (I.mul_mem (I.pow_mem (uI (ofAdd 1)) n) (I.pow_mem (uI (ofAdd x)) p))), toAdd.injective ?_, fun ⟨r, hr⟩ => hy ⟨r + (e (u (ofAdd x))).toAdd + j * x - n * c, ?_⟩⟩
  · simp only [map_mul, map_inv, map_pow, hu, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, toAdd_one]
    linear_combination hz
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, nsmul_eq_mul] at hr ⊢
  linear_combination hr + j * hz - n * j2
end ProPGrothendieck.CurveTowers.X
