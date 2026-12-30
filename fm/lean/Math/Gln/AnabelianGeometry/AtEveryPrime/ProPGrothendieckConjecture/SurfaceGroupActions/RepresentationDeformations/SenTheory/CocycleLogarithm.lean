import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.CocycleLogarithm
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Existence


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open NormedSpace Filter ProPGrothendieck.SenTheoryCharts
open scoped Topology
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] {χ : Γ →* ℤ_[p]ˣ}
  {E : Type} [NormedRing E] [MulSemiringAction Γ E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] (hp : 2 ≤ p)
include hp

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
theorem log_odL_pow_atEveryPrime {g : Γ} {m : ℤ_[p]} (m1 : IsCharacterLogarithmAtEveryPrime χ g m) (n : ℕ) : IsCharacterLogarithmAtEveryPrime χ (g ^ n) (n * m) := by
  induction n with
  | zero => exact ⟨by simp [(Fact.out : p.Prime).pos], by simp⟩
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact (lo_all_atEveryPrime hp ih m1).1
variable (h : TateSenOneVariable χ E)
include h

omit [TotallyDisconnectedSpace Γ] in
theorem exists_cocycle_eventually_eq_exp_atEveryPrime {w : Γ → E} (hw : ∀ s t, w (s * t) = w s * s • w t) (cw : Continuous w) (z2 : ∀ s, χ s = 1 → w s = 1) {g : Γ} {m : ℤ_[p]} (m1 : IsCharacterLogarithmAtEveryPrime χ g m) (m0 : (m : ℚ_[p]) ≠ 0)
    (v1 : g • w g = w g) (nv : ‖w g - 1‖ ≤ ((p : ℝ)⁻¹ ^ 2)) : ∃ a : E, ‖a‖ ≤ ((p : ℝ)⁻¹ ^ 2) ∧ ∀ᶠ s in 𝓝 1, ∀ l, IsCharacterLogarithmAtEveryPrime χ s l → w s = exp ((l : ℚ_[p]) • (m : ℚ_[p])⁻¹ • a) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨a, a1, a2⟩ := (ex_holds₂_atEveryPrime p E hp h.one).2 _ nv
  have sa : ∀ r : ℤ_[p], ‖(r : ℚ_[p]) • a‖ ≤ ((p : ℝ)⁻¹ ^ 2) := fun r => (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) r.2).trans a1)
  refine ⟨a, a1, ?_⟩
  have wn : ∀ n : ℕ, w (g ^ n) = exp (((n : ℤ_[p]) : ℚ_[p]) • a) := fun n => by
    induction n with
    | zero => simp [z2 1 (map_one χ)]
    | succ n ih =>
      rw [pow_succ, hw, ih, show g ^ n • w g = w g from (MulAction.stabilizer Γ (w g)).pow_mem v1 n, Nat.cast_succ, PadicInt.coe_add, add_smul, PadicInt.coe_one, one_smul,
        ((ex_holds₂_atEveryPrime p E hp h.one).1 _ _ (sa n) a1).2.2 ((Commute.refl a).smul_left _), a2]
  filter_upwards [lo_small_atEveryPrime hp h.cc (m : ℚ_[p])⁻¹ one_pos] with s s2 l hl
  let r : ℤ_[p] := ⟨_, s2.2 l hl⟩
  have rl : r * m = l := Subtype.ext (inv_mul_cancel_right₀ m0 _)
  rw [smul_smul]
  refine eq_of_forall_dist_le fun θ θ0 => ?_
  obtain ⟨ε', e0, he⟩ := cocycle_norm_sub_one_le_of_chi_near_one h cw ⟨⊤, inferInstanceAs (⊤ : Subgroup Γ).Normal⟩ (fun s _ => z2 s) θ0
  obtain ⟨n, hn⟩ := PadicInt.denseRange_natCast.exists_dist_lt r (lt_min θ0 e0)
  rw [dist_eq_norm, lt_min_iff] at hn
  have k := he ((g ^ n)⁻¹ * s) trivial (by
    rw [← (lo_all_atEveryPrime hp hl (log_odL_pow_atEveryPrime hp m1 n)).2, ← rl, ← sub_mul, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) m.2).trans_lt hn.2)
  refine (IsUltrametricDist.dist_triangle_max _ (exp (((n : ℤ_[p]) : ℚ_[p]) • a)) _).trans (max_le ?_ ?_)
  · rw [dist_eq_norm, ← mul_inv_cancel_left (g ^ n) s, hw, wn n, ← mul_sub_one, show ∀ x : E, g ^ n • x - 1 = g ^ n • (x - 1) from fun x => by rw [smul_sub, smul_one]]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((h.iso _ _).trans_le k))
    simpa using norm_add_le_of_le_of_le₂ ((exp_norm_atEveryPrime ex_holds₂_atEveryPrime hp h.one (sa n)).trans_le ((sa n).trans inv_prime_pow_two_lt_one.le)) h.one
  · rw [dist_comm, dist_eq_norm]
    refine ((ex_holds₂_atEveryPrime p E hp h.one).1 _ _ (sa r) (sa n)).2.1.trans_le ?_
    rw [← sub_smul]
    exact (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (a1.trans inv_prime_pow_two_lt_one.le)).trans hn.1.le)

omit hp h in
theorem norm_pow_prime_sub_one_le_inv_prime_pow_two {v : E} (a : ‖v - 1‖ ≤ (p : ℝ)⁻¹) : ‖v ^ p - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have k : ∀ n : ℕ, ‖v ^ n - 1‖ ≤ (p : ℝ)⁻¹ ∧ ‖v ^ n - 1 - (n : ℚ_[p]) • (v - 1)‖ ≤ (p : ℝ)⁻¹ ^ 2 := fun n => by
    induction n with
    | zero => simp
    | succ n i =>
      have e := norm_mul_le_of_le_of_mul_le₂ i.1 a (sq _).ge
      rw [show v ^ (n + 1) - 1 = (v ^ n - 1) * (v - 1) + (v ^ n - 1) + (v - 1) by noncomm_ring, Nat.cast_succ, add_smul, one_smul, add_sub_add_right_eq_sub, add_sub_assoc]
      exact ⟨norm_add_le_of_le_of_le₂ (norm_add_le_of_le_of_le₂ (e.trans inv_prime_pow_two_lt_inv_prime.le) i.1) a, norm_add_le_of_le_of_le₂ e i.2⟩
  have := norm_add_le_of_le_of_le₂ (k p).2 ((norm_smul_le (p : ℚ_[p]) (v - 1)).trans (by rw [Padic.norm_p, sq]; exact mul_le_mul_of_nonneg_left a (by positivity)))
  rwa [sub_add_cancel] at this

theorem exists_odG_norm_le_atEveryPrime {u : Γ → E} (hu : ∀ s t, u (s * t) = u s * s • u t) (cu : Continuous u) {c δ r : ℝ} {k : ℕ} (nu : ∀ s, ‖u s - 1‖ ≤ δ) (c1 : 1 ≤ c) (cd : c ^ 3 * δ ≤ r) (r1 : r < 1)
    (rk : r ^ p ^ k ≤ (p : ℝ)⁻¹) (tr : ∀ N : OpenNormalSubgroup Γ, ∃ x : E, T1 χ.ker N.toSubgroup x ∧ ‖x‖ ≤ c) {g : Γ} (hg : (χ g : ℤ_[p]) = 1 + p ^ 2) (J : Subgroup Γ) [J.Normal]
    (hJ : ∀ s, (p : ℤ_[p]) ^ k ∣ χ s - 1 → s ∈ J) (sm : ∀ x ∈ fixedSubringOfSubgroup E J, ‖g • x - x‖ ≤ r * ‖x‖)
    (sl : ∀ f ∈ fixedSubringOfSubgroup E χ.ker, ∀ M, ‖f‖ ≤ M → ∃ a ∈ fixedSubringOfSubgroup E J, ∃ y ∈ fixedSubringOfSubgroup E χ.ker, f = a + (g • y - y) ∧ ‖a‖ ≤ c * M ∧ ‖y‖ ≤ c * M) :
    ∃ (P : Eˣ) (A : E), OdGAtEveryPrime χ u P A ∧ ‖P.1‖ ≤ 1 ∧ ‖P⁻¹.1‖ ≤ 1 ∧ ‖A‖ ≤ p ^ (k + 1) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (nu 1)
  have i1 : δ ≤ c * δ := le_mul_of_one_le_left δ0 c1
  have i2 : c * δ ≤ c * (c * δ) := le_mul_of_one_le_left (δ0.trans i1) c1
  have i3 : c ^ 2 * (c * δ) ≤ r := by rwa [← mul_assoc, ← pow_succ]
  have i4 : c * (c * δ) ≤ r := (le_mul_of_one_le_left (by positivity) c1).trans (by rwa [← mul_assoc, ← sq])
  have cn : ∀ f : Γ → E, Continuous f → IsContinuousAtOne (Set.range fun N : OpenNormalSubgroup Γ => N.toSubgroup) f := fun f c ε e =>
    let ⟨N, k⟩ := exists_openNormalSubgroup_of_eventually_nhds_one (((c.sub continuous_const (g := fun _ => f 1)).norm.tendsto 1).eventually_le_const (u := ε) (by simpa using e)); ⟨_, ⟨N, rfl⟩, k⟩
  obtain ⟨x, x1, x2⟩ := ds_holds₂ Γ E h.one h.iso χ.ker (Set.range fun N : OpenNormalSubgroup Γ => N.toSubgroup) c δ u
    ⟨⟨_, ⟨⊤, inferInstanceAs (⊤ : Subgroup Γ).Normal⟩, rfl⟩, by rintro _ ⟨N, rfl⟩; exact ⟨N.isNormal', Subgroup.finiteIndex_of_finite_quotient⟩, by
      rintro _ ⟨N, rfl⟩ _ ⟨N', rfl⟩; exact ⟨_, ⟨N ⊓ N', rfl⟩, fun s hs => hs⟩⟩ (fun x => cn _ (h.con x)) (by rintro _ ⟨N, rfl⟩; exact tr N) c1 ((i2.trans i4).trans_lt r1) hu (cn u cu) nu
  obtain ⟨d, rfl, d1, d2⟩ := exists_unit_norm_le_one_of_norm_sub_one_lt h.one (x1.trans_lt ((i2.trans i4).trans_lt r1))
  have gz := cocycle_twist_by_coboundary h hu cu
  have z1 : ∀ s, χ s = 1 → d⁻¹.1 * (u s * s • d.1) = 1 := fun s b => by rw [x2 s b, d.inv_mul]
  have n0 : ‖d⁻¹.1 * (u g * g • d.1) - 1‖ ≤ c * δ := by
    rw [show d⁻¹.1 * (u g * g • d.1) - 1 = d⁻¹.1 * ((u g - 1) * g • d.1 + g • (d.1 - 1) - (d.1 - 1)) by
      rw [smul_sub, smul_one, sub_mul, one_mul, sub_add_sub_cancel, sub_sub_sub_cancel_right, mul_sub, d.inv_mul]]
    exact norm_mul_le_of_le_of_mul_le₂ d2 (norm_sub_le_of_le_of_le (norm_add_le_of_le_of_le₂ (norm_mul_le_of_le_of_mul_le₂ (nu g) ((h.iso _ _).trans_le d1) (by rwa [mul_one])) ((h.iso _ _).trans_le x1)) x1) (one_mul _).le
  have le : χ.ker ≤ J := fun s hs => hJ s (by simp [MonoidHom.mem_ker.1 hs])
  obtain ⟨y, y1, a, a1, y2, a2, v2⟩ := exists_small_twisted_solution h.iso (isClosed_fixedRing_of_isometry h.iso χ.ker) (isClosed_fixedRing_of_isometry h.iso J) (fun x hx => ⟨trivial, fun s hs => hx.2 s (le hs)⟩) (smul_mem_fxr_of_normal _ g) sl c1 (i3.trans_lt r1)
    (sub_mem (show _ ∈ fixedSubringOfSubgroup E χ.ker from ⟨trivial, fun n hn => by
      have := (gz d).2 g (g⁻¹ * n * g)
      rwa [z1 (g⁻¹ * n * g) (by simp [MonoidHom.mem_ker.1 hn]), smul_one, mul_one, show g * (g⁻¹ * n * g) = n * g by group, (gz d).2, z1 n hn, one_mul] at this⟩) (one_mem _)) n0
  obtain ⟨e, he, e1, e2⟩ := exists_unit_norm_le_one_of_norm_sub_one_lt h.one (x := 1 + y) (by simpa using (y2.trans i4).trans_lt r1)
  replace v2 : d⁻¹.1 * (u g * g • d.1) * g • e.1 = e.1 * (1 + a) := by
    rw [he, ← sub_eq_zero, ← v2, smul_add, smul_one]; noncomm_ring
  obtain ⟨cw, hw⟩ := gz (d * e)
  have z2 : ∀ s, χ s = 1 → (d * e)⁻¹.1 * (u s * s • (d * e).1) = 1 := fun s b => by
    rw [Units.val_mul, smul_mul', show s • e.1 = e.1 by rw [he, smul_add, smul_one, y1.2 s b], ← mul_assoc (u s), x2 s b, ← Units.val_mul d, Units.inv_mul]
  have wg : (d * e)⁻¹.1 * (u g * g • (d * e).1) = 1 + a := by rw [mul_inv_rev, Units.val_mul, Units.val_mul, smul_mul', mul_assoc, ← mul_assoc (u g), ← mul_assoc d⁻¹.1, v2, Units.inv_mul_cancel_left]
  obtain ⟨b1, b2⟩ := cocycle_pow_mem_and_norm_sub_one_le (p := p) h.one h.iso (smul_mem_fxr_of_normal J g) r1.le rk sm (w := fun s => (d * e)⁻¹.1 * (u s * s • (d * e).1)) hw (z2 1 (map_one χ))
    (wg ▸ add_mem (one_mem _) a1) (by simpa only [wg, add_sub_cancel_left] using a2.trans i4)
  have ng : ‖(χ g : ℤ_[p]) - 1‖ = (p : ℝ)⁻¹ ^ 2 := by rw [hg, add_sub_cancel_left, norm_pow, PadicInt.norm_p]
  obtain ⟨m, m1, -⟩ := exists_character_logarithm_atEveryPrime hp (ng.trans_lt inv_prime_pow_two_lt_inv_prime)
  have m3 : ∀ n : ℕ, ‖((p ^ n : ℕ) : ℤ_[p]) * m‖ = ((p : ℝ) ^ n * p ^ 2)⁻¹ := fun n => by rw [norm_mul, lo_norm_atEveryPrime hp m1, ng, Nat.cast_pow, norm_pow, PadicInt.norm_p, mul_inv, inv_pow, inv_pow]
  have gJ : g ^ p ^ k ∈ J := hJ _ (by
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← lo_norm_atEveryPrime hp (log_odL_pow_atEveryPrime hp m1 (p ^ k)), m3, zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ p1.le)))
  have pw : ∀ n : ℕ, (d * e)⁻¹.1 * (u ((g ^ p ^ k) ^ n) * (g ^ p ^ k) ^ n • (d * e).1) = ((d * e)⁻¹.1 * (u (g ^ p ^ k) * g ^ p ^ k • (d * e).1)) ^ n := fun n => by
    induction n with
    | zero => exact (pow_zero (g ^ p ^ k)).symm ▸ (z2 1 (map_one χ)).trans (pow_zero _).symm
    | succ n i => rw [pow_succ, hw, i, b1.2 _ (pow_mem gJ n), pow_succ]
  have m2 := log_odL_pow_atEveryPrime hp m1 (p ^ (k + 1))
  replace m3 := m3 (k + 1)
  generalize ((p ^ (k + 1) : ℕ) : ℤ_[p]) * m = m' at m2 m3
  rw [pow_succ, pow_mul] at m2
  obtain ⟨A, A1, A2⟩ := exists_cocycle_eventually_eq_exp_atEveryPrime hp h hw cw z2 m2 (norm_pos_iff.1 (lt_of_lt_of_eq (by positivity) m3.symm)) (by rw [pw]; exact (pow_mem b1 p).2 _ (pow_mem gJ p)) (by rw [pw]; exact norm_pow_prime_sub_one_le_inv_prime_pow_two b2)
  refine ⟨d * e, _, A2.mono fun s hs l hl => Units.inv_mul_eq_iff_eq_mul _ |>.1 (hs l hl), norm_mul_le_of_le_of_mul_le₂ d1 e1 (one_mul _).le, by rw [mul_inv_rev]; exact norm_mul_le_of_le_of_mul_le₂ e2 d2 (one_mul _).le, ?_⟩
  refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left A1 (norm_nonneg _)).trans_eq ?_)
  rw [norm_inv, show ‖(m' : ℚ_[p])‖ = _ from m3, inv_inv, inv_pow, mul_inv_cancel_right₀ (by positivity)]

end ProPGrothendieck.SurfaceGroupOuterActions.C
