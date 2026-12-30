import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Multiplicative Finset

theorem geom_sum_eq_zero_of_pow_eq_one {F : Type} [Field F] {z : F} {n : ℕ} (h : z ^ n = 1) (e : z ≠ 1) : ∑ k ∈ range n, z ^ k = 0 :=
  (mul_eq_zero.1 ((geom_sum_mul z n).trans (by rw [h, sub_self]))).resolve_right (sub_ne_zero.2 e)

theorem isLocallyConstant_toZModPow₂ {p : ℕ} [hp : Fact p.Prime] (N : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) N) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
  filter_upwards [Metric.closedBall_mem_nhds y (zpow_pos (show (0 : ℝ) < p by exact_mod_cast hp.out.pos) (-N : ℤ))] with z hz
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  rwa [Metric.mem_closedBall, dist_eq_norm] at hz

theorem noInvariantMeasure_holds : NoInvariantMeasure := by
  intro p hp G _ _ _ x l a b R lc lx hb h0 ψ hψ
  by_contra r0
  have ψx : ψ x ^ p ^ a = 1 := by_contra fun h => r0 (h0 ψ hψ h)
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have ψ1 : ∀ y, ‖ψ y‖ ≤ 1 := fun y => not_lt.1 fun h => by
    obtain ⟨M, hM⟩ := (hψ.range_finite.image norm).bddAbove
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
    exact hn.not_ge (hM ⟨_, ⟨y ^ n, rfl⟩, by rw [map_pow, norm_pow]⟩)
  have q0 : ∀ n, ((p ^ n : ℕ) : ℂ_[p]) ≠ 0 := fun n => Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)
  have c0 := norm_pos_iff.2 (mul_ne_zero (q0 a) r0)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (b / ‖((p ^ a : ℕ) : ℂ_[p]) * R ψ‖) p1
  have : NeZero (p ^ N) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨θ, hθ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ N)
  obtain ⟨χ, c1, c2, c3⟩ : ∃ χ : G →* ℂ_[p], IsLocallyConstant χ ∧ χ x = θ ∧ ∀ y, χ y ^ p ^ N = 1 := by
    refine ⟨⟨⟨fun y => AddChar.zmodChar _ hθ.1 (PadicInt.toZModPow N (l y).toAdd), by simp⟩, fun y z => by simp [AddChar.map_add_eq_mul]⟩,
      ((isLocallyConstant_toZModPow₂ N).comp_continuous (continuous_toAdd.comp lc)).comp (AddChar.zmodChar _ hθ.1), ?_, fun y => ?_⟩
    · simpa [lx] using AddChar.zmodChar_apply' hθ.1 1
    · simp only [MonoidHom.coe_mk, OneHom.coe_mk, AddChar.zmodChar_apply]
      rw [pow_right_comm, hθ.1, one_pow]
  have k1 : ∀ k, IsLocallyConstant (ψ * χ ^ k : G →* ℂ_[p]) := fun k => hψ.mul (c1.comp (· ^ k))
  have := hb (((p ^ N : ℕ) : ℂ_[p])⁻¹ • ∑ k ∈ range (p ^ N), (∑ t ∈ range (p ^ a), (θ ^ k) ^ t) • ⇑(ψ * χ ^ k : G →* ℂ_[p])) (by
    convert (hψ.prodMk c1).comp fun u => ((p ^ N : ℕ) : ℂ_[p])⁻¹ * ∑ k ∈ range (p ^ N), (∑ t ∈ range (p ^ a), (θ ^ k) ^ t) * (u.1 * u.2 ^ k) using 1
    ext y
    simp) fun y => by
    have e : (∑ k ∈ range (p ^ N), (∑ t ∈ range (p ^ a), (θ ^ k) ^ t) • ⇑(ψ * χ ^ k : G →* ℂ_[p])) y = ψ y * ∑ t ∈ range (p ^ a), ∑ k ∈ range (p ^ N), (θ ^ t * χ y) ^ k := by
      rw [sum_comm, Finset.sum_apply, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, smul_eq_mul, mul_pow, pow_right_comm θ k, ← sum_mul]
      ring
    rw [Pi.smul_apply, e, smul_eq_mul, mul_left_comm, norm_mul, mul_sum]
    refine mul_le_one₀ (ψ1 y) (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun t _ => ?_)
    by_cases h : θ ^ t * χ y = 1
    · simp only [h, one_pow, sum_const, card_range, nsmul_one, inv_mul_cancel₀ (q0 N), norm_one, le_rfl]
    · simp [geom_sum_eq_zero_of_pow_eq_one (by rw [mul_pow, c3, pow_right_comm, hθ.1, one_pow, one_mul]) h]
  rw [map_smul, map_sum, sum_eq_single 0 (fun k hk k0 => by
    rw [map_smul]
    by_cases h : (θ ^ k) ^ p ^ a = 1
    · rw [geom_sum_eq_zero_of_pow_eq_one h (hθ.pow_ne_one_of_pos_of_lt k0 (mem_range.1 hk)), zero_smul]
    · rw [h0 _ (k1 k) (by rwa [MonoidHom.mul_apply, MonoidHom.pow_apply, c2, mul_pow, ψx, one_mul]), smul_zero]) (by simp [hp.out.ne_zero])] at this
  simp only [pow_zero, one_pow, sum_const, card_range, nsmul_one, mul_one, map_smul, smul_eq_mul] at this
  have np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  rw [norm_mul, norm_inv, Nat.cast_pow p N, norm_pow, np, inv_pow, inv_inv, ← le_div_iff₀ c0] at this
  exact hN.not_ge this
end ProPGrothendieck.IR.J2
