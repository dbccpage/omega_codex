import Gln.GaussianModel.AllRanks.Ball.Laplacian
import Gln.GaussianModel.AllRanks.Laplacian.LaplacianConstruction

noncomputable section
namespace Grand.Laplace.Setting
open Set Filter Topology Space CappedLatticeSystems Stage

variable {Ω : Setting} {K : Set Ω.V} {ε : ℝ}

theorem Exact.Δ_eq {p μ} (e : Ω.Exact p μ) : Ω.Δ p = μ := ext_exact fun _ _ a => (a.eq e.mem).trans (a.symm e)

theorem continuous_shift_tor : Continuous fun p : Ω.V × Ω.X => Ω.tor p.1 +ᵥ p.2 := by fun_prop

theorem unit (F : Finset C(Ω.X, ℝ)) (q : 0 < ε) :
    ∃ g ∈ Ω.W.domain, ‖Ω.Δ g‖ ≤ 16 ∧ ∀ h ∈ F, ∀ a, |Ω.Δ g (h.comp (Ω.shift a)) - (h (Ω.pt a) - h Ω.inf)| ≤ ε := by
  obtain ⟨P, p, c, -, -, b, -, near⟩ := exists_unit F q
  have e : Ω.Exact p (mass P) := charge_bound c
  refine ⟨p, e.mem, e.Δ_eq ▸ ContinuousLinearMap.opNorm_le_bound _ (by simp) fun g => (ContinuousMap.norm_coe_le_norm ..).trans (b g), fun h m a => ?_⟩
  rw [e.Δ_eq, show h.comp (Ω.shift a) = Ω.T a • h from rfl, mass_apply, smul_comm]
  exact (ContinuousMap.abs_le_norm _ (Ω.pt a)).trans (near h m)

theorem isPole (w : Ω.Weil K ε) (b) : Ball.IsPole Ω.W.domain Ω.Δ ((fun u => Ω.pt (b + Ω.tor u)) '' K) fun k => (w.w b k).fn := by
  refine ⟨fun _ => Weight.mem_domain _, fun _ _ l x => w.mono b x l, ⟨_, fun k => norm_Δ (deg_fn (w.deg_le b k))⟩, fun {U} u => ?_⟩
  obtain ⟨j, h⟩ := (w.stable (bounded_of_compact (isCompact_singleton (x := b)))
    ((continuous_const_vadd b).tendsto_nhdsSet (by rintro _ ⟨v, m, rfl⟩; exact ⟨v, m, by simp⟩) u)).exists
  exact ⟨j, fun k l x n => le_antisymm (by simpa using h b rfl k (-b +ᵥ x) (by simpa)) (w.mono b x l)⟩

theorem poles (b : Ω.A) (k : K ∈ 𝓝 0) (p : 0 < ε) : ∃ W W', Ball.IsPole Ω.W.domain Ω.Δ ((fun u => Ω.pt (Ω.tor u)) '' K) W ∧
    Ball.IsPole Ω.W.domain Ω.Δ ((fun u => Ω.pt (b + Ω.tor u)) '' K) W' ∧ ∀ h : C(Ω.X, ℝ), ‖h‖ ≤ 1 → ∀ s t, (∀ u ∈ K, s ≤ h (Ω.pt (Ω.tor u))) →
      (∀ u ∈ K, h (Ω.pt (b + Ω.tor u)) ≤ t) → ∀ᶠ i in atTop, s - t - ε ≤ Ω.Δ (W i - W' i) h := by
  have q : 0 < ε / 4 := by positivity
  obtain ⟨w⟩ := Ω.weil k q
  refine ⟨_, _, by simpa only [zero_add] using isPole w 0, isPole w b, fun h n s t low high => ?_⟩
  filter_upwards [w.eventually_one_le_innerMass_near (bounded_of_compact (toFinite {0, b}).isCompact) h q] with k T
  refine le_trans (by nlinarith) (Δ_between (s := s - ε / 4) (t := t + ε / 4) (between_sub (by simp [w.w_sys]) (w.deg_le b k) (T 0 (by simp)) (T b (by simp)))
    (fun x ⟨u, m, l⟩ => ?_) fun x ⟨u, m, l⟩ => ?_) <;> replace l := abs_le.1 (l 0) <;> simp only [zero_add, zero_vadd] at l
  · linarith [low u m, l.1]
  linarith [high u m, l.2]

theorem polar {w : ℕ → Ω.W.Weight} {Z U : Set Ω.X} {d C} (D : ∀ k, (w k).deg ≤ d) (low : ∀ k, ∀ x ∉ U, w k x ≤ C) (high : ∀ k : ℕ, ∀ x ∈ Z, k ≤ 4 * w k x)
    (p : 0 < ε) : ∃ g ∈ Ω.W.domain, ‖Ω.Δ g‖ ≤ ε ∧ (∀ x ∈ Z, 1 ≤ g x) ∧ ∀ x ∉ U, g x ≤ 0 := by
  obtain ⟨c, c0, l⟩ := exists_pos_mul_lt p (2 * d)
  obtain ⟨k, h⟩ := exists_nat_ge (4 * (c⁻¹ + C))
  have B := ((deg_fn (D k)).sub_const C).smul c
  rw [abs_of_pos c0] at B
  exact ⟨_, ⟨_, B⟩, by linarith [norm_Δ B], fun x m => (inv_le_iff_one_le_mul₀' c0).1 (show _ ≤ w k x - C by linarith [high k x m]),
    fun x m => mul_nonpos_of_nonneg_of_nonpos c0.le (sub_nonpos.2 (low k x m))⟩

end Grand.Laplace.Setting
