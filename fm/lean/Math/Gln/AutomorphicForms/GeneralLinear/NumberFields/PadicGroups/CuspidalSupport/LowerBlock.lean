import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.Stabiliser

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GodementJacquet (muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.LocalBijection hiding lower

namespace BaireCategoryBalls
open RowStabiliser (lower_mat)
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {m m₁ m₂ : ℕ} {x y : Fin m₂ → Fin m₁ → kv v}

theorem norm_le {r : ℝ} (h : 0 ≤ r) : ‖x‖ ≤ r ↔ ∀ i j, ‖x i j‖ ≤ r := by simp only [pi_norm_le_iff_of_nonneg h]
theorem lower_grp {e : Level v} : lower x ∈ e.grp _ ↔ ‖x‖ ≤ ‖e.1‖ := by simp [Level.mem_grp, forall_lo_hi rfl, lower_mat, one_apply, norm_le]
def corner (g : GLv v (m₁ + m₂)) : Matrix (Fin m₂) (Fin m₂) (kv v) := g.val.submatrix (hi rfl) (hi rfl)
theorem small_iff {g : GLv v (m₁ + m₂)} : Small g ↔ (corner g).det = 0 := Iff.rfl
theorem continuous_corner : Continuous (corner : GLv v (m₁ + m₂) → _) := Units.continuous_val.matrix_submatrix _ _
theorem corner_lower (g : GLv v (m₁ + m₂)) (x) : corner (g * lower x) = corner g := by ext; simp [corner, mul_apply, sum_lo_hi rfl, lower_mat, one_apply]
theorem corner_blockTriangular_mul (a : GLv v m₁) (y) (b : GLv v m₂) (g) : corner (bt rfl a y b * g) = b.val * corner g := by ext; simp [corner, mul_apply, sum_lo_hi rfl, blockTriangular_val]
theorem exists_blockTriangular_of_unipotent {u : GLv v (m₁ + m₂)} (h : Uni u) : ∃ a y b, Uni a ∧ Uni b ∧ u = bt rfl a y b :=
  have ⟨a, b, H⟩ := exists_blocks rfl (parab_of_upperTri m₁ (upperTri_of_uni h)); have ⟨y, e⟩ := blocks_iff_exists_blockTriangular.1 H; ⟨a, y, b, (H.uni_iff.1 h).1, (H.uni_iff.1 h).2, e⟩
theorem det_corner_uni {u : GLv v (m₁ + m₂)} (h : Uni u) (g) : (corner (u * g)).det = (corner g).det := by
  obtain ⟨a, y, b, -, hb, rfl⟩ := exists_blockTriangular_of_unipotent h
  rw [corner_blockTriangular_mul, det_mul, uni_det hb, one_mul]

def Steady {α : Type} (f : GLv v m → α) : Prop := (∀ u g, Uni u → f (u * g) = f g) ∧ ∃ e : Level v, ∀ k ∈ e.grp m, ∀ g, f (g * k) = f g
section
variable {α β γ : Type} {f : GLv v m → α} {f' : GLv v m → β}
theorem Steady.comp (h : Steady f) (c : α → β) : Steady fun g => c (f g) := ⟨fun u g a => congrArg c (h.1 u g a), h.2.imp fun _ a k b g => congrArg c (a k b g)⟩
theorem Steady.comp₂ (h : Steady f) (h' : Steady f') (c : α → β → γ) : Steady fun g => c (f g) (f' g) :=
  have ⟨e, a⟩ := h.2; have ⟨e', a'⟩ := h'.2; have ⟨s, b, b'⟩ := e.exists_le e'
  ⟨fun u g a => congrArg₂ c (h.1 u g a) (h'.1 u g a), s, fun k d g => congrArg₂ c (a k (Level.mono b d) g) (a' k (Level.mono b' d) g)⟩
theorem level_right (y : GLv v m) (h : ∃ e : Level v, ∀ k ∈ e.grp m, ∀ g, f (g * k) = f g) : ∃ e : Level v, ∀ k ∈ e.grp m, ∀ g, f (g * k * y) = f (g * y) := by
  obtain ⟨e, a⟩ := h
  obtain ⟨t, t0, b⟩ := Kl_small y e.2.1
  obtain ⟨s, c⟩ := Level.exists_lt (v := v) (norm_pos_iff.2 t0)
  exact ⟨s, fun k d g => by rw [← a _ (b k (Kl_mono c.le d)) (g * y)]; simp [mul_assoc]⟩
theorem Steady.right (h : Steady f) (y : GLv v m) : Steady fun g => f (g * y) := ⟨fun u g a => (congrArg f (mul_assoc u g y)).trans (h.1 u _ a), level_right y h.2⟩
theorem locallyConstant (h : ∃ e : Level v, ∀ k ∈ e.grp m, ∀ g, f (g * k) = f g) : IsLocallyConstant f := have ⟨e, a⟩ := h
  (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    filter_upwards [((e.isOpen m).preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp [Level.one_mem])] with g' b using by simpa using a _ b g
theorem steady_det : Steady fun g : GLv v m => ‖g.val.det‖ := have ⟨e, _⟩ := Level.exists_lt (v := v) one_pos
  ⟨fun u g a => by simp [uni_det a], e, fun k a g => by simp [(mem_integralGL_iff_norm_det_eq_one.1 a.1).2]⟩
end
variable {L : Place v}
section
variable {φ φ' f : GLv v m → ℂ}
theorem mem_iff : φ ∈ compacts L m ↔ Left L.ψ φ ∧ (∃ e : Level v, ∀ k ∈ e.grp m, ∀ g, φ (g * k) = φ g) ∧ ∃ C, IsCompact C ∧ ∀ g, φ g ≠ 0 → ∃ u, Uni u ∧ u * g ∈ C :=
  and_assoc.trans (and_congr_right' (and_congr_left' ⟨fun ⟨_, a, b⟩ => (Level.exists_lt (norm_pos_iff.2 a)).imp fun _ c => smoothOfLevel_iff.1 (smoothOfLevel_mono b c.le), fun ⟨e, a⟩ => ⟨e, e.2.1, smoothOfLevel_iff.2 a⟩⟩))
theorem mul_mem (hf : Steady f) (h : φ ∈ compacts L m) : (fun g => f g * φ g) ∈ compacts L m := have ⟨e, a⟩ := hf.2; compacts_mul h hf.1 e.2.1 (smoothOfLevel_iff.2 a)
theorem const_of (h : φ ∈ compacts L m) : IsLocallyConstant φ := locallyConstant (mem_iff.1 h).2.1
theorem psi_ne (x : kv v) : L.ψ x ≠ 0 := norm_ne_zero_iff.1 (by simp [L.self.norm])
theorem exists_compact (h : φ ∈ compacts L m) : ∃ C, IsCompact C ∧ (∀ g ∈ C, φ g ≠ 0) ∧ ∀ g, φ g ≠ 0 → ∃ u, Uni u ∧ u * g ∈ C := have ⟨C, c, d⟩ := h.2
  ⟨_, c.inter_right ((const_of h).isOpen_fiber 0).isClosed_compl, fun _ a => a.2, fun g a => (d g a).imp fun u i => ⟨i.1, i.2, by simp [h.1.1 u g i.1, psi_ne, a]⟩⟩
end

variable {φ φ' : GLv v (m₁ + m₂) → ℂ} {r r' : ℝ}
def vol (L : Place v) (m₁ m₂ : ℕ) (r : ℝ) : ℂ := (muM L.μ m₂ m₁).real {x | ‖x‖ ≤ r}
theorem vol_ne (h : 0 < r) : vol L m₁ m₂ r ≠ 0 := by
  have := Cell.haar L m₂ m₁
  refine ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨?_, (isCompact_ball r).measure_lt_top.ne⟩)
  simpa [Metric.closedBall] using (Metric.measure_closedBall_pos (muM L.μ m₂ m₁) 0 h).ne'
theorem exists_sum (h : φ ∈ compacts L _) (r : ℝ) : ∃ (S : Finset (Fin m₂ → Fin m₁ → kv v)) (c : _ → ℂ), (∀ x ∈ S, ‖x‖ ≤ r) ∧ ∑ x ∈ S, c x = vol L m₁ m₂ r ∧
    overBall L r φ = ∑ x ∈ S, c x • fun g => φ (g * lower x) := by
  obtain ⟨e, a⟩ := (mem_iff.1 h).2.1
  obtain ⟨ν, b, c⟩ := integral_ball L (m := m₁) m₂ r e.1 e.2.1
  refine ⟨_, ν, b, by simpa [vol, Finsupp.sum] using (c (fun _ => 1) fun _ _ _ _ _ => rfl).symm, funext fun g => (c _ fun x y _ _ d => ?_).trans (by simp [Finsupp.sum])⟩
  rw [← a _ (lower_grp.2 d) (g * lower y), mul_assoc, ← lower_add, add_sub_cancel]
theorem overBall_mem (h : φ ∈ compacts L _) (r : ℝ) : overBall L r φ ∈ compacts L _ := have ⟨_, _, _, _, e⟩ := exists_sum h r
  e ▸ (compactSpace L _).sum_mem fun _ _ => (compactSpace L _).smul_mem _ (compacts_right h _)
theorem integral_overBall (h : φ ∈ compacts L _) (g) {μ : Measure (Fin m₂ → Fin m₁ → kv v)} (hi : ∀ φ ∈ compacts L _, Integrable (fun x => φ (g * lower x)) μ)
    (hμ : ∀ y, ‖y‖ ≤ r → ∀ F : _ → ℂ, ∫ x, F (y + x) ∂μ = ∫ x, F x ∂μ) : ∫ x, overBall L r φ (g * lower x) ∂μ = vol L m₁ m₂ r * ∫ x, φ (g * lower x) ∂μ := by
  obtain ⟨S, c, a, b, e⟩ := exists_sum h r
  simp only [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun y _ => (hi _ (compacts_right h _)).const_mul _, ← b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [integral_const_mul, ← hμ y (a y hy) fun x => φ (g * lower x)]
  simp only [← lower_add, mul_assoc, add_comm y]
theorem norm_add_le_iff (h : ‖y‖ ≤ r) : ‖x + y‖ ≤ r ↔ ‖x‖ ≤ r :=
  ⟨fun a => by simpa using (IsUltrametricDist.norm_add_le_max (x + y) (-y)).trans (max_le a (by simpa)), fun a => (IsUltrametricDist.norm_add_le_max x y).trans (max_le a h)⟩
theorem continuous_at (h : φ ∈ compacts L _) (g) : Continuous fun x => φ (g * lower x) := (const_of h).continuous.comp (continuous_lower.const_mul g)
theorem integrableOn (h : φ ∈ compacts L _) (g) : IntegrableOn (fun x => φ (g * lower x)) {x | ‖x‖ ≤ r} (muM L.μ m₂ m₁) := have := Cell.haar L m₂ m₁
  (continuous_at h g).continuousOn.integrableOn_compact (isCompact_ball r)
theorem overBall_overBall (h : φ ∈ compacts L _) (hr : r ≤ r') (g) : overBall L r' (overBall L r φ) g = vol L m₁ m₂ r * overBall L r' φ g :=
  integral_overBall h g (fun _ a => integrableOn a g) fun _ a => integral_ball_add L (a.trans hr)
theorem overBall_lower (h : ‖y‖ ≤ r) (g) : overBall L r φ (g * lower y) = overBall L r φ g := by
  simpa only [overBall, mul_assoc, ← lower_add] using integral_ball_add L h fun x => φ (g * lower x)
theorem overBall_right (h : ‖y‖ ≤ r) (g) : overBall L r (fun g => φ (g * lower y)) g = overBall L r φ g := by
  simpa only [overBall, mul_assoc, ← lower_add, add_comm y] using integral_ball_add L h fun x => φ (g * lower x)
end BaireCategoryBalls

end GeneralLinearForms.Deligne
