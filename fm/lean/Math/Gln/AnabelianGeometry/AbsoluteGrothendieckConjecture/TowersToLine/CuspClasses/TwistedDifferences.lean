import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.MultiplicityOneClass

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ov_inv_mul {n : ℕ} (G : GaussField₂ p n) {σ τ : RingAut G.CC} {u w : padicAbsGaloisGroup p} (h : G.IsIsometricAutomorphismOver σ u) (h' : G.IsIsometricAutomorphismOver τ w) :
    G.IsIsometricAutomorphismOver (τ⁻¹ * σ) (w⁻¹ * u) := by
  have hi : ∀ a, τ ((τ⁻¹ * σ) a) = σ a := fun a => by
    rw [← RingAut.mul_apply, mul_inv_cancel_left]
  refine ⟨fun a => by rw [← h'.1, hi, h.1], fun a => τ.injective ?_, fun k => τ.injective ?_⟩
  · rw [hi, h.2.1, h'.2.1]
    have h1 := mul_smul w (w⁻¹ * u) a
    rw [mul_inv_cancel_left] at h1
    exact congrArg G.io h1
  · rw [hi, h.2.2, h'.2.2]

theorem chi_mul₂ (u w : padicAbsGaloisGroup p) : chi p (u * w) = chi p u * chi p w := by
  simp only [chi, map_mul, Units.val_mul]

theorem smul_chi (u w : padicAbsGaloisGroup p) : u • chi p w = chi p w := padicAbsGalois_smul_algebraMap u _

variable {X : Ctx p} {A : Arith X} {M M' : Mod X}

theorem exists_limit_of_nearest_classes (hcl : ClassesOfPoint p) {z : Pt M} {z' : Pt M'} (s : Step z z') {μ0 C : ℝ} (h0 : 0 < μ0)
    (𝒰 : Ultrafilter ℕ) (hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (𝒰 : Filter ℕ), (s.scale N).Fine μ C)
    (x : ℕ → z'.G.CC) (hx : ∀ᶠ N in (𝒰 : Filter ℕ), (s.pt N).Cl (x N)) :
    ∃ κ0 : z.G.CC, Tendsto x 𝒰 (𝓝 (s.φ κ0)) ∧
      ∀ᶠ N in (𝒰 : Filter ℕ), ∃ κ, Eqv z.β κ0 κ ∧ ‖x N - s.φ κ‖ ≤ μ0 := by
  have h1 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ κ, (s.scale N).Near (x N) κ := by
    filter_upwards [hx, hF μ0 h0 le_rfl] with N a b
    obtain ⟨κ, h, -⟩ := b.2.2.2.1 (x N) a
    exact ⟨κ, h⟩
  obtain ⟨κ, hκ⟩ := h1.choice
  have h2 : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (𝒰 : Filter ℕ), ‖x N - s.φ (κ N)‖ ≤ μ := fun μ a b => by
    filter_upwards [hx, hF μ a b, hκ] with N c d e
    obtain ⟨κ', h, h'⟩ := d.2.2.2.1 (x N) c
    exact (e.2 κ' h.1).trans h'
  obtain ⟨XX, hXX⟩ := (hcl X M z).2.2.2.1
  have h3 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ y ∈ (XX : Set z.G.CC), Eqv z.β y (κ N) :=
    hκ.mono fun N h => hXX.2.2 _ h.1
  obtain ⟨y, -, hy⟩ := (Ultrafilter.eventually_exists_mem_iff XX.finite_toSet).mp h3
  obtain ⟨a, ha⟩ := Eventually.choice (r := fun N a => κ N = y + z.β a) hy
  obtain ⟨a0, -, h4⟩ := isCompact_univ.ultrafilter_le_nhds' (𝒰.map a) Filter.univ_mem
  have h5 : Tendsto κ 𝒰 (𝓝 (y + z.β a0)) :=
    (tendsto_congr' ha).mpr (tendsto_const_nhds.add (((continuous_beta₂ z).tendsto a0).comp h4))
  have hφ : Continuous s.φ := (AddMonoidHomClass.isometry_of_norm s.φ s.φ_norm).continuous
  refine ⟨y + z.β a0, ?_, ?_⟩
  · have h6 : Tendsto (fun N => x N - s.φ (κ N)) 𝒰 (𝓝 0) := by
      rw [NormedAddGroup.tendsto_nhds_zero]
      intro ε hε
      filter_upwards [h2 (min (ε / 2) μ0) (lt_min (half_pos hε) h0) (min_le_right _ _)] with N h
      exact (h.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
    have h7 := h6.add ((hφ.tendsto _).comp h5)
    simpa using h7
  · filter_upwards [hy, h2 μ0 h0 le_rfl] with N b c
    exact ⟨κ N, eqv_beta_trans₂ z (eqv_beta_symm₂ z ⟨a0, rfl⟩) b, c⟩

theorem ab_mul_and_continuousOn (M : Mod X) : (∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w) ∧ ContinuousOn M.ab M.V := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
  exact ⟨fun v hv w hw => funext fun i => (hP.2.2.1 i).2 v hv w hw, continuousOn_pi.mpr fun i => (hP.2.2.1 i).1⟩

theorem ab_inv₂ (M : Mod X) {v : X.F} (hv : v ∈ M.V) : M.ab v⁻¹ = - M.ab v := by
  have h1 := (ab_mul_and_continuousOn M).1 1 M.V.one_mem 1 M.V.one_mem
  have h2 := (ab_mul_and_continuousOn M).1 v hv v⁻¹ (M.V.inv_mem hv)
  rw [mul_one] at h1
  rw [mul_inv_cancel, left_eq_add.mp h1] at h2
  exact eq_neg_of_add_eq_zero_right h2.symm

def betaAtShiftedPoint {z : Pt M} {z' : Pt M'} (s : Step z z') (N : ℕ) (a : M'.B) : z'.G.CC := (s.pt N).β a

theorem twisted_difference_limit {z : Pt M} {z' : Pt M'} (s : Step z z') (hle : M'.V ≤ M.V) {μ0 C : ℝ} (h0 : 0 < μ0)
    (𝒰 : Ultrafilter ℕ) (hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (𝒰 : Filter ℕ), (s.scale N).Fine μ C)
    (x : ℕ → z'.G.CC) (x0 k : z'.G.CC) (hx : Tendsto x 𝒰 (𝓝 x0)) (σ : RingAut z'.G.CC) (hσ : ∀ a, ‖σ a‖ = ‖a‖)
    (c : ℕ → X.F) (c0 : X.F) (hc : Tendsto c 𝒰 (𝓝 c0)) (hc0 : c0 ∈ M'.V)
    (h : ∀ᶠ N in (𝒰 : Filter ℕ), c N ∈ M'.V ∧ k * σ (x N) - x N = - betaAtShiftedPoint s N (M'.ab (c N))) :
    k * σ x0 - x0 = - s.φ (z.β (M.ab c0)) := by
  have hφ : Continuous s.φ := (AddMonoidHomClass.isometry_of_norm s.φ s.φ_norm).continuous
  have hσc : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hσ).continuous
  have h1 : Tendsto (fun N => k * σ (x N) - x N) 𝒰 (𝓝 (k * σ x0 - x0)) :=
    (tendsto_const_nhds.mul ((hσc.tendsto _).comp hx)).sub hx
  have h2 : Tendsto (fun N => s.φ (z.β (M.ab (c N)))) 𝒰 (𝓝 (s.φ (z.β (M.ab c0)))) :=
    ((hφ.comp (continuous_beta₂ z)).tendsto _).comp
      (((ab_mul_and_continuousOn M).2.continuousAt (M.ex.1.mem_nhds (hle hc0))).tendsto.comp hc)
  have h3 : Tendsto (fun N => (k * σ (x N) - x N) + s.φ (z.β (M.ab (c N)))) 𝒰 (𝓝 0) := by
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [hF (min (ε / 2) μ0) (lt_min (half_pos hε) h0) (min_le_right _ _), h] with N a b
    have h4 : ‖betaAtShiftedPoint s N (M'.ab (c N)) - s.φ (z.β (s.π (M'.ab (c N))))‖ ≤ _ :=
      step_beta (s.scale N) a.1.le a.2.2.1 (M'.ab (c N))
    rw [b.2, s.hπ _ b.1, neg_add_eq_sub, norm_sub_rev]
    exact (h4.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique (h1.add h2) h3)

theorem twisted_difference_moved_cusp_class {z : Pt M} {z' : Pt M'} (s : Step z z') (hle : M'.V ≤ M.V) {U : Subgroup (padicInertiaSubgroup p)}
    (hU : z'.Grp U) (σ : RingAut z'.G.CC) (u : X.H0) (hu : (u : padicInertiaSubgroup p) ∈ U)
    (hσ : z'.G.IsIsometricAutomorphismOver σ ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) (α : Fin (M.d + 1) → ℂ_[p]) {v c : X.F} (hv : v ∈ M'.V)
    (hc : c ∈ M'.V) (h : ∀ j, form (z.c j) (M.ab (v⁻¹ * c * X.ρ u v)) =
      α j - chi p ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α j) :
    z'.G.io (chi p ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ (s.φ (∑ j, z.G.θ j * z.G.io (α j) + z.β (M.ab v))) -
      s.φ (∑ j, z.G.θ j * z.G.io (α j) + z.β (M.ab v)) = - s.φ (z.β (M.ab c)) := by
  have hρ : X.ρ u v ∈ M'.V := (hU.2.2.1 u hu v).mpr hv
  simp only [Pt.β, ← Finset.sum_add_distrib, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := h j
  have h2 := hU.2.2.2 u hu v hv (s.ι j)
  rw [s.hc, s.hc, ← s.hπ _ hv, ← s.hπ _ hρ] at h2
  rw [(ab_mul_and_continuousOn M).1 _ (M.V.mul_mem (M.V.inv_mem (hle hv)) (hle hc)) _ (hle hρ),
    (ab_mul_and_continuousOn M).1 _ (M.V.inv_mem (hle hv)) _ (hle hc), ab_inv₂ M (hle hv), form_apply_add, form_apply_add, form_apply_neg,
    h2] at h1
  have h3 := congrArg z'.G.io h1
  simp only [map_add, map_mul, map_neg, map_sub] at h3
  simp only [map_add, map_mul, s.φ_θ, s.mapCompEmbedding, hσ.2.1, hσ.2.2]
  linear_combination (z'.G.θ (s.ι j)) * h3

end
end AbsoluteGrothendieck.TowerFormsPoints.KY
