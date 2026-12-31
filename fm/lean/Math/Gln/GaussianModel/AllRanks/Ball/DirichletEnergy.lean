import Gln.GaussianModel.AllRanks.Ball.Potentials

noncomputable section
namespace Grand.Ball
open Filter Topology Set
open Space (A L)

variable {X : Type*} [Space X] {f g h : C(X, ℝ)} {σ τ : Meas X} {C ε : ℝ} {x : X}

def en (h : C(X, ℝ)) : ℝ := √(Δ h h)

theorem energyNorm_nonneg (h : C(X, ℝ)) : 0 ≤ en h := Real.sqrt_nonneg _
theorem energyNorm_sq (d : h ∈ D X) : en h ^ 2 = Δ h h := Real.sq_sqrt (Δ_nonneg d)
theorem energyNorm_smul (c : ℝ) (h : C(X, ℝ)) : en (c • h) = |c| * en h := by simp [en, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]
theorem Δ_apply_one (d : h ∈ D X) : Δ h 1 = 0 := by simp [Δ_symm d one_mem_D]

theorem abs_Δ_le (a : g ∈ D X) (b : h ∈ D X) : |Δ g h| ≤ en g * en h :=
  (Real.abs_le_sqrt (sq_le_of_symm Δ_nonneg a b (Δ_symm a b))).trans_eq (Real.sqrt_mul (Δ_nonneg a) _)

theorem norm_conv_Δ (a : g ∈ D X) (b : h ∈ D X) : ‖conv (Δ g) h‖ ≤ en g * en h := norm_le_of_pt fun c => by
  simpa [conv_apply, en, Δ_T _ b, T_T, add_comm] using abs_Δ_le a (T_mem (pt c) b)

theorem energyNorm_conv_le (σ : Meas X) (d : h ∈ D X) : en (conv σ h) ≤ ‖σ‖ * en h := by
  have := (abs_le.1 (abs_apply_le σ (norm_conv_Δ (conv_mem σ d) d))).2
  rw [conv_swap, ← energyNorm_sq (conv_mem σ d)] at this
  nlinarith [mul_nonneg (norm_nonneg σ) (energyNorm_nonneg h)]

theorem norm_dirac_le (x : X) : ‖dirac x‖ ≤ 1 := (pos_dirac x).norm_le

theorem energyNorm_T_le (x) (d : h ∈ D X) : en (T x h) ≤ en h := by
  simpa using (energyNorm_conv_le (dirac x) d).trans (mul_le_of_le_one_left (energyNorm_nonneg h) (norm_dirac_le x))

theorem Δ_T_le (x) (d : h ∈ D X) : Δ (T x h) (T x h) ≤ Δ h h := (Real.sqrt_le_sqrt_iff (Δ_nonneg d)).1 (energyNorm_T_le x d)

theorem eq_far (d : h ∈ D X) (z : Δ h h ≤ 0) (x) : h x = h far := eq_of_forall_dist_le fun ε e => by
  obtain ⟨C, u⟩ := exists_unit X
  obtain ⟨p, a, -, u, -⟩ := u h h ε e
  have : conv (Δ p) h = 0 := by simpa [show en h = 0 from Real.sqrt_eq_zero_of_nonpos z] using norm_conv_Δ a d
  simpa [this, Real.dist_eq, abs_sub_comm] using (abs_le_norm _ x).trans u

def shrink (ε : ℝ) (f : C(X, ℝ)) : C(X, ℝ) := (f - ε • 1) ⊔ 0 - (-f - ε • 1) ⊔ 0

theorem shrink_apply : shrink ε f x = max (f x - ε) 0 - max (-f x - ε) 0 := by simp [shrink]
theorem shrink_eq_zero (l : |f x| ≤ ε) : shrink ε f x = 0 := by rw [shrink_apply]; grind
theorem dist_shrink (e : 0 ≤ ε) (f : C(X, ℝ)) : dist f (shrink ε f) ≤ ε :=
  (dist_eq_norm ..).trans_le (norm_le fun x => by rw [ContinuousMap.sub_apply, shrink_apply]; grind)

theorem deg_cut (d : f ∈ D X) (t : ℝ) : Deg ((f - t • 1) ⊔ 0) (2 * ‖Δ f‖) :=
  ⟨sup_mem (sub_mem d (const_mem t)) (zero_mem _), by simpa using isLocal.kato_inequality (sub_mem d (const_mem t))⟩

theorem deg_shrink (d : f ∈ D X) (ε) : Deg (shrink ε f) (4 * ‖Δ f‖) := by
  have a := deg_cut d ε; have b := deg_cut (neg_mem d) ε
  rw [map_neg, norm_neg] at b
  exact ⟨sub_mem a.1 b.1, by rw [shrink, map_sub]; exact (norm_sub_le ..).trans (by linarith [a.2, b.2])⟩

theorem Δ_local (d : g ∈ D X) (c : ℝ) (z : ∀ x, g x = c ∨ f x = 0) : Δ g f = 0 := by
  refine (isClosed_eq (Δ g).continuous continuous_const).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨h, a, near⟩ := dense_D.exists_dist_lt f (half_pos e)
  refine ⟨shrink (ε / 2) h, ?_, by linarith [dist_triangle f h (shrink (ε / 2) h), dist_shrink (half_pos e).le h]⟩
  simpa using isLocal.disjoint (sub_mem d (const_mem c)) (deg_shrink a (ε / 2)).1 fun x => (z x).imp (fun e => by simp [e]) fun e =>
    shrink_eq_zero (by simpa [e] using (ContinuousMap.dist_apply_le_dist x).trans near.le)

theorem Δ_sup (d : h ∈ D X) : Δ (h ⊔ 0) (h ⊔ 0) = Δ h (h ⊔ 0) := by
  simpa [sub_eq_zero] using Δ_local (f := h ⊔ 0) (sub_mem (sup_mem d (zero_mem _)) d) 0 fun x => by simpa [sub_eq_zero] using le_total 0 (h x)

theorem Δ_sup_le (d : h ∈ D X) : Δ (h ⊔ 0) (h ⊔ 0) ≤ Δ h h := by
  have a := sup_mem d (zero_mem _)
  have := Δ_nonneg (sub_mem d a)
  simp only [map_sub, sub_apply, Δ_symm a d] at this; linarith [Δ_sup d]

theorem Δ_inf_le (a : h ∈ D X) (b : g ∈ D X) (z : Δ g ((h - g) ⊔ 0) = 0) : Δ (h ⊓ g) (h ⊓ g) ≤ Δ h h := by
  have d := sup_mem (sub_mem a b) (zero_mem _)
  have e := Δ_sup (sub_mem a b)
  rw [show h ⊓ g = h - (h - g) ⊔ 0 by ext; simp; grind]
  simp only [map_sub, sub_apply, Δ_symm d a] at e ⊢; linarith [Δ_nonneg d]

theorem exists_bump {Z Z' : Set X} (c : IsClosed Z) (c' : IsClosed Z') (d : Disjoint Z Z') :
    ∃ h ∈ D X, (∀ x, h x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ Z, h x = 0) ∧ ∀ x ∈ Z', h x = 1 := by
  obtain ⟨f, a, b⟩ := exists_urysohn c c' d
  obtain ⟨h, m, near⟩ := dense_D.exists_dist_lt ((3 : ℝ) • f - 1) one_pos
  have k (x) : |3 * f x - 1 - h x| < 1 := (ContinuousMap.dist_apply_le_dist x).trans_lt near
  refine ⟨(h ⊔ 0) ⊓ 1, inf_mem (sup_mem m (zero_mem _)) one_mem_D, by simp, eventually_nhdsSet_iff_forall.2 fun x z => ?_, fun x z => ?_⟩
  · filter_upwards [(h.continuous.tendsto x).eventually_le_const (u := 0) (by linarith [(abs_lt.1 (k x)).1, a x z])] with y l; simp [l]
  · simp [show 1 ≤ h x by linarith [(abs_lt.1 (k x)).2, b x z]]

variable (X) in
def Ran : Submodule ℝ (Meas X) := (D X).map Δ

theorem exists_section {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (S : Submodule ℝ E) :
    ∃ p : F →ₗ[ℝ] S, ∀ h ∈ S, f (p (f h)) = f h := by
  obtain ⟨s, e⟩ := (f.domRestrict S).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨p, rfl⟩ := LinearMap.exists_extend s
  exact ⟨p, fun h d => congrArg Subtype.val (LinearMap.congr_fun e ⟨f h, ⟨h, d⟩, rfl⟩)⟩

variable (X) in
theorem exists_potential₂ : ∃ p : Meas X →ₗ[ℝ] C(X, ℝ), ∀ h ∈ D X, p (Δ h) = h - h far • 1 := by
  obtain ⟨p, e⟩ := exists_section Δ (D X)
  refine ⟨(.id - (dirac far).toLinearMap.smulRight 1) ∘ₗ (D X).subtype ∘ₗ p, fun h d => ?_⟩
  have k : Δ (p (Δ h)).1 = Δ h := e h d
  ext x
  have := eq_far (sub_mem (p (Δ h)).2 d) (by simp [k]) x
  simp at this ⊢; linarith

def pot : Meas X →ₗ[ℝ] C(X, ℝ) := (exists_potential₂ X).choose

theorem potential_laplacian (d : h ∈ D X) : pot (Δ h) = h - h far • 1 := (exists_potential₂ X).choose_spec h d
theorem potential_mem_domain (r : σ ∈ Ran X) : pot σ ∈ D X := by obtain ⟨h, d, rfl⟩ := r; exact potential_laplacian d ▸ sub_mem d (const_mem _)
theorem laplacian_potential (r : σ ∈ Ran X) : Δ (pot σ) = σ := by obtain ⟨h, d, rfl⟩ := r; simp [potential_laplacian d]
theorem potential_far (r : σ ∈ Ran X) : pot σ far = 0 := by obtain ⟨h, d, rfl⟩ := r; simp [potential_laplacian d]
theorem potential_eq_of_laplacian_eq (d : h ∈ D X) (e : Δ h = σ) (z : h far = 0) : σ ∈ Ran X ∧ pot σ = h := ⟨⟨h, d, e⟩, by simp [← e, potential_laplacian d, z]⟩

theorem potential_eq_of_forall_laplacian (e : ∀ g ∈ D X, Δ g h = σ g) (z : h far = 0) : σ ∈ Ran X ∧ pot σ = h :=
  have : IsPot h σ := fun g d => (isPot_laplacian_of_mem_domain d).eq ▸ e g (isPot_laplacian_of_mem_domain d).mem
  potential_eq_of_laplacian_eq this.mem this.eq z

theorem laplacian_apply_potential (r : σ ∈ Ran X) (d : h ∈ D X) : Δ h (pot σ) = σ h := by rw [Δ_symm d (potential_mem_domain r), laplacian_potential r]

theorem potential_mul_eq_conv_rev (τ) (r : σ ∈ Ran X) : τ ⊚ σ ∈ Ran X ∧ pot (τ ⊚ σ) = conv (rev τ) (pot σ) :=
  potential_eq_of_laplacian_eq (conv_mem _ (potential_mem_domain r)) (by rw [Δ_conv _ (potential_mem_domain r), laplacian_potential r, rev_rev, mul_swap]) (by simp [potential_far r])

theorem potential_push_eq_dil (k) (r : σ ∈ Ran X) : push k σ ∈ Ran X ∧ pot (push k σ) = dil k⁻¹ (pot σ) :=
  potential_eq_of_laplacian_eq (dil_mem _ (potential_mem_domain r)) (by rw [Δ_dil _ (potential_mem_domain r), laplacian_potential r, inv_inv]) (by simp [potential_far r])

def Weakly {ι} (S : ι → Meas X) (l : Filter ι) (σ : Meas X) : Prop := ∀ h, Tendsto (fun i => S i h) l (𝓝 (σ h))

theorem potential_eq_of_weak_limit {ι} {l : Filter ι} [l.NeBot] {S : ι → Meas X} (r : ∀ᶠ i in l, S i ∈ Ran X) (w : Weakly S l σ)
    (t : Tendsto (fun i => pot (S i)) l (𝓝 h)) : σ ∈ Ran X ∧ pot σ = h :=
  potential_eq_of_forall_laplacian (fun g d => tendsto_nhds_unique ((((Δ g).continuous.tendsto _).comp t).congr' (r.mono fun _ r => laplacian_apply_potential r d)) (w g))
    (tendsto_nhds_unique ((((dirac far).continuous.tendsto _).comp t).congr' (r.mono fun _ => potential_far)) tendsto_const_nhds)

theorem exists_tendsto {ι} {l : Filter ι} [l.NeBot] {G : ι → C(X, ℝ)} {b : ι → ℝ} (t : Tendsto b l (𝓝 0))
    (c : ∀ᶠ p in l ×ˢ l, ‖G p.1 - G p.2‖ ≤ b p.1 + b p.2) : ∃ g, Tendsto G l (𝓝 g) :=
  cauchy_map_iff_exists_tendsto.1 <| cauchy_map_iff'.2 <| tendsto_uniformity_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (c.mono fun _ => (dist_eq_norm ..).trans_le) (by simpa using (t.comp tendsto_fst).add (t.comp tendsto_snd))

theorem tendsto_potential_of_cauchy {ι} {l : Filter ι} [l.NeBot] {S : ι → Meas X} (r : ∀ᶠ i in l, S i ∈ Ran X) (w : Weakly S l σ) {b : ι → ℝ} (t : Tendsto b l (𝓝 0))
    (c : ∀ᶠ p in l ×ˢ l, ‖pot (S p.1 - S p.2)‖ ≤ b p.1 + b p.2) : σ ∈ Ran X ∧ Tendsto (fun i => pot (S i)) l (𝓝 (pot σ)) := by
  obtain ⟨g, t⟩ := exists_tendsto (G := fun i => pot (S i)) t (by simpa using c)
  obtain ⟨a, rfl⟩ := potential_eq_of_weak_limit r w t
  exact ⟨a, t⟩

end Grand.Ball
