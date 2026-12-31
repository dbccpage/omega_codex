import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.FunctionFieldLanglands
def unitModulusGeometricSums : Subalgebra ℂ (ℕ → ℂ) := Algebra.adjoin ℂ {f | ∃ x : ℂ, ‖x‖ = 1 ∧ f = fun k => x ^ k}
theorem expSum_add {K : Type} [Field K] (f g : Kˣ →₀ K) (n : ℕ) : ev (f + g) n = ev f n + ev g n := by
  unfold ev; rw [Finsupp.sum_add_index'] <;> simp [add_mul]
theorem expSum_single {K : Type} [Field K] (x : Kˣ) (c : K) (n : ℕ) : ev (Finsupp.single x c) n = c * (x : K) ^ n := by
  unfold ev; rw [Finsupp.sum_single_index]; simp
theorem mul_pow_mem_unitModulusGeometricSums (c x : ℂ) (hx : ‖x‖ = 1) : (fun k : ℕ => c * x ^ k) ∈ unitModulusGeometricSums :=
  unitModulusGeometricSums.smul_mem (Algebra.subset_adjoin (s := {f : ℕ → ℂ | ∃ x : ℂ, ‖x‖ = 1 ∧ f = fun k => x ^ k}) ⟨x, hx, rfl⟩) c
theorem exists_expSum_of_mem_unitModulusGeometricSums {u : ℕ → ℂ} (hu : u ∈ unitModulusGeometricSums) : ∃ g : ℂˣ →₀ ℂ, (∀ x ∈ g.support, ‖(x : ℂ)‖ = 1) ∧ ∀ k, u k = ev g k := by
  have h : u ∈ Subalgebra.toSubmodule unitModulusGeometricSums := hu
  rw [unitModulusGeometricSums, Algebra.adjoin_eq_span] at h
  induction h using Submodule.span_induction with
  | mem f hf =>
    have : ∃ x : ℂ, ‖x‖ = 1 ∧ f = fun k => x ^ k := by
      clear hu
      induction hf using Submonoid.closure_induction with
      | mem f hf => exact hf
      | one => exact ⟨1, by simp, by ext; simp⟩
      | mul f g _ _ h1 h2 =>
        obtain ⟨x, hx, rfl⟩ := h1; obtain ⟨y, hy, rfl⟩ := h2
        exact ⟨x * y, by simp [hx, hy], by ext; simp [mul_pow]⟩
    obtain ⟨x, hx, rfl⟩ := this
    have h0 : x ≠ 0 := by rintro rfl; simp at hx
    refine ⟨Finsupp.single (Units.mk0 x h0) 1, fun y hy => ?_, fun k => by simp [expSum_single]⟩
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]; simpa using hx
  | zero => exact ⟨0, by simp, by simp [ev]⟩
  | add f g hf hg h1 h2 =>
    rw [← Algebra.adjoin_eq_span] at hf hg
    obtain ⟨a, ha, ea⟩ := h1 hf; obtain ⟨b, hb, eb⟩ := h2 hg
    refine ⟨a + b, fun x hx => ?_, fun k => by simp [expSum_add, ea, eb]⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
    exacts [ha x h, hb x h]
  | smul c f hf h1 =>
    rw [← Algebra.adjoin_eq_span] at hf
    obtain ⟨a, ha, ea⟩ := h1 hf
    refine ⟨c • a, fun x hx => ha x (Finsupp.support_smul hx), fun k => ?_⟩
    simp only [Pi.smul_apply, ea, ev, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.mul_sum]; simp [mul_assoc]
theorem bounded_of_mem_unitModulusGeometricSums {u : ℕ → ℂ} (hu : u ∈ unitModulusGeometricSums) : ∃ C, ∀ k, ‖u k‖ ≤ C := by
  obtain ⟨g, hg, e⟩ := exists_expSum_of_mem_unitModulusGeometricSums hu
  refine ⟨∑ x ∈ g.support, ‖g x‖, fun k => ?_⟩
  rw [e, ev, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  simp [hg x hx]
theorem eq_zero_of_mem_unitModulusGeometricSums_of_tendsto (e3 : E3) {u : ℕ → ℂ} (hu : u ∈ unitModulusGeometricSums) (h : Tendsto u atTop (𝓝 0)) : u = 0 := by
  obtain ⟨g, hg, e⟩ := exists_expSum_of_mem_unitModulusGeometricSums hu
  have : g = 0 := by
    ext x
    by_contra hx
    have hx' : x ∈ g.support := Finsupp.mem_support_iff.2 hx
    have hp : 0 < ‖g x‖ := norm_pos_iff.2 hx
    obtain ⟨n₀, hn⟩ := Metric.tendsto_atTop.1 h (‖g x‖ / 2) (by positivity)
    have := (e3 g (‖g x‖ / 2) n₀ (fun n h => by simpa [e] using (hn n h).le) x hx').2 (hg x hx')
    linarith
  ext k; simp [e, this, ev]
theorem norm_eq_one_and_norm_coeff_le_of_mem_support (e1 : E1) (e3 : E3) (g : ℂˣ →₀ ℂ) (ε : ℝ) (k₀ : ℕ) (hb : ∀ k, k₀ ≤ k → ‖ev g k‖ ≤ ε)
    (hf : ∀ k, k₀ ≤ k → ∃ De ∈ unitModulusGeometricSums, ∃ e, 1 ≤ e ∧ De 0 ≠ 0 ∧ (fun m => De m * ev g (k + e * m)) ∈ unitModulusGeometricSums) :
    ∀ x ∈ g.support, ‖(x : ℂ)‖ = 1 ∧ ‖g x‖ ≤ ε := by
  have h3 := e3 g ε k₀ hb
  set U := g.filter fun x : ℂˣ => ‖(x : ℂ)‖ = 1
  set V := g.filter fun x : ℂˣ => ¬ ‖(x : ℂ)‖ = 1
  have hg : U + V = g := Finsupp.filter_add_filter_not _ _
  have hV : Tendsto (ev V) atTop (𝓝 0) := by
    unfold ev Finsupp.sum
    rw [← Finset.sum_const_zero (s := V.support)]
    refine tendsto_finsetSum _ fun x hx => ?_
    simp only [V, Finsupp.support_filter, Finset.mem_filter] at hx
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (lt_of_le_of_ne (h3 x hx.1).1 hx.2)).const_mul (V x)
  have hV0 : V = 0 := by
    refine e1 ℂ V k₀ fun k hk => ?_
    obtain ⟨De, hD, e, he, h0, hm⟩ := hf k hk
    have hU : (fun m => ev U (k + e * m)) ∈ unitModulusGeometricSums := by
      have : (fun m => ev U (k + e * m)) = ∑ x ∈ U.support, fun m : ℕ => (U x * (x : ℂ) ^ k) * ((x : ℂ) ^ e) ^ m := by
        ext m; simp [ev, Finsupp.sum, pow_add, pow_mul, mul_assoc]
      rw [this]
      refine unitModulusGeometricSums.sum_mem fun x hx => mul_pow_mem_unitModulusGeometricSums _ _ ?_
      simp only [U, Finsupp.support_filter, Finset.mem_filter] at hx
      simp [hx.2]
    have h1 : (fun m => De m * ev V (k + e * m)) ∈ unitModulusGeometricSums := by
      convert unitModulusGeometricSums.sub_mem hm (unitModulusGeometricSums.mul_mem hD hU) using 1
      ext m; rw [← hg]; simp [expSum_add, mul_add]
    obtain ⟨C, hC⟩ := bounded_of_mem_unitModulusGeometricSums hD
    have ht : Tendsto (fun m => k + e * m) atTop atTop :=
      tendsto_atTop_mono (fun m => by show m ≤ _; nlinarith) tendsto_id
    have h2 : Tendsto (fun m => De m * ev V (k + e * m)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun m => C * ‖ev V (k + e * m)‖) (fun m => ?_) ?_
      · rw [norm_mul]; gcongr; exact hC m
      · simpa using (hV.comp ht).norm.const_mul C
    have := congrFun (eq_zero_of_mem_unitModulusGeometricSums_of_tendsto e3 h1 h2) 0
    simpa [h0] using this
  intro x hx
  have : ‖(x : ℂ)‖ = 1 := by
    by_contra h
    have := DFunLike.congr_fun hV0 x
    simp [V, h] at this
    exact Finsupp.mem_support_iff.1 hx this
  exact ⟨this, (h3 x hx).2 this⟩
theorem exists_expSum_map_ringHom {K : Type} [Field K] (io : K →+* ℂ) (f : Kˣ →₀ K) : ∃ g : ℂˣ →₀ ℂ, (∀ k, ev g k = io (ev f k)) ∧
    (∀ x, g (Units.map (io : K →* ℂ) x) = io (f x)) ∧ ∀ y ∈ g.support, ∃ x ∈ f.support, y = Units.map (io : K →* ℂ) x := by
  have hi : Function.Injective (Units.map (io : K →* ℂ)) := Units.map_injective io.injective
  refine ⟨Finsupp.mapDomain (Units.map (io : K →* ℂ)) (f.mapRange io (map_zero _)), fun k => ?_, fun x => ?_, fun y hy => ?_⟩
  · unfold ev
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum]
  · rw [Finsupp.mapDomain_apply_of_injective hi]; simp
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    exact ⟨x, Finsupp.support_mapRange hx, rfl⟩
end PadicSections.G.FunctionFieldLanglands
