import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.HolomorphicIntegrals
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.AlgebraicityStatements
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
section
open Metric Set Filter Topology
noncomputable section
namespace UniformisedCompactification.HurwitzMinimumModulus
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem contAt_line {h : V → ℂ} {U : Set V} (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) {v b : V}
    {t : ℂ} (hm : b + t • v ∈ U) : ContinuousAt (fun p : V × ℂ => h (p.1 + p.2 • v)) (b, t) :=
  ContinuousAt.comp (g := h) (hh.continuousOn.continuousAt (hU.mem_nhds hm))
    ((continuous_fst.add (continuous_snd.smul continuous_const)).continuousAt)

theorem hurwitz {h : V → ℂ} {U : Set V} (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) {b v : V} {r : ℝ}
    (hr : 0 < r) (hin : ∀ t : ℂ, ‖t‖ ≤ r → b + t • v ∈ U)
    (hsph : ∀ t : ℂ, ‖t‖ = r → h (b + t • v) ≠ 0) (hb : h b = 0) :
    ∀ᶠ z in 𝓝 b, ∃ t : ℂ, ‖t‖ < r ∧ h (z + t • v) = 0 := by
  have hbU : b ∈ U := by simpa using hin 0 (by simpa using hr.le)
  have hcont : ContinuousOn (fun t : ℂ => ‖h (b + t • v)‖) (sphere (0 : ℂ) r) := by
    intro t ht
    have hm : b + t • v ∈ U := hin t (by simpa using ht.le)
    exact ((contAt_line hU hh hm).comp (Continuous.prodMk_right b).continuousAt).norm.continuousWithinAt
  obtain ⟨t0, ht0, hmin⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le) hcont
  set δ := ‖h (b + t0 • v)‖ with hδdef
  have hδ : 0 < δ := norm_pos_iff.2 (hsph t0 (by simpa using ht0))
  have E1 : ∀ᶠ z in 𝓝 b, ∀ t ∈ closedBall (0 : ℂ) r, z + t • v ∈ U := by
    refine (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually fun t ht => ?_
    have hm : b + t • v ∈ U := hin t (by simpa using ht)
    exact ((continuous_fst.add (continuous_snd.smul continuous_const)).continuousAt
      (x := (b, t))).eventually (hU.mem_nhds hm)
  have E2 : ∀ᶠ z in 𝓝 b, ∀ t ∈ sphere (0 : ℂ) r, δ / 2 < ‖h (z + t • v)‖ := by
    refine (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually fun t ht => ?_
    have hm : b + t • v ∈ U := hin t (by simpa using ht.le)
    have hval : δ / 2 < ‖h (b + t • v)‖ := lt_of_lt_of_le (half_lt_self hδ) (hmin ht)
    exact (contAt_line hU hh hm).norm.eventually (lt_mem_nhds hval)
  have E3 : ∀ᶠ z in 𝓝 b, ‖h z‖ < δ / 2 :=
    (hh.continuousOn.continuousAt (hU.mem_nhds hbU)).norm.eventually
      (gt_mem_nhds (by simpa [hb] using half_pos hδ))
  filter_upwards [E1, E2, E3] with z h1 h2 h3
  by_contra hno
  push Not at hno
  have hnz : ∀ t ∈ closedBall (0 : ℂ) r, h (z + t • v) ≠ 0 := by
    intro t ht
    rcases (show ‖t‖ ≤ r by simpa using ht).lt_or_eq with hlt | heq
    · exact hno t hlt
    · have := h2 t (by simpa using heq)
      intro h0; rw [h0, norm_zero] at this; linarith
  have hd : DifferentiableOn ℂ (fun t : ℂ => (h (z + t • v))⁻¹) (closedBall (0 : ℂ) r) := by
    intro t ht
    have hm := h1 t ht
    have hl : DifferentiableAt ℂ (fun s : ℂ => z + s • v) t :=
      (differentiableAt_const z).add (differentiableAt_id.smul_const v)
    have hc : DifferentiableAt ℂ (fun s : ℂ => h (z + s • v)) t :=
      ((hh _ hm).differentiableAt (hU.mem_nhds hm)).comp t hl
    exact (hc.inv (hnz t ht)).differentiableWithinAt
  have hdc : DiffContOnCl ℂ (fun t : ℂ => (h (z + t • v))⁻¹) (ball (0 : ℂ) r) := by
    apply DifferentiableOn.diffContOnCl; rw [closure_ball _ hr.ne']; exact hd
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (C := (δ / 2)⁻¹)
    (fun t ht => by
      rw [frontier_ball _ hr.ne'] at ht
      rw [norm_inv]; exact inv_anti₀ (half_pos hδ) (h2 t ht).le)
    (subset_closure (mem_ball_self hr))
  simp only [zero_smul, add_zero, norm_inv] at key
  have hz0 : 0 < ‖h z‖ := norm_pos_iff.2 (by simpa using hnz 0 (mem_closedBall_self hr.le))
  have := (inv_le_inv₀ hz0 (half_pos hδ)).1 key
  linarith
end HurwitzMinimumModulus
end UniformisedCompactification
end
end
section
open Metric Set Filter Topology
noncomputable section
namespace UniformisedCompactification.HurwitzMinimumModulus
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem strict_ball {g : V → ℂ} {U : Set V} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) {b0 : V}
    (hb0 : b0 ∈ U) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ball b0 ρ ⊆ U ∧ ∀ x ∈ ball b0 ρ, ∀ y ∈ ball b0 ρ,
      ‖g x - g y - fderiv ℂ g b0 (x - y)‖ ≤ ε * ‖x - y‖ := by
  have hs : HasStrictFDerivAt g (fderiv ℂ g b0) b0 :=
    ((UnitarySimilitudeShimura.HolomorphicSmoothness.hol_contDiffOn hU hg).contDiffAt (hU.mem_nhds hb0)).hasStrictFDerivAt (by simp)
  have he := hs.isLittleO.def hε
  obtain ⟨ρ1, hρ1, hP⟩ := Metric.eventually_nhds_iff.1 he
  obtain ⟨ρ2, hρ2, hU2⟩ := Metric.isOpen_iff.1 hU b0 hb0
  refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, (ball_subset_ball (min_le_right _ _)).trans hU2, ?_⟩
  intro x hx y hy
  have := hP (y := (x, y)) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le hx (min_le_left _ _), lt_of_lt_of_le hy (min_le_left _ _)⟩)
  simpa using this

theorem flat_zero {h g : V → ℂ} {U : Set V} (hU : IsOpen U) (hh : DifferentiableOn ℂ h U)
    (hg : DifferentiableOn ℂ g U) {b0 v : V} (hb0 : b0 ∈ U) (hhb : h b0 = 0)
    (hgV : ∀ z ∈ U, h z = 0 → g z = 0) (hv : fderiv ℂ g b0 v = 1) :
    ∃ ρ > 0, ∀ z, dist z b0 < ρ → g z = 0 → z ∈ U ∧ h z = 0 := by
  set L := fderiv ℂ g b0
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  obtain ⟨ρ, hρ, hρU, hK0⟩ := strict_ball hU hg hb0 (ε := 1 / (2 * ‖v‖)) (by positivity)
  have K : ∀ y ∈ ball b0 ρ, ∀ t : ℂ, y + t • v ∈ ball b0 ρ → g (y + t • v) = g y → t = 0 := by
    intro y hy t hx hgt
    have := hK0 _ hx y hy
    rw [hgt, add_sub_cancel_left, sub_self, zero_sub, norm_neg, map_smul, hv, smul_eq_mul, mul_one,
      norm_smul] at this
    have h2 : ‖t‖ ≤ ‖t‖ / 2 := by
      calc ‖t‖ ≤ 1 / (2 * ‖v‖) * (‖t‖ * ‖v‖) := this
        _ = ‖t‖ / 2 := by field_simp
    exact norm_le_zero_iff.1 (by linarith [norm_nonneg t])
  have hgb : g b0 = 0 := hgV b0 hb0 hhb
  set r := ρ / (4 * ‖v‖) with hrdef
  have hr : 0 < r := by positivity
  have hrv : r * ‖v‖ = ρ / 4 := by rw [hrdef]; field_simp
  have hball : ∀ z : V, ∀ t : ℂ, dist z b0 < ρ / 2 → ‖t‖ ≤ r → z + t • v ∈ ball b0 ρ := by
    intro z t hz ht
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    calc ‖z - b0 + t • v‖ ≤ ‖z - b0‖ + ‖t • v‖ := norm_add_le _ _
      _ < ρ / 2 + ρ / 2 := by
          rw [← dist_eq_norm, norm_smul]
          have : ‖t‖ * ‖v‖ ≤ r * ‖v‖ := by gcongr
          linarith
      _ = ρ := by ring
  have hb0b : dist b0 b0 < ρ / 2 := by simp; linarith
  have E := hurwitz hU hh hr (v := v) (fun t ht => hρU (hball b0 t hb0b ht))
    (fun t ht h0 => by
      have := K b0 (mem_ball_self hρ) t (hball b0 t hb0b ht.le)
        (by rw [hgb]; exact hgV _ (hρU (hball b0 t hb0b ht.le)) h0)
      rw [this, norm_zero] at ht; linarith) hhb
  obtain ⟨ρ2, hρ2, hE⟩ := Metric.eventually_nhds_iff.1 E
  refine ⟨min ρ2 (ρ / 2), lt_min hρ2 (by linarith), fun z hz hgz => ?_⟩
  have hz2 : dist z b0 < ρ / 2 := lt_of_lt_of_le hz (min_le_right _ _)
  obtain ⟨t, ht, hzt⟩ := hE (lt_of_lt_of_le hz (min_le_left _ _))
  have hxb := hball z t hz2 ht.le
  have hzb : z ∈ ball b0 ρ := by
    rw [mem_ball]; linarith
  have ht0 := K z hzb t hxb (by rw [hgz]; exact hgV _ (hρU hxb) hzt)
  rw [ht0, zero_smul, add_zero] at hzt
  exact ⟨hρU hzb, hzt⟩
end HurwitzMinimumModulus
end UniformisedCompactification
end
end
section
open Metric Set Filter Topology
noncomputable section
namespace UniformisedCompactification.HurwitzMinimumModulus

theorem one_dim {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hinj : InjOn φ U)
    {t0 : ℂ} (ht0 : t0 ∈ U) : deriv φ t0 ≠ 0 := by
  intro hd
  set ψ : ℂ → ℂ := fun z => φ z - φ t0 with hψdef
  have hψa : AnalyticAt ℂ ψ t0 := (hφ.sub (differentiableOn_const _)).analyticAt (hU.mem_nhds ht0)
  have hnz : ¬ ∀ᶠ z in 𝓝 t0, ψ z = 0 := by
    intro hev
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 ((show ∀ᶠ z in 𝓝 t0, z ∈ U from hU.mem_nhds ht0).and hev)
    set z1 : ℂ := t0 + ((r / 2 : ℝ) : ℂ) with hyp533
    have hz1 : dist z1 t0 < r := by
      rw [dist_eq_norm, hyp533, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]; linarith
    obtain ⟨hz1U, hz1ψ⟩ := hball hz1
    have h1 : z1 = t0 := hinj hz1U ht0 (by simp only [hψdef] at hz1ψ; linear_combination hz1ψ)
    rw [hyp533, add_eq_left, Complex.ofReal_eq_zero] at h1
    linarith
  obtain ⟨k, g, hga, hg0, hgeq⟩ := hψa.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := hgeq.self_of_nhds
    simp only [hψdef, sub_self, pow_zero, one_smul] at this
    exact hg0 this.symm
  have hk1 : k ≠ 1 := by
    rintro rfl
    have hder : HasDerivAt (fun z => (z - t0) ^ 1 • g z) (g t0) t0 := by
      have h1 : HasDerivAt (fun z : ℂ => (z - t0) ^ 1) 1 t0 := by
        simpa using (hasDerivAt_id t0).sub_const t0
      have := h1.smul hga.differentiableAt.hasDerivAt
      exact this.congr_deriv (by simp)
    have hψd : deriv ψ t0 = 0 := by rw [hψdef, deriv_sub_const]; exact hd
    rw [(show ψ =ᶠ[𝓝 t0] fun z => (z - t0) ^ 1 • g z from hgeq).deriv_eq, hder.deriv] at hψd
    exact hg0 hψd
  set c0 := g t0 with hc0
  set c := c0 ^ ((k : ℂ)⁻¹) with hcdef
  have hck : c ^ k = c0 := Complex.cpow_nat_inv_pow c0 hk0
  let χ : ℂ → ℂ := fun z => (z - t0) * (c * (g z / c0) ^ ((k : ℂ)⁻¹))
  have hχk : ∀ z, χ z ^ k = (z - t0) ^ k * g z := by
    intro z
    simp only [χ, mul_pow, hck, Complex.cpow_nat_inv_pow _ hk0]
    field_simp
  have hχa : AnalyticAt ℂ χ t0 := by
    have h1 : AnalyticAt ℂ (fun z => g z / c0) t0 := hga.div analyticAt_const hg0
    have h2 : (fun z => g z / c0) t0 ∈ Complex.slitPlane := by
      show g t0 / c0 ∈ Complex.slitPlane; rw [← hc0, div_self hg0]; exact Complex.one_mem_slitPlane
    exact (analyticAt_id.sub analyticAt_const).mul (analyticAt_const.mul (h1.cpow analyticAt_const h2))
  have hχ0 : χ t0 = 0 := by simp [χ]
  rcases hχa.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · apply hnz
    filter_upwards [hconst, hgeq] with z hz hz2
    rw [hz2, smul_eq_mul, ← hχk, hz, hχ0, zero_pow hk0]
  · have hS : {z | z ∈ U ∧ ψ z = (z - t0) ^ k • g z} ∈ 𝓝 t0 := (show ∀ᶠ z in 𝓝 t0, z ∈ U from hU.mem_nhds ht0).and hgeq
    have himg : χ '' {z | z ∈ U ∧ ψ z = (z - t0) ^ k • g z} ∈ 𝓝 (0 : ℂ) := by
      rw [← hχ0]; exact hopen (Filter.image_mem_map hS)
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 himg
    have hprim := Complex.isPrimitiveRoot_exp k hk0
    set ζ := Complex.exp (2 * Real.pi * Complex.I / k)
    have hζk : ζ ^ k = 1 := hprim.pow_eq_one
    have hζ1 : ζ ≠ 1 := hprim.ne_one (by omega)
    have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hk0
    set e : ℂ := ((ε / 2 : ℝ) : ℂ) with hedef
    have he : ‖e‖ = ε / 2 := by
      rw [hedef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have he0 : e ≠ 0 := by rw [hedef, Ne, Complex.ofReal_eq_zero]; linarith
    obtain ⟨z1, ⟨hz1U, hz1e⟩, hz1⟩ := hεsub (show e ∈ ball (0 : ℂ) ε by
      rw [mem_ball, dist_zero_right, he]; linarith)
    obtain ⟨z2, ⟨hz2U, hz2e⟩, hz2⟩ := hεsub (show ζ * e ∈ ball (0 : ℂ) ε by
      rw [mem_ball, dist_zero_right, norm_mul, hζn, he]; linarith)
    have hψ1 : ψ z1 = e ^ k := by rw [hz1e, smul_eq_mul, ← hχk, hz1]
    have hψ2 : ψ z2 = e ^ k := by rw [hz2e, smul_eq_mul, ← hχk, hz2, mul_pow, hζk, one_mul]
    have hz12 : z1 = z2 := hinj hz1U hz2U (by
      have := hψ1.trans hψ2.symm; simp only [hψdef] at this; linear_combination this)
    apply hζ1
    have h3 : χ z1 = χ z2 := by rw [hz12]
    rw [hz1, hz2] at h3
    exact mul_right_cancel₀ he0 (h3.symm.trans (one_mul e).symm)

theorem base {U : Set (Fin 1 → ℂ)} {f : (Fin 1 → ℂ) → Fin 1 → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) : ∀ z ∈ U, fderiv ℂ f z ≠ 0 := by
  intro b hb hb0
  set v : Fin 1 → ℂ := fun _ => 1
  let emb : ℂ → Fin 1 → ℂ := fun t => t • v
  have hembc : Continuous emb := continuous_id.smul continuous_const
  have hemb : ∀ t, HasDerivAt emb v t := fun t => by simpa using (hasDerivAt_id t).smul_const v
  have hbe : emb (b 0) = b := by
    funext i; rw [Subsingleton.elim i 0]; simp [emb, v]
  let φ : ℂ → ℂ := fun t => f (emb t) 0
  have hU1 : IsOpen (emb ⁻¹' U) := hU.preimage hembc
  have hφd : DifferentiableOn ℂ φ (emb ⁻¹' U) := fun t ht =>
    (differentiableOn_pi.1 (hf.comp (fun s _ => (hemb s).differentiableAt.differentiableWithinAt)
      (fun s hs => hs)) 0) t ht
  have hφi : InjOn φ (emb ⁻¹' U) := by
    intro s hs t ht hst
    have h1 : f (emb s) = f (emb t) := by funext i; rw [Subsingleton.elim i 0]; exact hst
    have := congrFun (hinj hs ht h1) 0
    simpa [emb, v] using this
  have hb1 : b 0 ∈ emb ⁻¹' U := by show emb (b 0) ∈ U; rw [hbe]; exact hb
  apply one_dim hU1 hφd hφi hb1
  have hfb : HasFDerivAt f (fderiv ℂ f b) (emb (b 0)) := by
    rw [hbe]; exact ((hf b hb).differentiableAt (hU.mem_nhds hb)).hasFDerivAt
  have := hasDerivAt_pi.1 (hfb.comp_hasDerivAt (b 0) (hemb (b 0))) 0
  rw [show φ = fun x => (f ∘ emb) x 0 from rfl, this.deriv, hb0]; rfl
end HurwitzMinimumModulus
end UniformisedCompactification
end
end
section
open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace UniformisedCompactification.HurwitzMinimumModulus
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem fderivApply_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {g : V → F} {U : Set V} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (v : V) :
    DifferentiableOn ℂ (fun z => fderiv ℂ g z v) U := by
  have hc : ContDiffOn ℂ 2 g U := (UnitarySimilitudeShimura.HolomorphicSmoothness.hol_contDiffOn hU hg).of_le (by first | exact ENat.LEInfty.out | simp | decide | norm_num | exact WithTop.coe_le_coe.2 le_top)
  have h1 : ContDiffOn ℂ 1 (fun y => fderiv ℂ g y) U := hc.fderiv_of_isOpen hU (by norm_num)
  exact (h1.differentiableOn one_ne_zero).clm_apply (differentiableOn_const v)

def dl (h : V → ℂ) : List V → V → ℂ
  | [] => h
  | v :: l => fun z => fderiv ℂ (dl h l) z v

theorem differentiableOn_dl {h : V → ℂ} {U : Set V} (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) :
    ∀ l : List V, DifferentiableOn ℂ (dl h l) U
  | [] => hh
  | v :: l => fderivApply_diff hU (differentiableOn_dl hU hh l) v

theorem det_diff {m : ℕ} {f : (Fin m → ℂ) → Fin m → ℂ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun z => LinearMap.det (fderiv ℂ f z : (Fin m → ℂ) →ₗ[ℂ] Fin m → ℂ)) U := by
  rw [show (fun z => LinearMap.det (fderiv ℂ f z : (Fin m → ℂ) →ₗ[ℂ] Fin m → ℂ)) = fun z =>
    Matrix.det (LinearMap.toMatrix' (fderiv ℂ f z : (Fin m → ℂ) →ₗ[ℂ] Fin m → ℂ)) from
    funext fun z => (LinearMap.det_toMatrix' _).symm]
  simp only [Matrix.det_apply]
  apply DifferentiableOn.fun_sum; intro σ _
  simp only [Units.smul_def, zsmul_eq_mul]
  apply DifferentiableOn.mul (differentiableOn_const _)
  intro z hz
  have he : ∀ i j, DifferentiableAt ℂ (fun y => LinearMap.toMatrix' (fderiv ℂ f y : (Fin m → ℂ) →ₗ[ℂ] Fin m → ℂ) i j) z := by
    intro i j
    simp only [LinearMap.toMatrix'_apply]
    exact (differentiableOn_pi.1 (fderivApply_diff hU hf _) _ z hz).differentiableAt (hU.mem_nhds hz)
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => (he (σ i) i).hasFDerivAt)).differentiableAt.differentiableWithinAt

theorem line_deriv {h : V → ℂ} {U : Set V} (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) {b w : V}
    {R : ℝ} (hR : ∀ t ∈ ball (0 : ℂ) R, b + t • w ∈ U) (k : ℕ) :
    ∀ t ∈ ball (0 : ℂ) R, iteratedDeriv k (fun t : ℂ => h (b + t • w)) t =
      dl h (List.replicate k w) (b + t • w) := by
  induction k with
  | zero => intro t _; simp [dl]
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t : ℂ => h (b + t • w)) =ᶠ[𝓝 t]
        fun s => dl h (List.replicate k w) (b + s • w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) ih
    rw [hev.deriv_eq]
    have hl : HasDerivAt (fun s : ℂ => b + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add b
    have hg := ((differentiableOn_dl hU hh (List.replicate k w)) _ (hR t ht)).differentiableAt
      (hU.mem_nhds (hR t ht))
    exact (hg.hasFDerivAt.comp_hasDerivAt t hl).deriv

theorem exists_order {h : V → ℂ} {U : Set V} (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) {b : V}
    (hb : b ∈ U) (hne : ∀ r > 0, ∃ c ∈ ball b r, h c ≠ 0) : ∃ l : List V, dl h l b ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU b hb
  obtain ⟨c, hc, hc0⟩ := hne r hr
  set w := c - b with hwdef
  have hw : w ≠ 0 := by
    intro hw; apply hc0; have : c = b := sub_eq_zero.1 hw
    rw [this]; exact hall []
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hwr : ‖w‖ < r := by rw [mem_ball, dist_eq_norm] at hc; exact hc
  have hRpos : 0 < r / ‖w‖ := div_pos hr hwpos
  have hR : ∀ t ∈ ball (0 : ℂ) (r / ‖w‖), b + t • w ∈ U := by
    intro t ht; apply hrU
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    rw [mem_ball, dist_zero_right] at ht
    calc ‖t‖ * ‖w‖ < r / ‖w‖ * ‖w‖ := by gcongr
      _ = r := div_mul_cancel₀ r hwpos.ne'
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (r / ‖w‖) := by
    rw [mem_ball, dist_zero_right, norm_one, lt_div_iff₀ hwpos, one_mul]; exact hwr
  have hφ : DifferentiableOn ℂ (fun t : ℂ => h (b + t • w)) (ball 0 (r / ‖w‖)) :=
    hh.comp ((differentiableOn_const b).add (differentiableOn_id.smul_const w)) (fun t ht => hR t ht)
  have key := Complex.taylorSeries_eq_on_ball' h1 hφ
  have hz : ∀ n, iteratedDeriv n (fun t : ℂ => h (b + t • w)) 0 = 0 := fun n => by
    rw [line_deriv hU hh hR n 0 (mem_ball_self hRpos)]; simpa using hall _
  simp only [hz, mul_zero, zero_mul, tsum_zero] at key
  apply hc0; simpa [hwdef] using key.symm
end HurwitzMinimumModulus
end UniformisedCompactification
end
end
section
open Metric Set Filter Topology
noncomputable section
namespace UniformisedCompactification.HurwitzMinimumModulus
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem hasFDeriv_of_mem {F : V → V} {U : Set V} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {z : V}
    (hz : z ∈ U) : HasFDerivAt F (fderiv ℂ F z) z :=
  ((hF z hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt

theorem chart {F : V → V} {U : Set V} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {a : V}
    (ha : a ∈ U) (hinj : Function.Injective (fderiv ℂ F a)) :
    ∃ (G : V → V) (W : Set V), IsOpen W ∧ F a ∈ W ∧ G (F a) = a ∧ (∀ w ∈ W, G w ∈ U ∧ F (G w) = w) ∧
      DifferentiableOn ℂ G W ∧ ∀ x, fderiv ℂ G (F a) (fderiv ℂ F a x) = x := by
  have hc : ContDiffOn ℂ 1 F U := (UnitarySimilitudeShimura.HolomorphicSmoothness.hol_contDiffOn hU hF).of_le (by simp)
  let A : V ≃L[ℂ] V :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℂ F a : V →ₗ[ℂ] V) hinj).toContinuousLinearEquiv
  have hA : (A : V →L[ℂ] V) = fderiv ℂ F a := by ext x; rfl
  have hFa : HasFDerivAt F (A : V →L[ℂ] V) a := hA ▸ hasFDeriv_of_mem hU hF ha
  let Φ := (hc.contDiffAt (hU.mem_nhds ha)).toOpenPartialHomeomorph F hFa one_ne_zero
  have hΦ : (Φ : V → V) = F := rfl
  let O : Set V := U ∩ (fun z => fderiv ℂ F z) ⁻¹' range ((↑) : (V ≃L[ℂ] V) → V →L[ℂ] V)
  have hO : IsOpen O :=
    (hc.continuousOn_fderiv_of_isOpen hU le_rfl).isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have haO : a ∈ O := ⟨ha, A, hA⟩
  have hsrc : a ∈ Φ.source :=
    (hc.contDiffAt (hU.mem_nhds ha)).mem_toOpenPartialHomeomorph_source hFa one_ne_zero
  have hGa : Φ.symm (F a) = a := by rw [← hΦ]; exact Φ.left_inv hsrc
  have hder : ∀ w ∈ Φ.target ∩ Φ.symm ⁻¹' O, ∃ e : V ≃L[ℂ] V,
      (e : V →L[ℂ] V) = fderiv ℂ F (Φ.symm w) ∧ HasFDerivAt Φ.symm (e.symm : V →L[ℂ] V) w := by
    rintro w ⟨hw, hwO⟩
    obtain ⟨e, he⟩ := hwO.2
    refine ⟨e, he, Φ.hasFDerivAt_symm hw ?_⟩
    rw [he]; exact hasFDeriv_of_mem hU hF hwO.1
  have hW : F a ∈ Φ.target ∩ Φ.symm ⁻¹' O := by
    refine ⟨?_, ?_⟩
    · rw [← hΦ]; exact Φ.map_source hsrc
    · show Φ.symm (F a) ∈ O; rw [hGa]; exact haO
  refine ⟨Φ.symm, Φ.target ∩ Φ.symm ⁻¹' O, Φ.isOpen_inter_preimage_symm hO, hW, hGa, ?_, ?_, ?_⟩
  · rintro w ⟨hw, hwO⟩; exact ⟨hwO.1, Φ.right_inv hw⟩
  · intro w hw; obtain ⟨e, -, h⟩ := hder w hw; exact h.differentiableAt.differentiableWithinAt
  · intro x
    obtain ⟨e, he, h⟩ := hder (F a) hW
    rw [hGa] at he
    rw [h.fderiv, ← he]; simp
end HurwitzMinimumModulus
end UniformisedCompactification
end
end
section
open Metric Set Filter Topology
noncomputable section
namespace UniformisedCompactification.HurwitzMinimumModulus

def InjDeriv (n : ℕ) : Prop := ∀ (U : Set (Fin n → ℂ)) (g : (Fin n → ℂ) → Fin n → ℂ), IsOpen U →
  DifferentiableOn ℂ g U → InjOn g U → ∀ z ∈ U, Function.Injective (fderiv ℂ g z)

theorem exists_entry {n : ℕ} {A : (Fin n → ℂ) →L[ℂ] Fin n → ℂ} (hA : A ≠ 0) :
    ∃ i j, A (Pi.single j 1) i ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hA
  apply ContinuousLinearMap.coe_injective
  refine LinearMap.pi_ext fun j c => ?_
  have : (Pi.single j c : Fin n → ℂ) = c • Pi.single j 1 := by
    ext k; by_cases hk : k = j <;> simp [hk]
  ext i
  simp [this, hall i j]

theorem phi_zero {n : ℕ} {A : (Fin n → ℂ) →L[ℂ] Fin n → ℂ} {i j : Fin n}
    (hij : A (Pi.single j 1) i ≠ 0) (x : Fin n → ℂ) (hx : x + (A x i - x j) • Pi.single j 1 = 0) :
    x = 0 := by
  have hc : ∀ k, x k + (A x i - x j) * (Pi.single j 1 : Fin n → ℂ) k = 0 := fun k => by
    simpa using congrFun hx k
  have hoff : ∀ k, k ≠ j → x k = 0 := fun k hk => by simpa [Pi.single_apply, hk] using hc k
  have hAx : A x i = 0 := by
    have := hc j; simp at this; linear_combination this
  have hxe : x = x j • Pi.single j 1 := by
    ext k; by_cases hk : k = j
    · subst hk; simp
    · simp [hk, hoff k hk]
  have h2 := congrArg (fun y => A y i) hxe
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at h2
  rw [hAx] at h2
  have hxj : x j = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact h
    · exact absurd h hij
  ext k; by_cases hk : k = j
  · subst hk; simpa using hxj
  · simpa using hoff k hk

theorem step {n : ℕ} (IH : InjDeriv n) {U : Set (Fin (n + 1) → ℂ)} {f : (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {a : Fin (n + 1) → ℂ} (ha : a ∈ U)
    (hA : fderiv ℂ f a ≠ 0) : Function.Injective (fderiv ℂ f a) := by
  obtain ⟨i, j, hij⟩ := exists_entry hA
  set A := fderiv ℂ f a with hAdef
  set e : Fin (n + 1) → ℂ := Pi.single j 1 with hedef
  let P : Fin (n + 1) → (Fin (n + 1) → ℂ) →L[ℂ] ℂ := fun k => ContinuousLinearMap.proj k
  let Φ : (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ := fun z => z + (f z i - z j) • e
  have hΦj : ∀ z, Φ z j = f z i := by intro z; simp [Φ, e]
  have hΦo : ∀ z m, Φ z (j.succAbove m) = z (j.succAbove m) := by
    intro z m; simp [Φ, e, Fin.succAbove_ne]
  have hfa : HasFDerivAt f A a := hasFDeriv_of_mem hU hf ha
  have hΦder : HasFDerivAt Φ (ContinuousLinearMap.id ℂ _ + ((P i).comp A - P j).smulRight e) a :=
    (hasFDerivAt_id a).add ((((P i).hasFDerivAt.comp a hfa).sub (P j).hasFDerivAt).smul_const e)
  have hΦval : ∀ x, fderiv ℂ Φ a x = x + (A x i - x j) • e := by
    intro x; rw [hΦder.fderiv]; simp [P]
  have hΦd : DifferentiableOn ℂ Φ U := differentiableOn_id.add
    ((((P i).differentiable.comp_differentiableOn hf).sub (P j).differentiableOn).smul_const e)
  have hΦinj : Function.Injective (fderiv ℂ Φ a) := by
    rw [injective_iff_map_eq_zero]; intro x hx; rw [hΦval] at hx; exact phi_zero hij x hx
  obtain ⟨G, W, hW, hΦW, hGb, hGW, hGd, hG'⟩ := chart hU hΦd ha hΦinj
  set c := f a i with hcdef
  let ι : (Fin n → ℂ) → Fin (n + 1) → ℂ := fun y => Fin.insertNth j c y
  have hιd : Differentiable ℂ ι := by
    refine differentiable_pi.2 fun k => ?_
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨m, rfl⟩
    · simp [ι]
    · simp only [ι, Fin.insertNth_apply_succAbove]; exact differentiable_apply m
  set y0 : Fin n → ℂ := fun m => a (j.succAbove m) with hyp523
  have hιy0 : ι y0 = Φ a := by
    ext k; rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨m, rfl⟩
    · simp [ι, hΦj, c]
    · simp [ι, hΦo, y0]
  let U' := ι ⁻¹' W
  have hU' : IsOpen U' := hW.preimage hιd.continuous
  have hy0 : y0 ∈ U' := by show ι y0 ∈ W; rw [hιy0]; exact hΦW
  let k : (Fin n → ℂ) → Fin n → ℂ := fun y m => f (G (ι y)) (i.succAbove m)
  have hfG : ∀ w ∈ W, f (G w) i = w j := by intro w hw; rw [← hΦj, (hGW w hw).2]
  have hkd : DifferentiableOn ℂ k U' := by
    have h1 : DifferentiableOn ℂ (fun y => f (G (ι y))) U' :=
      hf.comp (hGd.comp hιd.differentiableOn (fun y hy => hy)) (fun y hy => (hGW _ hy).1)
    exact differentiableOn_pi.2 fun m => differentiableOn_pi.1 h1 (i.succAbove m)
  have hkinj : InjOn k U' := by
    intro y hy y' hy' hyy
    have hfe : f (G (ι y)) = f (G (ι y')) := by
      ext l; rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨m, rfl⟩
      · rw [hfG _ hy, hfG _ hy']; simp [ι]
      · exact congrFun hyy m
    have hG := hinj (hGW _ hy).1 (hGW _ hy').1 hfe
    have hι : ι y = ι y' := by rw [← (hGW _ hy).2, ← (hGW _ hy').2, hG]
    ext m; have := congrFun hι (j.succAbove m); simpa [ι] using this
  have hkI := IH U' k hU' hkd hkinj y0 hy0
  rw [injective_iff_map_eq_zero]
  intro x hx
  set q := fderiv ℂ Φ a x with hqdef
  have hqx : q = x - x j • e := by
    rw [hqdef, hΦval, hx]; simp [sub_eq_add_neg]
  set p : Fin n → ℂ := fun m => x (j.succAbove m) with hpdef
  have hline : ∀ t : ℂ, ι (y0 + t • p) = Φ a + t • q := by
    intro t; ext l; rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨m, rfl⟩
    · simp [ι, hqx, hΦj, c, e]
    · simp [ι, hqx, hΦo, y0, p, e, Fin.succAbove_ne]
  have hl : HasDerivAt (fun t : ℂ => Φ a + t • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const q).const_add (Φ a)
  have hGh : HasFDerivAt G (fderiv ℂ G (Φ a)) (Φ a) :=
    ((hGd _ hΦW).differentiableAt (hW.mem_nhds hΦW)).hasFDerivAt
  have hfh : HasFDerivAt f A (G (Φ a)) := by rw [hGb]; exact hfa
  have hF := (hfh.comp (Φ a) hGh).comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  have hGq : fderiv ℂ G (Φ a) q = x := hG' x
  rw [ContinuousLinearMap.comp_apply, hGq, hx] at hF
  have hk1 : HasDerivAt (fun t : ℂ => k (y0 + t • p)) 0 0 := by
    have : (fun t : ℂ => k (y0 + t • p)) = fun t m => ((f ∘ G) ∘ fun t => Φ a + t • q) t (i.succAbove m) := by
      funext t m; simp only [k, hline, Function.comp]
    rw [this]
    refine hasDerivAt_pi.2 fun m => ?_
    simpa using hasDerivAt_pi.1 hF (i.succAbove m)
  have hk2 : HasDerivAt (fun t : ℂ => k (y0 + t • p)) (fderiv ℂ k y0 p) 0 := by
    have hkh := ((hkd _ hy0).differentiableAt (hU'.mem_nhds hy0)).hasFDerivAt
    have hlp : HasDerivAt (fun t : ℂ => y0 + t • p) p 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const p).const_add y0
    exact hkh.comp_hasDerivAt_of_eq (0 : ℂ) hlp (by simp)
  have hp : p = 0 := hkI (by rw [map_zero]; exact hk2.unique hk1)
  have hq : q = 0 := by
    ext l; rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨m, rfl⟩
    · simp [hqx, e]
    · have := congrFun hp m
      simp [hqx, e, Fin.succAbove_ne, p] at this ⊢; exact this
  rw [hq, map_zero] at hGq
  exact hGq.symm
end HurwitzMinimumModulus
end UniformisedCompactification
end
end
section
open Metric Set Filter Topology
noncomputable section
namespace UniformisedCompactification.HurwitzMinimumModulus
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem curve_contra {f : V → V} {g : V → ℂ} {U : Set V} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) (hg : DifferentiableOn ℂ g U) {b0 v : V} (hb0 : b0 ∈ U) (hgb : g b0 = 0)
    (hv : fderiv ℂ g b0 v = 1) (h2 : 2 ≤ Module.finrank ℂ V) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : ∀ z, dist z b0 < ρ → g z = 0 → fderiv ℂ f z = 0) : False := by
  set L := fderiv ℂ g b0
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ LinearMap.ker (L : V →ₗ[ℂ] ℂ), u ≠ 0 :=
    (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_self]; omega))
  have hLu : L u = 0 := hu
  let Φ : V → V := fun z => z + (g z - L z) • v
  have hLΦ : ∀ z, L (Φ z) = g z := by intro z; simp [Φ, map_add, map_smul, hv]
  have hΦd : DifferentiableOn ℂ Φ U :=
    differentiableOn_id.add ((hg.sub L.differentiableOn).smul_const v)
  have hΦder : HasFDerivAt Φ (ContinuousLinearMap.id ℂ V + (L - L).smulRight v) b0 :=
    (hasFDerivAt_id b0).add
      ((((hg b0 hb0).differentiableAt (hU.mem_nhds hb0)).hasFDerivAt.sub L.hasFDerivAt).smul_const v)
  have hΦinj : Function.Injective (fderiv ℂ Φ b0) := by
    rw [hΦder.fderiv]; intro x y hxy; simpa using hxy
  obtain ⟨G, W, hW, hΦW, hGb, hGW, hGd, -⟩ := chart hU hΦd hb0 hΦinj
  let γ : ℂ → V := fun s => G (Φ b0 + s • u)
  have hl : Continuous (fun s : ℂ => Φ b0 + s • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : Tendsto (fun s : ℂ => Φ b0 + s • u) (𝓝 0) (𝓝 (Φ b0)) := by simpa using hl.tendsto 0
  have ev1 : ∀ᶠ s in 𝓝 (0 : ℂ), Φ b0 + s • u ∈ W := h0.eventually (hW.mem_nhds hΦW)
  have hGc : ContinuousAt G (Φ b0) := ((hGd _ hΦW).differentiableAt (hW.mem_nhds hΦW)).continuousAt
  have ev2 : ∀ᶠ s in 𝓝 (0 : ℂ), γ s ∈ ball b0 ρ := by
    have : Tendsto γ (𝓝 0) (𝓝 b0) := by rw [← hGb]; exact hGc.tendsto.comp h0
    exact this.eventually (ball_mem_nhds b0 hρ)
  obtain ⟨σ, hσ, hS⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  have hγU : ∀ s ∈ ball (0 : ℂ) σ, γ s ∈ U := fun s hs => (hGW _ (hS hs).1).1
  have hgγ : ∀ s ∈ ball (0 : ℂ) σ, g (γ s) = 0 := by
    intro s hs
    rw [← hLΦ, (hGW _ (hS hs).1).2, map_add, map_smul, hLu, smul_zero, add_zero, hLΦ, hgb]
  have hder : ∀ s ∈ ball (0 : ℂ) σ, HasFDerivAt (f ∘ γ) (0 : ℂ →L[ℂ] V) s := by
    intro s hs
    have hw := (hS hs).1
    have hγd : DifferentiableAt ℂ γ s :=
      ((hGd _ hw).differentiableAt (hW.mem_nhds hw)).comp s
        ((differentiableAt_const _).add (differentiableAt_id.smul_const u))
    have hfd := (hf _ (hγU s hs)).differentiableAt (hU.mem_nhds (hγU s hs))
    have := hfd.hasFDerivAt.comp s hγd.hasFDerivAt
    rwa [hM _ (hS hs).2 (hgγ s hs), ContinuousLinearMap.zero_comp] at this
  have hconst : ∀ s ∈ ball (0 : ℂ) σ, f (γ s) = f (γ 0) := by
    intro s hs
    exact (convex_ball (0 : ℂ) σ).is_const_of_fderivWithin_eq_zero (f := f ∘ γ)
      (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hder x hx).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hx))
      hs (mem_ball_self hσ)
  set s1 : ℂ := ((σ / 2 : ℝ) : ℂ) with hyp484
  have hs1 : s1 ∈ ball (0 : ℂ) σ := by
    rw [mem_ball, dist_zero_right, hyp484, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hne : γ s1 ≠ γ 0 := by
    intro heq
    have := congrArg Φ heq
    rw [(hGW _ (hS hs1).1).2, (hGW _ (hS (mem_ball_self hσ)).1).2] at this
    have h' : s1 • u = 0 := by simpa using this
    rcases smul_eq_zero.1 h' with h | h
    · rw [hyp484, Complex.ofReal_eq_zero] at h
      linarith
    · exact hu0 h
  exact hne (hinj (hγU s1 hs1) (hγU 0 (mem_ball_self hσ)) (hconst s1 hs1))

theorem no_zero {f : V → V} {h : V → ℂ} {U : Set V} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) (hh : DifferentiableOn ℂ h U) (h2 : 2 ≤ Module.finrank ℂ V)
    (hV : ∀ z ∈ U, h z = 0 → fderiv ℂ f z = 0) : ∀ z ∈ U, h z ≠ 0 := by
  intro b hb hb0
  have hne : ∀ z ∈ U, ∀ r > 0, ∃ c ∈ ball z r, h c ≠ 0 := by
    intro z hz r hr
    by_contra hall
    push Not at hall
    obtain ⟨r2, hr2, hU2⟩ := Metric.isOpen_iff.1 hU z hz
    set r3 := min r r2
    have hr3 : 0 < r3 := lt_min hr hr2
    have hsub : ball z r3 ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hU2
    have hzero : ∀ x ∈ ball z r3, fderiv ℂ f x = 0 := fun x hx =>
      hV x (hsub hx) (hall x (ball_subset_ball (min_le_left _ _) hx))
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (M := V) (by omega)
    obtain ⟨e, he⟩ := exists_ne (0 : V)
    have hne : 0 < ‖e‖ := norm_pos_iff.2 he
    set y := z + ((r3 / 2 / ‖e‖ : ℝ) : ℂ) • e with hydef
    have hy : y ∈ ball z r3 := by
      rw [mem_ball, dist_eq_norm, hydef, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hne.ne']
      linarith
    have hyz : y ≠ z := by
      intro hyz
      have h' : ((r3 / 2 / ‖e‖ : ℝ) : ℂ) • e = 0 := by
        have := congrArg (· - z) hyz; simpa [hydef] using this
      rcases smul_eq_zero.1 h' with h | h
      · rw [Complex.ofReal_eq_zero] at h
        have : 0 < r3 / 2 / ‖e‖ := by positivity
        linarith
      · exact he h
    have := (convex_ball z r3).is_const_of_fderivWithin_eq_zero (hf.mono hsub)
      (fun x hx => by rw [fderivWithin_of_isOpen isOpen_ball hx]; exact hzero x hx) hy (mem_ball_self hr3)
    exact hyz (hinj (hsub hy) (hsub (mem_ball_self hr3)) this)
  have hex : ∃ k, ∃ z ∈ U, h z = 0 ∧ ∃ l : List V, l.length = k ∧ dl h l z ≠ 0 := by
    obtain ⟨l, hl⟩ := exists_order hU hh hb (hne b hb)
    exact ⟨l.length, b, hb, hb0, l, rfl, hl⟩
  classical
  obtain ⟨b0, hb0U, hhb0, l, hl, hl0⟩ := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, ∀ z ∈ U, h z = 0 → ∀ l : List V, l.length = k → dl h l z = 0 := by
    intro k hk z hz hz0 l hl
    by_contra hc
    exact Nat.find_min hex hk ⟨z, hz, hz0, l, hl, hc⟩
  cases l with
  | nil => exact hl0 hhb0
  | cons v l' =>
    have hlen : l'.length < Nat.find hex := by simp at hl; omega
    have hgV : ∀ z ∈ U, h z = 0 → dl h l' z = 0 := fun z hz hz0 => hmin _ hlen z hz hz0 l' rfl
    have hg := differentiableOn_dl hU hh l'
    have hc : fderiv ℂ (dl h l') b0 v ≠ 0 := hl0
    have hv1 : fderiv ℂ (dl h l') b0 ((fderiv ℂ (dl h l') b0 v)⁻¹ • v) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hc]
    obtain ⟨ρ, hρ, hM⟩ := flat_zero hU hh hg hb0U hhb0 hgV hv1
    exact curve_contra hU hf hinj hg hb0U (hgV b0 hb0U hhb0) hv1 h2 hρ
      (fun z hz hgz => hV z (hM z hz hgz).1 (hM z hz hgz).2)
end HurwitzMinimumModulus
end UniformisedCompactification
end
end
section
open Metric Set Filter Topology
noncomputable section
namespace UniformisedCompactification
namespace HurwitzMinimumModulus

theorem injDeriv_all : ∀ n, InjDeriv n
  | 0 => fun _ _ _ _ _ _ _ x y _ => Subsingleton.elim x y
  | n + 1 => by
    intro U f hU hf hinj
    have hstep : ∀ z ∈ U, fderiv ℂ f z ≠ 0 → Function.Injective (fderiv ℂ f z) :=
      fun z hz h => step (injDeriv_all n) hU hf hinj hz h
    have hnz : ∀ z ∈ U, fderiv ℂ f z ≠ 0 := by
      rcases n with _ | n
      · exact base hU hf hinj
      · intro z hz h0
        have hV : ∀ w ∈ U, LinearMap.det (fderiv ℂ f w : (Fin (n + 2) → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) = 0 →
            fderiv ℂ f w = 0 := by
          intro w hw hdet
          by_contra hne
          exact LinearMap.det_eq_zero_iff_ker_ne_bot.1 hdet (LinearMap.ker_eq_bot.2 (hstep w hw hne))
        refine no_zero hU hf hinj (det_diff hU hf) (by simp) hV z hz ?_
        rw [LinearMap.det_eq_zero_iff_ker_ne_bot, h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero]
        exact top_ne_bot
    intro z hz
    exact hstep z hz (hnz z hz)

end HurwitzMinimumModulus

theorem osgood : UniformisedCompactification.Osgood := by
  intro n U g hU hg hinj z hz hdet
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.1 hdet
    (LinearMap.ker_eq_bot.2 (HurwitzMinimumModulus.injDeriv_all n U g hU hg hinj z hz))

theorem osgood_open {n : ℕ} {U : Set (Fin n → ℂ)} {g : (Fin n → ℂ) → Fin n → ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hinj : InjOn g U) :
    IsOpen (g '' U) ∧ DifferentiableOn ℂ (Function.invFunOn g U) (g '' U) := by
  have key : ∀ a ∈ U, ∃ W : Set (Fin n → ℂ), IsOpen W ∧ g a ∈ W ∧ W ⊆ g '' U ∧
      DifferentiableAt ℂ (Function.invFunOn g U) (g a) := by
    intro a ha
    obtain ⟨G, W, hW, hgW, -, hGW, hGd, -⟩ :=
      HurwitzMinimumModulus.chart hU hg ha (HurwitzMinimumModulus.injDeriv_all n U g hU hg hinj a ha)
    have hsub : W ⊆ g '' U := fun w hw => ⟨G w, (hGW w hw).1, (hGW w hw).2⟩
    refine ⟨W, hW, hgW, hsub, ?_⟩
    have heq : Function.invFunOn g U =ᶠ[𝓝 (g a)] G := by
      filter_upwards [hW.mem_nhds hgW] with w hw
      have hex : ∃ x ∈ U, g x = w := hsub hw
      exact hinj (Function.invFunOn_mem hex) (hGW w hw).1
        ((Function.invFunOn_eq hex).trans (hGW w hw).2.symm)
    exact ((hGd _ hgW).differentiableAt (hW.mem_nhds hgW)).congr_of_eventuallyEq heq
  constructor
  · rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨W, hW, hgW, hsub, -⟩ := key a ha
    exact ⟨W, hsub, hW, hgW⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨W, -, -, -, hd⟩ := key a ha
    exact hd.differentiableWithinAt
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry Topology NumberField
open UnitaryShimuraModels (Coc)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
noncomputable section
namespace UniformisedCompactification
def PiLoc : Prop := ForAllUniformisations fun F _ _ _ _ Y f _ _ u => ∀ (j : u.J) (p : {ζ : PlacewiseMatrixTwo F // InDom ζ} → UniformisedCohomology.Pts f),
  (∀ ζ, (p ζ).1 = u.π j (standardFrame₂ ζ.1)) → IsLocalHomeomorph p
end UniformisedCompactification
end
end
