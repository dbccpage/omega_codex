import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.MaximalCompactSubgroups
open Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
namespace LimitOfSolutions
section gen
variable {X : Type} {d : ℕ}

theorem locallyBounded_of_weight_bound {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] (wt : H → ℝ)
    (hpos : ∀ g, 0 < wt g) (hwt : ∀ Q, IsCompact Q → ∃ C, ∀ g ∈ Q, wt g ≤ C) (φ : H → ℂ)
    (h : MemWeightedSpace wt φ) : IsBorelLocallyBounded φ := by
  obtain ⟨b, hm, hb⟩ := h
  refine ⟨hm, fun C hC => ?_⟩
  obtain ⟨M, hM⟩ := hwt C hC
  refine ⟨|b| * |M|, fun g hg => (hb g).trans ?_⟩
  calc b * wt g ≤ |b| * wt g := mul_le_mul_of_nonneg_right (le_abs_self b) (hpos g).le
    _ ≤ |b| * |M| := mul_le_mul_of_nonneg_left ((hM g hg).trans (le_abs_self M)) (abs_nonneg b)

theorem expand (L : Vec d →ₗ[ℂ] (X → ℂ)) (v : Vec d) (x : X) :
    L v x = ∑ k, v k * L (Pi.single k 1) x := by
  have hv : v = ∑ k, v k • (Pi.single k 1 : Vec d) := by
    ext i; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]

theorem tendsto_zero_of {l : Filter ℂ} (f : ℂ → ℂ) (K : ℝ) (h : ∀ ε > (0:ℝ), ∀ᶠ t in l, ‖f t‖ ≤ ε * K) :
    Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / (|K| + 1)) (by positivity)] with t ht
  rw [dist_zero_right]
  calc ‖f t‖ ≤ ε / (|K| + 1) * K := ht
    _ ≤ ε / (|K| + 1) * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg K]

theorem lim1 [MeasurableSpace X] (ψ : ℂ → Vec d →ₗ[ℂ] (X → ℂ)) (wt : X → ℝ) (hpos : ∀ g, 0 < wt g)
    (hc : ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℂ), ∀ w, InE wt (ψ t w - ψ 0 w) (ε * ‖w‖))
    {l : Filter ℂ} (hl : l ≤ 𝓝 0) (u : ℂ → Vec d) (u0 : Vec d) (hu : Tendsto u l (𝓝 u0)) (g : X) :
    Tendsto (fun t => ψ t (u t) g) l (𝓝 (ψ 0 u0 g)) := by
  have h1 : Tendsto (fun t => ψ 0 (u t) g) l (𝓝 (ψ 0 u0 g)) := by
    have hc : Continuous ((LinearMap.proj g : (X → ℂ) →ₗ[ℂ] ℂ) ∘ₗ ψ 0) :=
      LinearMap.continuous_of_finiteDimensional _
    exact (hc.tendsto u0).comp hu
  have hb : ∀ᶠ t in l, ‖u t‖ ≤ ‖u0‖ + 1 := by
    have := (continuous_norm.tendsto u0).comp hu
    exact (this.eventually (gt_mem_nhds (lt_add_one ‖u0‖))).mono fun t ht => ht.le
  have h2 : Tendsto (fun t => ψ t (u t) g - ψ 0 (u t) g) l (𝓝 0) := by
    refine tendsto_zero_of _ ((‖u0‖ + 1) * wt g) fun ε hε => ?_
    filter_upwards [hl (hc ε hε), hb] with t ht hbt
    have := (ht (u t)).2 g
    rw [Pi.sub_apply] at this
    calc ‖ψ t (u t) g - ψ 0 (u t) g‖ ≤ ε * ‖u t‖ * wt g := this
      _ ≤ ε * (‖u0‖ + 1) * wt g := by gcongr; exact (hpos g).le
      _ = ε * ((‖u0‖ + 1) * wt g) := by ring
  have := h2.add h1
  simp only [sub_add_cancel, zero_add] at this
  exact this

theorem lim2 {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] (o : Oper H)
    (ψ : ℂ → Vec d →ₗ[ℂ] (H → ℂ)) (wt : H → ℝ) (hpos : ∀ g, 0 < wt g)
    (hc : ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℂ), ∀ w, InE wt (ψ t w - ψ 0 w) (ε * ‖w‖))
    (b : ℝ) (hb0 : 0 ≤ b) (hb : ∀ φ g s, (∀ x ∈ o.C, ‖φ (g * x)‖ ≤ s) → 0 ≤ s → ‖o.act φ g‖ ≤ b * s)
    (hsub : ∀ t w, o.act (ψ t w - ψ 0 w) = o.act (ψ t w) - o.act (ψ 0 w))
    (w : Vec d) (g : H) (M : ℝ) (hM : ∀ x ∈ o.C, wt (g * x) ≤ M) :
    Tendsto (fun t => o.act (ψ t w) g) (𝓝 0) (𝓝 (o.act (ψ 0 w) g)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_of _ (b * (‖w‖ * max M 1)) fun ε hε => ?_
  filter_upwards [hc ε hε] with t ht
  have e : o.act (ψ t w) g - o.act (ψ 0 w) g = o.act (ψ t w - ψ 0 w) g := by
    rw [hsub]; rfl
  rw [e]
  have := hb (ψ t w - ψ 0 w) g (ε * ‖w‖ * max M 1) (fun x hx => ?_) (by positivity)
  · calc _ ≤ b * (ε * ‖w‖ * max M 1) := this
      _ = ε * (b * (‖w‖ * max M 1)) := by ring
  · calc ‖(ψ t w - ψ 0 w) (g * x)‖ ≤ ε * ‖w‖ * wt (g * x) := (ht w).2 _
      _ ≤ ε * ‖w‖ * max M 1 := by gcongr; exact le_max_of_le_left (hM x hx)

def conjugateMatrix (B A : Vec d →ₗ[ℂ] Vec d) : Matrix (Fin d) (Fin d) ℂ :=
  if h : Function.Bijective B then
    LinearMap.toMatrix' (B ∘ₗ A ∘ₗ (LinearEquiv.ofBijective B h).symm.toLinearMap) else 0

theorem conjMatrix_mulVec₂ (B A : Vec d →ₗ[ℂ] Vec d) (h : Function.Bijective B) (u : Vec d) :
    conjugateMatrix B A *ᵥ u = B (A ((LinearEquiv.ofBijective B h).symm u)) := by
  rw [conjugateMatrix, dif_pos h, LinearMap.toMatrix'_mulVec]; rfl

theorem det_conjMatrix (B A : Vec d →ₗ[ℂ] Vec d) (h : Function.Bijective B) :
    (conjugateMatrix B A).det = LinearMap.det A := by
  rw [conjugateMatrix, dif_pos h, LinearMap.det_toMatrix']
  exact LinearMap.det_conj A (LinearEquiv.ofBijective B h)

theorem act_eq_conjMatrix_mulVec (act : (X → ℂ) → X → ℂ) (ψ : Vec d →ₗ[ℂ] (X → ℂ)) (B A : Vec d →ₗ[ℂ] Vec d)
    (h : Function.Bijective B) (hr : ∀ w, act (ψ (B w)) = ψ (B (A w))) (u : Vec d) :
    act (ψ u) = ψ (conjugateMatrix B A *ᵥ u) := by
  have e : B ((LinearEquiv.ofBijective B h).symm u) = u := (LinearEquiv.ofBijective B h).apply_symm_apply u
  have := hr ((LinearEquiv.ofBijective B h).symm u)
  rw [e] at this
  rw [this, conjMatrix_mulVec₂ B A h]

theorem conjMatrix_mulVec_of_smul (B A : Vec d →ₗ[ℂ] Vec d) (h : Function.Bijective B) (s : ℂ)
    (hs : ∀ w, A w = s • w) (u : Vec d) : conjugateMatrix B A *ᵥ u = A u := by
  have e : B ((LinearEquiv.ofBijective B h).symm u) = u := (LinearEquiv.ofBijective B h).apply_symm_apply u
  rw [conjMatrix_mulVec₂ B A h, hs, map_smul, e, hs]

theorem pts' (L : Vec d →ₗ[ℂ] (X → ℂ)) (hL : Function.Injective L) :
    ∃ (P : Finset X) (Λ : Matrix (Fin d) P ℂ), Λ * Matrix.of (fun (p : P) (j : Fin d) => L (Pi.single j 1) p) = 1 := by
  obtain ⟨P, hP⟩ := UnitaryWhittaker.CuspidalAdmissibility.pts (LinearMap.range L)
  let f : Vec d →ₗ[ℂ] (P → ℂ) := LinearMap.pi fun p : P => (LinearMap.proj (p : X)) ∘ₗ L
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    apply hL
    rw [map_zero]
    refine hP (L v) (LinearMap.mem_range_self L v) fun x hx => ?_
    have := congrFun hv ⟨x, hx⟩
    simpa [f] using this
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨P, LinearMap.toMatrix' g, ?_⟩
  have e : Matrix.of (fun (p : P) (j : Fin d) => L (Pi.single j 1) p) = LinearMap.toMatrix' f := by
    ext p j; simp [f, LinearMap.toMatrix'_apply]
  rw [e, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]

theorem tmul {m k q : Type} [Fintype k] {l : Filter ℂ} {A : ℂ → Matrix m k ℂ} {B : ℂ → Matrix k q ℂ}
    {A0 : Matrix m k ℂ} {B0 : Matrix k q ℂ} (hA : Tendsto A l (𝓝 A0)) (hB : Tendsto B l (𝓝 B0)) :
    Tendsto (fun t => A t * B t) l (𝓝 (A0 * B0)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun x _ =>
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA i) x).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hB x) j)

theorem tendsto_det₂ {l : Filter ℂ} {A : ℂ → Matrix (Fin d) (Fin d) ℂ} {A0 : Matrix (Fin d) (Fin d) ℂ}
    (hA : Tendsto A l (𝓝 A0)) : Tendsto (fun t => (A t).det) l (𝓝 A0.det) :=
  ((continuous_id.matrix_det).tendsto A0).comp hA

theorem tendsto_inv_of_tendsto_one {l : Filter ℂ} {A : ℂ → Matrix (Fin d) (Fin d) ℂ} (hA : Tendsto A l (𝓝 1)) :
    Tendsto (fun t => (A t)⁻¹) l (𝓝 1) := by
  have h : ContinuousAt Ring.inverse (1 : Matrix (Fin d) (Fin d) ℂ).det := by
    rw [det_one]
    simpa using NormedRing.inverse_continuousAt (1 : ℂˣ)
  have := (continuousAt_matrix_inv 1 h).tendsto.comp hA
  rw [inv_one] at this
  exact this

theorem tendsto_mulVec_of_tendsto_matrix {l : Filter ℂ} {A : ℂ → Matrix (Fin d) (Fin d) ℂ} {A0 : Matrix (Fin d) (Fin d) ℂ}
    (hA : Tendsto A l (𝓝 A0)) (w : Vec d) : Tendsto (fun t => A t *ᵥ w) l (𝓝 (A0 *ᵥ w)) :=
  ((continuous_id.matrix_mulVec continuous_const).tendsto A0).comp hA
end gen
end LimitOfSolutions

open LimitOfSolutions in
theorem limitOfSolutions_holds : LimitOfSolutions := by
  intro hO K _ _ n d sec c wt ψ B hpos hwt hpoly hinj hE hc hev
  obtain ⟨-, hO2, hO3, hO4, -, -⟩ := hO K n
  have hl : (𝓝[≠] (0:ℂ)) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hloc : ∀ t w, IsBorelLocallyBounded (ψ t w) := fun t w => locallyBounded_of_weight_bound wt hpos hwt _ (hE t w)
  have hpt : ∀ w g, Tendsto (fun t => ψ t w g) (𝓝[≠] (0:ℂ)) (𝓝 (ψ 0 w g)) := fun w g =>
    lim1 ψ wt hpos hc hl (fun _ => w) w tendsto_const_nhds g
  refine ⟨ψ 0, hinj, fun w => ⟨hloc 0 w, ?_, ?_⟩, fun o A hP => ?_⟩
  · intro γ g
    have hinv : ∀ᶠ t in 𝓝[≠] (0:ℂ), IsLeftRationalInvariant (ψ t w) := hev.mono fun t ht => by
      obtain ⟨v, hv⟩ := ht.1.2 w
      rw [← hv]; exact ht.2.inv v
    exact tendsto_nhds_unique ((hpt w _).congr' (hinv.mono fun t ht => ht γ g)) (hpt w g)
  · obtain ⟨C, N, hC⟩ := hpoly
    obtain ⟨b, -, hb⟩ := hE 0 w
    have hb0 : 0 ≤ b := by
      by_contra h; push Not at h
      have := hb 1
      nlinarith [norm_nonneg (ψ 0 w 1), hpos 1]
    exact ⟨b * C, N, fun g => (hb g).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC g) hb0)⟩
  obtain ⟨bo, hbo0, hbo⟩ := hO4 o
  have hsub : ∀ t w, o.act (ψ t w - ψ 0 w) = o.act (ψ t w) - o.act (ψ 0 w) := by
    intro t w
    have e : ψ t w - ψ 0 w = ψ t w + (-1 : ℂ) • ψ 0 w := by rw [neg_one_smul, sub_eq_add_neg]
    rw [e, (hO3 o _).2.2.2.1 _ (hloc t w) (hO2 _ _ (-1) 1 (hloc 0 w) (hloc 0 w)).2.1,
      (hO3 o _).2.2.1, neg_one_smul, sub_eq_add_neg]
  have hact : ∀ w g, Tendsto (fun t => o.act (ψ t w) g) (𝓝 0) (𝓝 (o.act (ψ 0 w) g)) := by
    intro w g
    obtain ⟨M, hM⟩ := hwt _ (o.cpt.image (continuous_const_mul g))
    exact lim2 o ψ wt hpos hc bo hbo0 hbo hsub w g M fun x hx => hM _ ⟨x, hx, rfl⟩
  obtain ⟨P, Λ, hΛ⟩ := pts' (ψ 0) hinj
  obtain ⟨E, hEd⟩ : ∃ E : ℂ → Matrix P (Fin d) ℂ,
    E = fun t => Matrix.of fun (p : P) (j : Fin d) => ψ t (Pi.single j 1) p.1 := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F : ℂ → Matrix P (Fin d) ℂ,
    F = fun t => Matrix.of fun (p : P) (j : Fin d) => o.act (ψ t (Pi.single j 1)) p.1 := ⟨_, rfl⟩
  obtain ⟨Cm, hCd⟩ : ∃ Cm : ℂ → Matrix (Fin d) (Fin d) ℂ,
    Cm = fun t => conjugateMatrix (B t) (A t : Vec d →ₗ[ℂ] Vec d) := ⟨_, rfl⟩
  have hΛ' : Λ * E 0 = 1 := by rw [hEd]; exact hΛ
  have hrel : ∀ᶠ t in 𝓝[≠] (0:ℂ), (∀ u, o.act (ψ t u) = ψ t (Cm t *ᵥ u)) ∧
      (Cm t).det = LinearMap.det (A t : Vec d →ₗ[ℂ] Vec d) ∧
      ∀ a : ℂ → ℂ, (∀ t w, A t w = a t • w) → ∀ u, Cm t *ᵥ u = A t u := hev.mono fun t ht => by
    rw [hCd]
    exact ⟨act_eq_conjMatrix_mulVec o.act (ψ t) (B t) _ ht.1 (fun w => ht.2.rel o A hP w), det_conjMatrix _ _ ht.1,
      fun a ha u => conjMatrix_mulVec_of_smul _ _ ht.1 (a t) (ha t) u⟩
  have hFE : ∀ᶠ t in 𝓝[≠] (0:ℂ), Λ * F t = (Λ * E t) * Cm t := hrel.mono fun t h => by
    rw [Matrix.mul_assoc]; congr 1
    ext p j
    rw [hEd, hFd, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [h.1, expand (ψ t) (Cm t *ᵥ _)]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  have hEt : Tendsto E (𝓝[≠] (0:ℂ)) (𝓝 (E 0)) := by
    rw [hEd]
    refine tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun j => ?_
    simp only [Matrix.of_apply]
    exact hpt _ _
  have hFt : Tendsto F (𝓝[≠] (0:ℂ)) (𝓝 (F 0)) := by
    rw [hFd]
    refine tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun j => ?_
    simp only [Matrix.of_apply]
    exact (hact _ _).mono_left hl
  have hMt : Tendsto (fun t => Λ * E t) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    rw [← hΛ']; exact tmul tendsto_const_nhds hEt
  have hdet : ∀ᶠ t in 𝓝[≠] (0:ℂ), IsUnit (Λ * E t).det := by
    have := tendsto_det₂ hMt
    rw [det_one] at this
    exact (this.eventually_ne one_ne_zero).mono fun t ht => isUnit_iff_ne_zero.2 ht
  have hCt : Tendsto Cm (𝓝[≠] (0:ℂ)) (𝓝 (Λ * F 0)) := by
    have k1 := tmul (tendsto_inv_of_tendsto_one hMt) (tmul (tendsto_const_nhds (x := Λ)) hFt)
    rw [Matrix.one_mul] at k1
    refine k1.congr' ?_
    filter_upwards [hFE, hdet] with t k2 k3
    rw [k2, Matrix.nonsing_inv_mul_cancel_left _ _ k3]
  refine ⟨Matrix.toLin' (Λ * F 0), fun w => ?_, ?_, fun a ha w => ?_⟩
  · funext g
    rw [Matrix.toLin'_apply]
    refine tendsto_nhds_unique ((hact w g).mono_left hl) ?_
    refine (lim1 ψ wt hpos hc hl _ _ (tendsto_mulVec_of_tendsto_matrix hCt w) g).congr' ?_
    filter_upwards [hrel] with t ht
    rw [ht.1]
  · rw [LinearMap.det_toLin']
    have hA : Tendsto (fun t => (LinearMap.toMatrix' (A t : Vec d →ₗ[ℂ] Vec d)).det) (𝓝[≠] (0:ℂ))
        (𝓝 (LinearMap.toMatrix' (A 0 : Vec d →ₗ[ℂ] Vec d)).det) := by
      refine tendsto_det₂ (A := fun t => LinearMap.toMatrix' (A t : Vec d →ₗ[ℂ] Vec d))
        (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
      simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
      exact (((continuous_apply i).comp (hP.1.continuous.clm_apply continuous_const)).tendsto 0).mono_left hl
    simp only [LinearMap.det_toMatrix'] at hA
    refine tendsto_nhds_unique (tendsto_det₂ hCt) (hA.congr' ?_)
    filter_upwards [hrel] with t ht
    exact ht.2.1.symm
  · rw [Matrix.toLin'_apply]
    refine tendsto_nhds_unique (tendsto_mulVec_of_tendsto_matrix hCt w) ?_
    have h0 : Tendsto (fun t => A t w) (𝓝[≠] (0:ℂ)) (𝓝 (a 0 • w)) := by
      rw [← ha 0 w]; exact ((hP.1.continuous.clm_apply continuous_const).tendsto 0).mono_left hl
    refine h0.congr' ?_
    filter_upwards [hrel] with t ht
    exact (ht.2.2 a ha w).symm
end IsobaricSumTheory
end
