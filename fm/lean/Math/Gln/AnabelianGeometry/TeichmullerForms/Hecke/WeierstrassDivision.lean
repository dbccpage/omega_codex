import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.Weierstrass
open Filter Topology Metric
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : ℕ}

section superposition
variable (K : Type*) [TopologicalSpace K] [CompactSpace K]

theorem exists_pointwise {n : ℕ} (m : E [×n]→L[ℂ] ℂ) :
    ∃ M : C(K, E) [×n]→L[ℂ] C(K, ℂ), ‖M‖ ≤ ‖m‖ ∧ ∀ u t, M u t = m fun i => u i t := by
  let M : MultilinearMap ℂ (fun _ : Fin n => C(K, E)) C(K, ℂ) :=
    { toFun := fun u => ⟨fun t => m fun i => u i t, by fun_prop⟩
      map_update_add' := fun u i a b => ContinuousMap.ext fun t =>
        (m.compContinuousLinearMap fun _ => ContinuousMap.evalCLM ℂ t).map_update_add u i a b
      map_update_smul' := fun u i c a => ContinuousMap.ext fun t =>
        (m.compContinuousLinearMap fun _ => ContinuousMap.evalCLM ℂ t).map_update_smul u i c a }
  have h (u) : ‖M u‖ ≤ ‖m‖ * ∏ i, ‖u i‖ :=
    (ContinuousMap.norm_le _ (by positivity)).2 fun t =>
      m.le_opNorm_mul_prod_of_le fun i => (u i).norm_coe_le_norm t
  exact ⟨M.mkContinuous _ h, M.mkContinuous_norm_le (norm_nonneg _) h, fun _ _ => rfl⟩

theorem exists_superposition {g : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ} {R : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall g p 0 R) :
    ∃ G : C(K, E) → C(K, ℂ), ∀ u, ‖u‖ₑ < R → AnalyticAt ℂ G u ∧ ∀ t, G u t = g (u t) := by
  choose M hM hMp using fun n => exists_pointwise K (p n)
  let q : FormalMultilinearSeries ℂ C(K, E) C(K, ℂ) := M
  have hR : R ≤ q.radius := h.r_le.trans (FormalMultilinearSeries.radius_le_of_le hM)
  refine ⟨q.sum, fun u hu => ?_⟩
  have hq := mem_eball_zero_iff.2 (hu.trans_le hR)
  refine ⟨q.analyticOnNhd u hq, fun t => ?_⟩
  refine ((ContinuousMap.evalCLM ℂ t).hasSum (q.hasSum hq)).unique ?_
  simpa [q, hMp] using
    h.hasSum (mem_eball_zero_iff.2 ((enorm_le_iff_norm_le.2 (u.norm_coe_le_norm t)).trans_lt hu))

end superposition

theorem exists_restriction {g : E × ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃ r > 0, ∃ a : E → C(sphere (0 : ℂ) r, ℂ), AnalyticAt ℂ a 0 ∧ ∀ᶠ w in 𝓝 0,
      DifferentiableOn ℂ (fun s => g (w, s)) (closedBall 0 r) ∧ ∀ t, a w t = g (w, t) := by
  obtain ⟨p, R, h⟩ := hg
  obtain ⟨r, -, hr, hrR⟩ := ENNReal.lt_iff_exists_real_btwn.1 h.r_pos
  rw [ENNReal.ofReal_pos] at hr
  obtain ⟨G, hG⟩ := exists_superposition (sphere (0 : ℂ) r) h
  let L : E →L[ℂ] C(sphere (0 : ℂ) r, E × ℂ) := ContinuousLinearMap.const ℂ _ ∘L .inl ℂ E ℂ
  let u (w : E) : C(sphere (0 : ℂ) r, E × ℂ) := L w + ⟨fun t => (0, t), by fun_prop⟩
  have hu (w t) : u w t = (w, t.1) := by simp [u, L]
  have hlt (w) (hw : ‖w‖ ≤ r) : ‖u w‖ₑ < R := by
    refine lt_of_le_of_lt ?_ hrR
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_le _ hr.le).2 fun t => by simp [hu, hw])
  refine ⟨r, hr, G ∘ u, (hG _ (hlt 0 (by simpa using hr.le))).1.comp
    ((L.analyticAt 0).add analyticAt_const), ?_⟩
  filter_upwards [closedBall_mem_nhds 0 hr] with w hw
  rw [mem_closedBall_zero_iff] at hw
  refine ⟨fun s hs => ?_, fun t => by rw [← hu]; exact (hG _ (hlt w hw)).2 t⟩
  refine (h.analyticOnNhd (w, s) (mem_eball_zero_iff.2 (lt_of_le_of_lt ?_ hrR))).curry_right
    |>.differentiableWithinAt
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (by simpa [hw] using hs)

theorem exists_cauchy_functional {r : ℝ} (hr : 0 < r) :
    ∃ Λ : C(sphere (0 : ℂ) r, ℂ) →L[ℂ] ℂ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 r) →
      ∀ s ∈ ball (0 : ℂ) r, ∀ h : C(sphere (0 : ℂ) r, ℂ), (∀ t, h t * (t - s) = f t) → Λ h = f s := by
  let c : C(ℝ, sphere (0 : ℂ) r) :=
    ⟨fun θ => ⟨circleMap 0 r θ, circleMap_mem_sphere 0 hr.le θ⟩, by fun_prop⟩
  let L : C(sphere (0 : ℂ) r, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun h => ∫ θ in 0..2 * Real.pi, circleMap 0 r θ * Complex.I * h (c θ)
      map_add' := fun a b => by
        simp only [ContinuousMap.add_apply, mul_add]
        apply intervalIntegral.integral_add <;> apply Continuous.intervalIntegrable <;> fun_prop
      map_smul' := fun z a => by simp [mul_left_comm _ z] }
  have hL (h) : ‖L h‖ ≤ |r| * |2 * Real.pi - 0| * ‖h‖ := by
    rw [mul_right_comm]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    simpa using mul_le_mul_of_nonneg_left (h.norm_coe_le_norm (c θ)) (abs_nonneg r)
  refine ⟨(2 * Real.pi * Complex.I)⁻¹ • L.mkContinuous _ hL, fun f hf s hs h hh => ?_⟩
  refine (inv_smul_eq_iff₀ Complex.two_pi_I_ne_zero).2 ?_
  rw [← hf.circleIntegral_sub_inv_smul hs]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have e : h (c θ) * (circleMap 0 r θ - s) = f (circleMap 0 r θ) := hh (c θ)
  have := sub_ne_zero.2 (circleMap_ne_mem_ball hs θ)
  simp only [deriv_circleMap, smul_eq_mul, ← e]
  field_simp

def poly (c : Fin d → ℂ) (s : ℂ) : ℂ := ∑ j, c j * s ^ (j : ℕ)

theorem poly_sub (a b : Fin d → ℂ) (s : ℂ) : poly (a - b) s = poly a s - poly b s := by
  simp [poly, sub_mul]

theorem pow_sub_pow_eq {k : ℕ} (hk : k ≤ d) (t s : ℂ) :
    t ^ k - s ^ k = (t - s) * poly (fun j : Fin d => if j < k then t ^ (k - 1 - j) else 0) s := by
  have : (Finset.range d).filter (· < k) = Finset.range k := by ext; simp; omega
  rw [poly, Fin.sum_univ_eq_sum_range fun j => (if j < k then t ^ (k - 1 - j) else 0) * s ^ j]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter, this, mul_comm (t ^ _)]
  linear_combination geom_sum₂_mul s t k

theorem exists_dividedDifference {K : Type*} [TopologicalSpace K] [CompactSpace K] (z : C(K, ℂ)) (d : ℕ) :
    ∃ H : Fin d → (Fin d → ℂ) → C(K, ℂ), (∀ j c, AnalyticAt ℂ (H j) c) ∧ ∀ c t s,
      z t ^ d + poly c (z t) = s ^ d + poly c s + (z t - s) * poly (fun j => H j c t) s := by
  let D (k : ℕ) (j : Fin d) : C(K, ℂ) := if j < k then z ^ (k - 1 - j) else 0
  have hD {k} (hk : k ≤ d) (t s) : z t ^ k - s ^ k = (z t - s) * poly (fun j => D k j t) s := by
    rw [pow_sub_pow_eq hk]
    congr with j
    simp only [D]
    split_ifs <;> rfl
  refine ⟨fun j c => D d j + ∑ k, c k • D k j, fun j c => ContDiffAt.analyticAt (by fun_prop),
    fun c t s => ?_⟩
  have h₁ : poly (fun j => (D d j + ∑ k, c k • D k j) t) s =
      poly (fun j => D d j t) s + ∑ k, c k * poly (fun j => D k j t) s := by
    simpa [poly, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      using Finset.sum_comm
  have h₂ : poly c (z t) - poly c s = (z t - s) * ∑ k, c k * poly (fun j => D k j t) s := by
    rw [Finset.mul_sum, poly, poly, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by linear_combination c k * hD k.2.le t s
  linear_combination hD le_rfl t s + h₂ - (z t - s) * h₁

theorem exists_inverse {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {f : E → A}
    {x : E} (hf : AnalyticAt ℂ f x) (h : IsUnit (f x)) :
    ∃ u, AnalyticAt ℂ u x ∧ ∀ᶠ y in 𝓝 x, u y * f y = 1 :=
  ⟨Ring.inverse ∘ f, (analyticAt_inverse h.unit).comp (f := f) hf,
    (hf.continuousAt.eventually_mem (Units.isOpen.mem_nhds h)).mono fun _ => Ring.inverse_mul_cancel _⟩

theorem generic_division {g : E × ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (d : ℕ) :
    ∃ (q : (E × (Fin d → ℂ)) × ℂ → ℂ) (R : E × (Fin d → ℂ) → Fin d → ℂ),
      AnalyticAt ℂ q 0 ∧ AnalyticAt ℂ R 0 ∧ ∀ᶠ p in 𝓝 0,
        g (p.1.1, p.2) = q p * (p.2 ^ d + poly p.1.2 p.2) + poly (R p.1) p.2 := by
  obtain ⟨r, hr, a, ha, hag⟩ := exists_restriction hg
  obtain ⟨Λ, hΛ⟩ := exists_cauchy_functional hr
  let z : C(sphere (0 : ℂ) r, ℂ) := ⟨Subtype.val, by fun_prop⟩
  have hz : IsUnit z := z.isUnit_iff_forall_ne_zero.2 (ne_zero_of_mem_sphere hr.ne')
  obtain ⟨H, hH, hP⟩ := exists_dividedDifference z d
  obtain ⟨u, hu, hu₁⟩ := exists_inverse (f := fun c : Fin d → ℂ => z ^ d + ∑ k, c k • z ^ (k : ℕ))
    (x := 0) (ContDiffAt.analyticAt (by fun_prop)) (by simpa using hz.pow d)
  obtain ⟨v, hv, hv₁⟩ := exists_inverse (f := fun s : ℂ => z - s • 1) (x := 0)
    (ContDiffAt.analyticAt (by fun_prop)) (by simpa using hz)
  have hau : AnalyticAt ℂ (fun p : E × (Fin d → ℂ) => a p.1 * u p.2) 0 :=
    (ha.comp_of_eq analyticAt_fst rfl).mul (hu.comp_of_eq analyticAt_snd rfl)
  refine ⟨fun p => Λ (a p.1.1 * u p.1.2 * v p.2), fun p j => Λ (a p.1 * u p.2 * H j p.2),
    (Λ.analyticAt _).comp ((hau.comp_of_eq analyticAt_fst rfl).mul (hv.comp_of_eq analyticAt_snd rfl)),
    .pi fun j => (Λ.analyticAt _).comp (hau.mul ((hH j _).comp analyticAt_snd)), ?_⟩
  filter_upwards [(hag.prod_nhds hu₁).prod_nhds (hv₁.and (ball_mem_nhds 0 hr))]
  rintro ⟨⟨w, c⟩, s⟩ ⟨⟨⟨hd, hw⟩, hc⟩, hs, hsr⟩
  have hc (t) : u c t * (z t ^ d + poly c (z t)) = 1 := by simpa [poly] using congr($hc t)
  have hs (t) : v s t * (z t - s) = 1 := by simpa using congr($hs t)
  have e : a w * v s =
      (s ^ d + poly c s) • (a w * u c * v s) + ∑ j : Fin d, s ^ (j : ℕ) • (a w * u c * H j c) := by
    ext t
    have : (∑ j : Fin d, s ^ (j : ℕ) • (a w * u c * H j c)) t =
        a w t * u c t * poly (fun j => H j c t) s := by
      simp [poly, Finset.mul_sum, mul_comm (s ^ _), mul_assoc]
    simp only [ContinuousMap.add_apply, this, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    linear_combination a w t * u c t * (v s t * hP c t s + poly (fun j => H j c t) s * hs t) -
      a w t * v s t * hc t
  refine (hΛ _ hd s hsr (a w * v s) fun t => ?_).symm.trans ?_
  · rw [← hw, ContinuousMap.mul_apply, mul_assoc]
    exact (congrArg _ (hs t)).trans (mul_one _)
  · simp only [e, map_add, map_sum, map_smul, smul_eq_mul, poly, mul_comm (Λ _)]

variable [CompleteSpace E]

theorem exists_coefficients {R : E × (Fin d → ℂ) → Fin d → ℂ} (hR : AnalyticAt ℂ R 0) :
    ∃ c, AnalyticAt ℂ c 0 ∧ c 0 = 0 ∧ ∀ᶠ w in 𝓝 0, c w = R (w, c w) - R (0, c w) := by
  let Φ (p : E × (Fin d → ℂ)) := p.2 - (R p - R (0, p.2))
  have hΦ : AnalyticAt ℂ Φ (0, 0) :=
    analyticAt_snd.sub (hR.sub (hR.comp_of_eq (analyticAt_const.prod analyticAt_snd) rfl))
  have hi : (fderiv ℂ Φ (0, 0) ∘L .inr ℂ _ _).IsInvertible := by
    refine ⟨.refl _ _, (hasFDerivAt_id (0 : Fin d → ℂ)).unique ?_⟩
    exact (hΦ.differentiableAt.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right _ _)).congr_of_eventuallyEq
      (.of_forall fun c => by simp [Φ])
  have h : ContDiffAt ℂ ω Φ (0, 0) := hΦ.contDiffAt
  refine ⟨h.implicitFunction (by simp) hi, (h.contDiffAt_implicitFunction _ hi).analyticAt,
    h.implicitFunction_apply_self _ hi, ?_⟩
  filter_upwards [h.eventually_apply_implicitFunction (by simp) hi] with w hw
  exact sub_eq_zero.1 (hw.trans (by simp [Φ]))

theorem preparation {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hd : analyticOrderAt (fun s => f (0, s)) 0 = d) :
    ∃ (u : E × ℂ → ℂ) (c : E → Fin d → ℂ), AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ AnalyticAt ℂ c 0 ∧ c 0 = 0 ∧
      ∀ᶠ p in 𝓝 0, f p = u p * (p.2 ^ d + poly (c p.1) p.2) := by
  obtain ⟨v, hv, hv₀, hfv⟩ := hf.curry_right.analyticOrderAt_eq_natCast.1 hd
  have hv' : AnalyticAt ℂ (fun p : E × ℂ => v p.2) 0 := hv.comp analyticAt_snd
  obtain ⟨q, R, hq, hR, e⟩ := generic_division (hf.div hv' hv₀) d
  obtain ⟨c, hc, hc₀, hcR⟩ := exists_coefficients hR
  have hc' : AnalyticAt ℂ (fun p : E × ℂ => c p.1) 0 := hc.comp_of_eq analyticAt_fst rfl
  have h₁ := (analyticAt_fst.prod hc').prod analyticAt_snd
  have h₂ := ((analyticAt_const (v := (0 : E))).prod hc').prod analyticAt_snd
  have h₀ : (((0 : E), c 0), (0 : ℂ)) = 0 := by simp [hc₀]
  refine ⟨fun p => v p.2 * (1 + (q ((p.1, c p.1), p.2) - q ((0, c p.1), p.2))), c,
    hv'.mul (analyticAt_const.add ((hq.comp_of_eq h₁ h₀).sub (hq.comp_of_eq h₂ h₀))),
    by simpa using hv₀, hc, hc₀, ?_⟩
  rw [← h₀] at e
  filter_upwards [h₁.continuousAt.eventually e, h₂.continuousAt.eventually e, hcR.prod_nhds hfv,
    hv'.continuousAt.eventually_ne hv₀] with p e₁ e₂ ⟨e₃, e₄⟩ hp
  have e₃ := congr(poly $e₃ p.2)
  simp only [Pi.div_apply, div_eq_iff hp, poly_sub, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at e₁ e₂ e₃ e₄
  linear_combination e₁ - e₂ + e₄ - v p.2 * e₃

theorem division {f g : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hd : analyticOrderAt (fun s => f (0, s)) 0 = d) (hg : AnalyticAt ℂ g 0) :
    ∃ (q : E × ℂ → ℂ) (R : E → Fin d → ℂ), AnalyticAt ℂ q 0 ∧ AnalyticAt ℂ R 0 ∧
      ∀ᶠ p in 𝓝 0, g p = q p * f p + poly (R p.1) p.2 := by
  obtain ⟨u, c, hu, hu₀, hc, hc₀, hfu⟩ := preparation hf hd
  obtain ⟨q, R, hq, hR, e⟩ := generic_division hg d
  have h₁ : AnalyticAt ℂ (fun p : E × ℂ => ((p.1, c p.1), p.2)) 0 :=
    (analyticAt_fst.prod (hc.comp_of_eq analyticAt_fst rfl)).prod analyticAt_snd
  have h₀ : (((0 : E), c 0), (0 : ℂ)) = 0 := by simp [hc₀]
  refine ⟨fun p => q ((p.1, c p.1), p.2) / u p, fun w => R (w, c w), (hq.comp_of_eq h₁ h₀).div hu hu₀,
    hR.comp_of_eq (analyticAt_id.prod hc) congr($h₀.1), ?_⟩
  rw [← h₀] at e
  filter_upwards [h₁.continuousAt.eventually e, hfu, hu.continuousAt.eventually_ne hu₀] with p e₁ e₂ hp
  rwa [e₂, ← mul_assoc, div_mul_cancel₀ _ hp]

end MainClauses.AnabelianReciprocity.Forms.Hecke.Weierstrass
