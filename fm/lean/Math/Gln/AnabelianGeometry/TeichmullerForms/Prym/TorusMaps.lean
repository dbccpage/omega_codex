import Gln.AnabelianGeometry.TeichmullerForms.Prym.Torus
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Semilinear
import Gln.AnabelianGeometry.TeichmullerForms.Prym.RiemannSurface

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.TorusMaps
open Rigidity RiemannSurface Siegel Matrix Topology Filter AbcNumberFields.Torelli

variable {ι J : Type} [Fintype ι] {τ τ' : Matrix ι ι ℂ} {m : ℕ} {f f' : J → (ι → ℂ) → ℂ}

theorem exists_isCompact (hτ : τ ∈ upperHalfSpace ι) :
    ∃ K : Set (ι → ℂ), IsCompact K ∧ ∀ a : Torus τ, ∃ z ∈ K, (z : Torus τ) = a := by
  classical
  let L : (ι ⊕ ι → ℝ) → ι → ℂ := fun y i => y (.inl i) - ∑ j, τ i j * y (.inr j)
  refine ⟨L '' Set.Icc 0 1, isCompact_Icc.image (by fun_prop), QuotientAddGroup.mk_surjective.forall.2 fun z => ?_⟩
  obtain ⟨b, hb⟩ := mulVec_surjective_iff_isUnit.2 hτ.2.isUnit fun i => -(z i).im
  obtain ⟨y, rfl⟩ : ∃ y, L y = z := by
    refine ⟨Sum.elim (fun i => (z i).re + ∑ j, (τ i j).re * b j) b, funext fun i => Complex.ext ?_ ?_⟩
    · simp [L]
    · simpa [L, mulVec, dotProduct, neg_eq_iff_eq_neg] using congrFun hb i
  refine ⟨_, ⟨fun i => Int.fract (y i), ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, rfl⟩,
    QuotientAddGroup.eq.2 ⟨fun i => ⌊y i⌋, funext fun i => ?_⟩⟩
  simp only [periodVector, AddMonoidHom.mk'_apply, Pi.sub_apply, mulVec, dotProduct, Int.fract, Pi.add_apply,
    Pi.neg_apply, L, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, Complex.ofReal_intCast]
  ring

theorem analyticAt_theta {s : (ι → ℂ) → ℂ} (hs : IsThetaFunction τ m s) (z : ι → ℂ) : AnalyticAt ℂ s z :=
  osgood isOpen_univ hs.differentiable.differentiableOn z trivial

theorem exists_factor (hf : IsThetaEmbedding τ m f) {z z' : ι → ℂ} (h : (z : Torus τ) = z') :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ j, f j z' = κ * f j z := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.eq.1 h
  obtain rfl : z' = z + periodVector τ y := by rw [hy]; abel
  exact ⟨_, Complex.exp_ne_zero _, fun j => (hf.isThetaFunction j).automorphy z y⟩

theorem exists_retraction {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {R : E → E'} {z₀ : E}
    (hR : AnalyticAt ℂ R z₀) (hi : ∀ v, fderiv ℂ R z₀ v = 0 → v = 0) :
    ∃ r : E' → E, AnalyticAt ℂ r (R z₀) ∧ ∀ᶠ z in 𝓝 z₀, r (R z) = z := by
  obtain ⟨l, hl⟩ := (fderiv ℂ R z₀).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 hi)
  let L := LinearMap.toContinuousLinearMap l
  have hc : ContDiffAt ℂ ⊤ (L ∘ R) z₀ := ((L.analyticAt _).comp hR).contDiffAt
  have hd : HasFDerivAt (L ∘ R) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) z₀ :=
    (L.hasFDerivAt.comp z₀ hR.differentiableAt.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hl v)
  exact ⟨hc.localInverse hd (by simp) ∘ L,
    (hc.to_localInverse hd (by simp)).analyticAt.comp_of_eq (L.analyticAt _) rfl,
    (hc.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse⟩

theorem exists_retraction_theta [Fintype J] (hf : IsThetaEmbedding τ m f) {z₀ : ι → ℂ} {j₀ : J}
    (h₀ : f j₀ z₀ ≠ 0) : ∃ r : (J → ℂ) → ι → ℂ, AnalyticAt ℂ r (fun j => f j z₀ / f j₀ z₀) ∧
      ∀ᶠ z in 𝓝 z₀, (r fun j => f j z / f j₀ z) = z := by
  have ha (j) := analyticAt_theta (hf.isThetaFunction j) z₀
  have hq (j) : AnalyticAt ℂ (fun z => f j z / f j₀ z) z₀ := (ha j).div (ha j₀) h₀
  refine exists_retraction (R := fun z j => f j z / f j₀ z) (AnalyticAt.pi hq) fun v hv =>
    hf.immersive z₀ v (fderiv ℂ (f j₀) z₀ v / f j₀ z₀) fun j => ?_
  rw [fderiv_pi fun j => (hq j).differentiableAt] at hv
  have hj : fderiv ℂ (fun z => f j z / f j₀ z) z₀ v = 0 := congrFun hv j
  have he : f j =ᶠ[𝓝 z₀] fun z => f j z / f j₀ z * f j₀ z :=
    ((ha j₀).continuousAt.eventually_ne h₀).mono fun z hz => (div_mul_cancel₀ _ hz).symm
  rw [he.fderiv_eq, fderiv_fun_mul (hq j).differentiableAt (ha j₀).differentiableAt]
  simp [hj]
  ring

variable {F F' : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] [Field F'] [Algebra ℂ F']
  [IsFunctionField ℂ F'] {φ : Place ℂ F → Torus τ} {v : Place ℂ F} {l : ℂ → ι → ℂ} {g : J → F}

def near (v : Place ℂ F) : ℂ → Place ℂ F := (surface F).loc v

@[simp] theorem near_zero (v : Place ℂ F) : near v 0 = v := pt_eq_zero v ▸ (surface F).loc_pt v

theorem map_near (v : Place ℂ F) : map (near v) (𝓝 0) = 𝓝 v := pt_eq_zero v ▸ (surface F).map_loc_nhds v

theorem tendsto_near (v : Place ℂ F) : Tendsto (near v) (𝓝 0) (𝓝 v) := (map_near v).le

theorem tendsto_near_cofinite (v : Place ℂ F) : Tendsto (near v) (𝓝[≠] 0) cofinite :=
  pt_eq_zero v ▸ ((surface F).map_loc_nhdsNE v).le.trans ((surface F).nhdsNE_le_cofinite v)

theorem analyticAt_eval {a : F} (ha : a ∈ v.ring) : AnalyticAt ℂ (fun z => (near v z).eval a) 0 := by
  have := holAt_eval ha
  rwa [Surf.HolAt, Surf.chartCoeff_type_zero_zero, pt_eq_zero] at this

theorem order_eval {a : F} (ha : a ≠ 0) (v : Place ℂ F) :
    meromorphicOrderAt (fun z => (near v z).eval a) 0 = v.ord a := by
  have := (isDiv_eval ha).2 v
  rwa [Surf.ord, Surf.chartCoeff_type_zero_zero, pt_eq_zero] at this

theorem mem_of_eventuallyEq {a : F} {b : ℂ → ℂ} (hb : AnalyticAt ℂ b 0)
    (h : (fun z => (near v z).eval a) =ᶠ[𝓝[≠] 0] b) : a ∈ v.ring ∧ v.eval a = b 0 := by
  have ha : a ∈ v.ring := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact zero_mem _
    have := hb.meromorphicOrderAt_nonneg
    rw [← meromorphicOrderAt_congr h, order_eval ha] at this
    exact v.ord_nonneg_iff.1 (mod_cast this)
  exact ⟨ha, by simpa using tendsto_nhds_unique_of_eventuallyEq
                  (analyticAt_eval ha).continuousAt.continuousWithinAt hb.continuousAt.continuousWithinAt h⟩

structure IsLift (φ : Place ℂ F → Torus τ) (v : Place ℂ F) (l : ℂ → ι → ℂ) : Prop where
  analyticAt : AnalyticAt ℂ l 0
  eventually : ∀ᶠ z in 𝓝 0, (l z : Torus τ) = φ (near v z)

theorem IsLift.apply_zero (h : IsLift φ v l) : (l 0 : Torus τ) = φ v := by
  simpa using h.eventually.self_of_nhds

theorem IsLift.sub (h : IsLift φ v l) (a : ι → ℂ) :
    IsLift (fun w => φ w - (a : Torus τ)) v fun z => l z - a :=
  ⟨h.1.sub analyticAt_const, h.2.mono fun z hz => by simp [hz]⟩

def HasCoordinates (f : J → (ι → ℂ) → ℂ) (φ : Place ℂ F → Torus τ) (g : J → F) : Prop :=
  ∀ v (z : ι → ℂ), (z : Torus τ) = φ v → ∃ a : F, ∀ j, a * g j ∈ v.ring ∧ v.eval (a * g j) = f j z

theorem exists_hasCoordinates [Fintype J] (hf : IsThetaEmbedding τ m f) (hφ : ∀ v, ∃ l, IsLift φ v l) :
    ∃ g, HasCoordinates f φ g := by
  choose l hl using hφ
  obtain ⟨v₀⟩ : Nonempty (Place ℂ F) := inferInstance
  obtain ⟨j₀, h₀⟩ := hf.free (l v₀ 0)
  have ha (j v) : AnalyticAt ℂ (fun z => f j (l v z)) 0 := (analyticAt_theta (hf.isThetaFunction j) _).comp (hl v).1
  have he (j v) : (fun z => f j (l v z) / f j₀ (l v z)) =ᶠ[𝓝[≠] 0]
      fun z => f j (l (near v z) 0) / f j₀ (l (near v z) 0) := by
    filter_upwards [nhdsWithin_le_nhds (hl v).2] with z hz
    obtain ⟨κ, hκ, H⟩ := exists_factor hf (Eq.trans hz (hl _).apply_zero.symm)
    rw [H, H, mul_div_mul_left _ _ hκ]
  have hex (j : J) : ∃ a : F, ∀ v, ∀ᶠ z in 𝓝[≠] 0, (near v z).eval a = f j (l v z) / f j₀ (l v z) := by
    obtain ⟨a, H⟩ := exists_eval_eq (a := fun v : Place ℂ F => f j (l v 0) / f j₀ (l v 0)) fun v => by
      rw [Surf.IsMeromorphicTensorAt, Surf.chartCoeff_type_zero_zero, pt_eq_zero]
      exact ((ha j v).meromorphicAt.div (ha j₀ v).meromorphicAt).congr (he j v)
    exact ⟨a, fun v => EventuallyEq.trans ((tendsto_near_cofinite v).eventually H) (he j v).symm⟩
  choose g hg using hex
  have one (v : Place ℂ F) : v.eval (1 : F) = 1 := by simpa only [map_one] using eval_algebraMap v 1
  have g₀ : g j₀ = 1 := by
    refine eq_of_frequently_eval_eq ((tendsto_near_cofinite v₀).frequently (Eventually.frequently ?_))
    filter_upwards [hg j₀ v₀, nhdsWithin_le_nhds ((ha j₀ v₀).continuousAt.eventually_ne h₀)] with z hz hz'
    rw [hz, one, div_self hz']
  refine ⟨g, fun v z hz => ?_⟩
  obtain ⟨j₁, h₁⟩ := hf.free (l v 0)
  obtain ⟨κ, -, hκ⟩ := exists_factor hf ((hl v).apply_zero.trans hz.symm)
  refine ⟨f j₁ z • (g j₁)⁻¹, fun j => ?_⟩
  rw [show f j z = f j₁ z * (f j (l v 0) / f j₁ (l v 0)) by rw [hκ, hκ]; field_simp]
  refine mem_of_eventuallyEq (b := fun t => f j₁ z * (f j (l v t) / f j₁ (l v t)))
    (analyticAt_const.mul ((ha j v).div (ha j₁ v) h₁)) ?_
  filter_upwards [hg j v, hg j₀ v, hg j₁ v, (tendsto_near_cofinite v).eventually
    ((eventually_cofinite_mem ℂ (g j₁)⁻¹).and (eventually_cofinite_mem ℂ (g j)))] with t e e₀ e₁ hm
  have : f j₀ (l v t) ≠ 0 := fun H => by simp [g₀, one, H] at e₀
  rw [smul_mul_assoc, eval_smul, eval_mul hm.1 hm.2, eval_inv, e, e₁, inv_mul_eq_div, div_div_div_cancel_right₀ this]

namespace HasCoordinates
variable (h : HasCoordinates f φ g) {z : ι → ℂ} {j₀ : J}
include h

theorem div_mem (hz : (z : Torus τ) = φ v) (h₀ : f j₀ z ≠ 0) : g j₀ ≠ 0 ∧ ∀ j, g j / g j₀ ∈ v.ring := by
  obtain ⟨a, ha⟩ := h v z hz
  obtain ⟨h₁, h₂⟩ := eval_ne_zero_iff.1 ((ha j₀).2.trans_ne h₀)
  refine ⟨right_ne_zero_of_mul h₁, fun j => ?_⟩
  rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul h₁), div_eq_mul_inv]
  exact mul_mem (ha j).1 (v.ord_nonneg_iff.1 (by rw [Place.ord_inv, h₂, neg_zero]))

theorem eventually_eq (hz : (z : Torus τ) = φ v) (h₀ : f j₀ z ≠ 0) (j : J) : ∀ᶠ t in 𝓝 0,
    ∀ y : ι → ℂ, (y : Torus τ) = φ (near v t) → f j y = (near v t).eval (g j / g j₀) * f j₀ y := by
  obtain ⟨h₁, h₂⟩ := h.div_mem hz h₀
  filter_upwards [(tendsto_near v).eventually (eventually_mem_ring (h₂ j))] with t ht y hy
  obtain ⟨a, ha⟩ := h _ y hy
  rw [← (ha j).2, ← (ha j₀).2, ← eval_mul ht (ha j₀).1]
  congr 1
  field_simp

theorem exists_isLift [Fintype J] (hτ : τ ∈ upperHalfSpace ι) (hf : IsThetaEmbedding τ m f) (v : Place ℂ F) :
    ∃ l, IsLift φ v l := by
  obtain ⟨z₀, hz₀⟩ := QuotientAddGroup.mk_surjective (φ v)
  obtain ⟨j₀, h₀⟩ := hf.free z₀
  obtain ⟨r, hr, hr'⟩ := exists_retraction_theta hf h₀
  obtain ⟨K, hK, hK'⟩ := exists_isCompact hτ
  have hc (j) := (hf.isThetaFunction j).differentiable.continuous
  let G (t : ℂ) (j : J) := (near v t).eval (g j / g j₀)
  have hG (j) : AnalyticAt ℂ (G · j) 0 := analyticAt_eval ((h.div_mem hz₀ h₀).2 j)
  have he := eventually_all.2 (h.eventually_eq hz₀ h₀)
  have G₀ : G 0 = fun j => f j z₀ / f j₀ z₀ :=
    funext fun j => (eq_div_iff h₀).2 (he.self_of_nhds j z₀ (by simpa using hz₀)).symm
  refine ⟨r ∘ G, hr.comp_of_eq (AnalyticAt.pi hG) G₀, ?_⟩
  have hU := (QuotientAddGroup.isOpenMap_coe (N := (periodVector τ).range)).image_mem_nhds
    (hr'.and ((hc j₀).continuousAt.eventually_ne h₀))
  have key : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ z ∈ K, (∀ j, f j z = G t j * f j₀ z) →
      ∃ y, ((r fun j => f j y / f j₀ y) = y ∧ f j₀ y ≠ 0) ∧ (y : Torus τ) = z := by
    refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
    by_cases H : ∀ j, f j z = G 0 j * f j₀ z
    · rw [← hf.injective z z₀ (f j₀ z / f j₀ z₀) fun j => by rw [H j, G₀]; ring] at hU
      exact (((QuotientAddGroup.continuous_mk.comp continuous_snd).tendsto ((0 : ℂ), z)).eventually_mem hU).mono
        fun _ hx _ => hx
    · obtain ⟨j, hj⟩ := not_forall.1 H
      have : ContinuousAt (fun x : ℂ × (ι → ℂ) => f j x.2 - G x.1 j * f j₀ x.2) (0, z) :=
        (hc j).continuousAt.snd'.sub ((hG j).continuousAt.fst'.mul (hc j₀).continuousAt.snd')
      exact (this.eventually_ne (sub_ne_zero.2 hj)).mono fun x hx H => (hx (sub_eq_zero.2 (H j))).elim
  filter_upwards [key, he] with t ht ht'
  obtain ⟨z, hz, hz'⟩ := hK' (φ (near v t))
  obtain ⟨y, ⟨h₁, h₂⟩, h₃⟩ := ht z hz fun j => ht' j z hz'
  have : G t = fun j => f j y / f j₀ y := funext fun j => (eq_div_iff h₂).2 (ht' j y (h₃.trans hz')).symm
  rw [Function.comp_apply, this, h₁, h₃, hz']

open Classical in
theorem order_eq (hf : IsThetaEmbedding τ m f) (hl : IsLift φ v l) (h₀ : f j₀ (l 0) ≠ 0) (j : J) :
    analyticOrderAt (fun t => f j (l t)) 0 =
      if g j / g j₀ = 0 then ⊤ else ((v.ord (g j / g j₀)).toNat : ℕ∞) := by
  have ha := analyticAt_eval ((h.div_mem hl.apply_zero h₀).2 j)
  have hb : AnalyticAt ℂ (fun z => f j₀ (l z)) 0 := (analyticAt_theta (hf.isThetaFunction j₀) _).comp hl.1
  have : (fun t => f j (l t)) =ᶠ[𝓝 0] (fun t => (near v t).eval (g j / g j₀)) * fun t => f j₀ (l t) := by
    filter_upwards [h.eventually_eq hl.apply_zero h₀ j, hl.2] with t h₁ h₂ using h₁ _ h₂
  rw [analyticOrderAt_congr this, analyticOrderAt_mul ha hb, hb.analyticOrderAt_eq_zero.2 h₀, add_zero]
  split_ifs with H
  · exact analyticOrderAt_eq_top.2 (.of_forall fun t => by
      simpa only [H, map_zero] using eval_algebraMap (near v t) 0)
  · have := order_eval H v
    rw [ha.meromorphicOrderAt_eq] at this
    cases hn : analyticOrderAt (fun t => (near v t).eval (g j / g j₀)) 0 with
    | top => simp [hn] at this
    | coe n =>
      rw [hn, ENat.map_natCast] at this
      simp [← WithTop.coe_injective this]

end HasCoordinates

variable {σ : ℂ ≃+* ℂ} {ε : F ≃+* F'} (hε : IsSemilinear σ ε) {Φ : Torus τ ≃+ Torus τ'}
  {φ' : Place ℂ F' → Torus τ'} (hf : IsThetaEmbedding τ m f)
  (hΦ : ∀ z z' : ι → ℂ, Φ z = z' → ∃ κ : ℂ, ∀ j, σ (f j z) = κ * f' j z')
  (hφ' : ∀ v, φ' (hε.points v) = Φ (φ v))
include hf hΦ hφ'

theorem HasCoordinates.conj (h : HasCoordinates f φ g) : HasCoordinates f' φ' fun j => ε (g j) := by
  refine hε.points.surjective.forall.2 fun v z' hz' => ?_
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (φ v)
  obtain ⟨a, ha⟩ := h v z hz
  obtain ⟨κ, hκ⟩ := hΦ z z' (by rw [hz, hz', hφ'])
  obtain ⟨j₀, h₀⟩ := hf.free z
  have κ0 : κ ≠ 0 := fun H => h₀ (by simpa [H] using hκ j₀)
  refine ⟨κ⁻¹ • ε a, fun j => ?_⟩
  rw [smul_mul_assoc, ← map_mul, eval_smul, hε.eval_points (ha j).1, (ha j).2, hκ, Algebra.smul_def]
  exact ⟨mul_mem (Place.algebraMap_mem _ _) ((hε.mem_points _ _).2 (ha j).1), inv_mul_cancel_left₀ κ0 _⟩

theorem order_conj [Fintype J] (hf' : IsThetaEmbedding τ' m f') (hφ : ∀ v, ∃ l, IsLift φ v l)
    {l' : ℂ → ι → ℂ} (hl : IsLift φ v l) (hl' : IsLift φ' (hε.points v) l') (j : J) :
    analyticOrderAt (fun t => f' j (l' t)) 0 = analyticOrderAt (fun t => f j (l t)) 0 := by
  obtain ⟨g, h⟩ := exists_hasCoordinates hf hφ
  obtain ⟨j₀, h₀⟩ := hf.free (l 0)
  obtain ⟨κ, hκ⟩ := hΦ (l 0) (l' 0) (by rw [hl.apply_zero, hl'.apply_zero, hφ'])
  have h₁ : f' j₀ (l' 0) ≠ 0 := fun H => h₀ (by simpa [H] using hκ j₀)
  rw [h.order_eq hf hl h₀, (h.conj hε hf hΦ hφ').order_eq hf' hl' h₁, ← map_div₀, hε.ord_points]
  classical
  exact if_congr (map_eq_zero_iff _ ε.injective) rfl rfl

end MainClauses.AnabelianReciprocity.Forms.Prym.TorusMaps
