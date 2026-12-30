import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Gaussian

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
open Filter Topology Siegel Siegel.Theta Complex ComplexConjugate Metric

variable {m : Type} [Fintype m] {f : (m ⊕ m → ℝ) → ℂ} {n : m ⊕ m → ℂ}

namespace Coherent

@[fun_prop] theorem differentiable_e : Differentiable ℂ e := by unfold e; fun_prop

@[fun_prop] theorem continuous_pairing {X : Type*} [TopologicalSpace X] {x y : X → m ⊕ m → ℝ} (hx : Continuous x)
    (hy : Continuous y) : Continuous fun t => pairing (x t) (y t) := by unfold pairing; fun_prop

theorem pairing_smul_smul (s t : ℝ) (x y : m ⊕ m → ℝ) : pairing (s • x) (t • y) = s * t * pairing x y := by
  simp only [pairing, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

def area (n : m ⊕ m → ℂ) : ℝ := pairing (fun i => (n i).re) fun i => (n i).im

theorem pairing_line (n : m ⊕ m → ℂ) (s t : ℂ) :
    pairing (line n s) (line n t) = area n * (s.re * t.im - s.im * t.re) := by
  simp only [area, pairing, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by simp [line]; ring

end Coherent
open Coherent

@[simp] theorem weylReal_zero (f : (m ⊕ m → ℝ) → ℂ) : weylReal 0 f = f := by ext; simp [weylReal, pairing]

@[simp] theorem weylReal_apply_zero (a : m ⊕ m → ℝ) : weylReal a f 0 = f a := by simp [weylReal, pairing]

theorem weylReal_norm (a x : m ⊕ m → ℝ) : ‖weylReal a f x‖ = ‖f (x + a)‖ := by
  rw [weylReal, norm_mul, norm_e_ofReal, one_mul]

theorem weylReal_weylReal (a b x : m ⊕ m → ℝ) :
    weylReal a (weylReal b f) x = e (-pairing a b / 2 : ℝ) * weylReal (a + b) f x := by
  classical
  simp only [weylReal, ← mul_assoc, ← e_add, pairing_add_left, pairing_add_right, add_assoc x]
  congr 2; push_cast; ring

theorem weylReal_apply_add (a s x : m ⊕ m → ℝ) :
    weylReal a f (x + s) = e (pairing x s / 2 : ℝ) * (e (-pairing s a / 2 : ℝ) * weylReal (s + a) f x) := by
  rw [← weylReal_weylReal, weylReal.eq_1 s, ← mul_assoc, ← e_add]
  simp [neg_div]

theorem weylReal_apply_neg (he : ∀ x, f (-x) = f x) (a x : m ⊕ m → ℝ) : weylReal a f (-x) = weylReal (-a) f x := by
  rw [weylReal, weylReal, ← he]
  simp [pairing, add_comm]

theorem HasLevel.of_dvd {N M : ℕ} (h : HasLevel N f) (hM : N ∣ M) : HasLevel M f := fun k => by
  obtain ⟨c, rfl⟩ := hM
  simpa [mul_assoc] using h fun i => c * k i

namespace Coherent

def HasHolomorphicRatios (n : m ⊕ m → ℂ) (f : (m ⊕ m → ℝ) → ℂ) : Prop :=
  ∀ a b, f b ≠ 0 → DifferentiableAt ℂ (fun t => weylReal a f (line n t) / weylReal b f (line n t)) 0

theorem differentiableAt_of_add {g : ℂ → ℂ} {s : ℂ} (h : DifferentiableAt ℂ (fun t => g (t + s)) 0) :
    DifferentiableAt ℂ g s := by simpa using differentiableAt_comp_add_const.1 h

theorem HasHolomorphicRatios.differentiableAt (h : HasHolomorphicRatios n f) (a) {b s}
    (hb : weylReal b f (line n s) ≠ 0) :
    DifferentiableAt ℂ (fun t => weylReal a f (line n t) / weylReal b f (line n t)) s := by
  refine differentiableAt_of_add ?_
  simp only [map_add, weylReal_apply_add, mul_div_mul_left _ _ (e_ne_zero _)]
  simp only [mul_div_mul_comm]
  exact (h _ _ (right_ne_zero_of_mul hb)).const_mul _

theorem hasDerivAt_sub_of_family {R : ℂ → ℂ → ℂ} (h : ∀ᶠ t in 𝓝 0, (∀ s, DifferentiableAt ℂ (R s) t) ∧
    Tendsto R.uncurry (𝓝 (0, t)) (𝓝 1)) : HasDerivAt (fun s => R s (-s / 2) - R s 0) 0 0 := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.eventually_iff.1 h
  refine hasDerivAt_iff_isLittleO.2 (.of_bound fun ε hε => ?_)
  filter_upwards [(isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually
    (P := fun s t => dist (R s t) 1 ≤ ε * r) fun t ht => (h ht).2 (closedBall_mem_nhds _ (by positivity)),
    ball_mem_nhds 0 (show 0 < r * 2 by positivity)] with s hs hs'
  have := dist_le_div_mul_dist_of_mapsTo_ball (f := R s) (z := -s / 2)
    (fun t ht => ((h (ball_subset_closedBall ht)).1 s).differentiableWithinAt)
    (fun t ht => mem_closedBall.2 <| (dist_triangle_right _ _ 1).trans
      (add_le_add (hs t (ball_subset_closedBall ht)) (hs 0 (mem_closedBall_self hr.le))))
    (by simpa [div_lt_iff₀] using hs')
  simpa [dist_eq_norm] using this.trans_eq (show _ = ε * ‖s‖ by simp; field_simp; ring)

theorem HasHolomorphicRatios.annihilates (h : HasHolomorphicRatios n f) (hc : Continuous f)
    (he : ∀ x, f (-x) = f x) (h0 : f ≠ 0) : Annihilates n f := by
  obtain ⟨b, hb : f b ≠ 0⟩ := Function.ne_iff.1 h0
  let k (t : ℂ) := weylReal b f (line n t)
  have hk : Continuous k := by unfold k weylReal; fun_prop
  have hk0 : ∀ᶠ t in 𝓝 0, k t ≠ 0 := hk.continuousAt.eventually_ne (by simpa [k])
  suffices DifferentiableAt ℂ k 0 from fun a => ((h a b hb).mul this).congr_of_eventuallyEq <|
    hk0.mono fun t ht => (div_mul_cancel₀ _ ht).symm
  have h₁ := hasDerivAt_sub_of_family (R := fun s t => weylReal (line n s) (weylReal b f) (line n t) / k t) <|
    hk0.mono fun t ht => ⟨fun s => by
      simp only [weylReal_weylReal, mul_div_assoc]
      exact (h.differentiableAt _ ht).const_mul _, by
      rw [← div_self ht]
      exact .div (Continuous.tendsto' (by unfold weylReal; fun_prop) _ _ (by simp [k]))
        ((hk.comp continuous_snd).tendsto _) ht⟩
  have h₂ := (h.differentiableAt (-b) (b := b) (s := -0 / 2) (by simpa)).comp 0
    (f := fun s : ℂ => -s / 2) (by fun_prop)
  refine ((h₂.sub h₁.differentiableAt).mul_const (f b)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  have : weylReal (line n s) (weylReal b f) (line n (-s / 2)) = weylReal (-b) f (line n (-s / 2)) := by
    have : pairing (line n (-s / 2)) (line n s) = 0 := by
      rw [pairing_line]; exact mul_eq_zero_of_right _ (by simp; ring)
    rw [← weylReal_apply_neg he, weylReal, this, ← map_add, ← map_neg, show -s / 2 + s = -(-s / 2) by ring]
    simp
  simp [this, k, hb]

def trivialisation (n : m ⊕ m → ℂ) (t : ℂ) : ℂ := e (I * area n / 4 * normSq t)

theorem differentiable_of_annihilates (h : Annihilates n f) (a : m ⊕ m → ℝ) :
    Differentiable ℂ fun t => trivialisation n t * weylReal a f (line n t) := fun s => by
  have h₁ : HasDerivAt (fun t => (normSq t : ℂ)) 0 0 := by
    refine hasDerivAt_iff_isLittleO.2 (.of_norm_left ?_)
    simpa [normSq_eq_norm_sq] using Asymptotics.isLittleO_norm_pow_id (E' := ℂ) one_lt_two
  have h₂ := (differentiable_e _).comp 0 ((h₁.differentiableAt.add
    (g := fun t => 2 * conj s * t + normSq s) (by fun_prop)).const_mul (I * area n / 4))
  refine differentiableAt_of_add <| (h₂.mul ((h (line n s + a)).const_mul
    (e (-pairing (line n s) a / 2 : ℝ)))).congr_of_eventuallyEq (.of_forall fun t => ?_)
  dsimp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]
  rw [map_add, weylReal_apply_add, ← mul_assoc, trivialisation, ← e_add, pairing_line]
  congr 2
  apply Complex.ext <;> simp [normSq_apply, -mul_eq_mul_left_iff] <;> ring

theorem eq_zero_of_area_nonneg (h : Annihilates n f) (hb : Nil.Bounded f) (h0 : f ≠ 0)
    (hu : TendstoUniformly (fun x a => weylReal a f x) f (𝓝 0)) (hn : 0 ≤ area n) : n = 0 := by
  classical
  obtain ⟨C, hC⟩ := hb
  obtain ⟨a, ha : f a ≠ 0⟩ := Function.ne_iff.1 h0
  have h₁ (t) : ‖trivialisation n t‖ ≤ 1 := by
    have := normSq_nonneg t
    simp [trivialisation, norm_e]; positivity
  have h₂ (a t) : trivialisation n t * weylReal a f (line n t) = f a :=
    ((differentiable_of_annihilates h a).apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨1 * C,
      Set.forall_mem_range.2 fun t => norm_mul_le_of_le (h₁ t) ((weylReal_norm ..).trans_le (hC _))⟩) t 0).trans
      (by simp [trivialisation])
  have h₃ : ∀ᶠ x in 𝓝 0, ∀ t, pairing (line n t) x ≠ 1 / 2 := by
    filter_upwards [Metric.tendstoUniformly_iff.1 hu _ (norm_pos_iff.2 ha)] with x hx t ht
    simp only [dist_eq_norm] at hx
    have hc : weylReal a (weylReal · f x) (line n t) =
        -(e (-pairing x a / 2 : ℝ) * weylReal (x + a) f (line n t)) := by
      have : e (1 / 2) = -1 := by rw [e, ← exp_pi_mul_I]; congr 1; ring
      rw [← neg_one_mul (_ * _), ← this]
      simp only [weylReal, ← mul_assoc, ← e_add, pairing_add_right, pairing_swap x (line n t), ht, add_left_comm x]
      congr 2; push_cast; ring
    have hs : 2 * f a = trivialisation n t * weylReal a (fun b => f b - weylReal b f x) (line n t) +
        (f a - weylReal a f x) := by
      have h₄ := h₂ a t
      have h₅ := h₂ (x + a) t
      simp only [weylReal] at h₄ h₅ hc ⊢
      linear_combination trivialisation n t * hc - h₄ - e (-pairing x a / 2 : ℝ) * h₅
    have := (congrArg norm hs).trans_le (norm_add_le_of_le (norm_mul_le_of_le (h₁ t)
      ((weylReal_norm ..).trans_le (hx _).le)) le_rfl)
    rw [norm_mul, norm_ofNat] at this
    linarith [hx a]
  have (t : ℂ) : line n t = 0 := pairing_injective fun x => Eq.trans (b := 0) (by
    by_contra hx
    obtain ⟨s, hs, hs0 : s ≠ 0⟩ := (((((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0
      (zero_smul ℝ x)).mono_left nhdsWithin_le_nhds).eventually h₃).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    refine hs ((2 * s * pairing (line n t) x)⁻¹ • t) ?_
    rw [map_smul]
    exact (pairing_smul_smul _ s _ x).trans (by field_simp)) (by simp [pairing])
  exact funext fun i => Complex.ext (by simpa [line] using congrFun (this 1) i)
    (by simpa [line] using congrFun (this I) i)

theorem surjective_of_finrank_le {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] (L : V →ₗ[k] W) (h : ∀ v, L v = 0 → v = 0)
    (hd : Module.finrank k W ≤ Module.finrank k V) : Function.Surjective L :=
  LinearMap.range_eq_top.1 <| Submodule.eq_of_le_of_finrank_le le_top <| by
    rwa [finrank_top, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero L).2 h)]

section definite
variable {K : Submodule ℂ (m ⊕ m → ℂ)} (hK : Fintype.card m ≤ Module.finrank ℂ K)
  (h : ∀ n ∈ K, 0 ≤ area n → n = 0)
include hK h

theorem exists_line_eq (x : m ⊕ m → ℝ) : ∃ n ∈ K, line n 1 = x := by
  obtain ⟨n, rfl⟩ := surjective_of_finrank_le (reLm.compLeft (m ⊕ m) ∘ₗ K.subtype.restrictScalars ℝ)
    (fun n hn => Subtype.ext <| h n n.2 <| by
      have (i : m ⊕ m) : (n.1 i).re = 0 := congrFun hn i
      simp [area, pairing, this])
    (by rw [← Module.finrank_mul_finrank ℝ ℂ K]; simp; omega) x
  exact ⟨n, n.2, by ext; simp [line]⟩

theorem exists_graph : ∃ τ : Matrix m m ℂ, ∀ u, Sum.elim (τ.mulVec u) u ∈ K := by
  classical
  obtain ⟨L, hL⟩ := LinearMap.exists_rightInverse_of_surjective _ <| LinearMap.range_eq_top.2 <|
    surjective_of_finrank_le (LinearMap.funLeft ℂ ℂ Sum.inr ∘ₗ K.subtype)
    (fun n hn => Subtype.ext <| h n n.2 <| by
      have (i : m) : n.1 (.inr i) = 0 := congrFun hn i
      simp [area, pairing, this]) (by simpa)
  refine ⟨(LinearMap.funLeft ℂ ℂ Sum.inl ∘ₗ K.subtype ∘ₗ L).toMatrix', fun u => ?_⟩
  convert (L u).2 using 1
  ext (i | i)
  · simp
  · exact (congrFun (LinearMap.congr_fun hL u) i).symm

end definite

theorem exists_hasLevel {Y : Type} {f : Y → (m ⊕ m → ℝ) → ℂ} {o : Y} (hc : ∀ y, Continuous (f y))
    (hb : ∀ y, Nil.Bounded (f y)) (he : ∀ x, f o (-x) = f o x)
    (hl : ∃ c > 0, ∃ s : Finset Y, ∀ x, ∃ y ∈ s, c ≤ ‖f y x‖)
    (hh : ∀ x, ∃ n, line n 1 = x ∧ ∀ y, HasHolomorphicRatios n (f y))
    (hp : ∀ a b, ∃ N > (0 : ℕ), ∀ (k : m ⊕ m → ℤ) x,
      f a (x + fun i => (N : ℝ) * k i) * f b x = f a x * f b (x + fun i => (N : ℝ) * k i)) :
    ∃ N > 0, HasLevel N (f o) := by
  classical
  obtain ⟨c, hc0, s, hl⟩ := hl
  choose y hys hy using hl
  choose N hN hp using hp
  choose C hC using hb
  obtain ⟨D, hD⟩ := (s.image C).exists_le
  have hy0 (x) : f (y x) x ≠ 0 := norm_pos_iff.1 (hc0.trans_le (hy x))
  obtain ⟨M, hM, hd⟩ : ∃ M > 0, ∀ q ∈ insert o s ×ˢ s, N q.1 q.2 ∣ M :=
    ⟨∏ q ∈ insert o s ×ˢ s, N q.1 q.2, Finset.prod_pos fun _ _ => hN _ _, fun _ => Finset.dvd_prod_of_mem _⟩
  refine ⟨M + M, by positivity, fun k => ?_⟩
  let v (i) : ℝ := M * k i
  let χ (x) := weylReal v (f (y x)) x / f (y x) x
  have h₁ (a) (ha : a ∈ insert o s) (x) : weylReal v (f a) x = χ x * f a x := by
    obtain ⟨d, hd⟩ := hd (a, y x) (Finset.mk_mem_product ha (hys x))
    have : f a (x + v) * f (y x) x = f a x * f (y x) (x + v) := by
      simpa [v, hd, mul_assoc] using hp a (y x) (fun i => d * k i) x
    rw [div_mul_eq_mul_div, eq_div_iff (hy0 x), weylReal, weylReal, mul_assoc, this]
    ring
  have h₂ (x) : ‖χ x‖ ≤ D / c := by
    have := (hC (y x) (x + v)).trans (hD _ (Finset.mem_image_of_mem _ (hys x)))
    rw [norm_div, weylReal_norm]
    exact div_le_div₀ ((norm_nonneg _).trans this) this hc0 (hy x)
  have h₃ (x) : χ x = χ 0 := by
    obtain ⟨n, rfl, hn⟩ := hh x
    rw [← (line n).map_zero]
    refine Differentiable.apply_eq_apply_of_bounded (f := fun t => χ (line n t)) (fun t => ?_)
      (isBounded_iff_forall_norm_le.2 ⟨_, Set.forall_mem_range.2 fun _ => h₂ _⟩) 1 0
    refine ((hn (y (line n t))).differentiableAt v (b := 0) (by simpa using hy0 _)).congr_of_eventuallyEq ?_
    filter_upwards [((hc (y (line n t))).comp (line n).continuous).continuousAt.eventually_ne (hy0 _)] with z hz
    rw [h₁ _ (Finset.mem_insert_of_mem (hys _)), weylReal_zero]
    exact (mul_div_cancel_right₀ _ hz).symm
  have h₄ : weylReal v (f o) = weylReal (-v) (f o) := funext fun x => by
    rw [← weylReal_apply_neg he, h₁ o (by simp), h₁ o (by simp), he, h₃, h₃ (-x)]
  ext x
  have := congrArg (weylReal v · x) h₄
  rw [show (fun i => ((M + M : ℕ) : ℝ) * k i) = v + v by ext; simp [v, add_mul]]
  simpa [weylReal_weylReal, show pairing v (-v) = 0 by simp [pairing, mul_comm]] using this

end Coherent
end MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
