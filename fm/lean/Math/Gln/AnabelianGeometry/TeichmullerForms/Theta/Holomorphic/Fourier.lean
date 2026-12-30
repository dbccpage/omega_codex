import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.WeylTranslates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
open Filter Topology Siegel Siegel.Theta Complex Matrix MeasureTheory Metric Coherent

variable {m : Type} [Fintype m]

namespace Fourier
open UnitAddTorus

variable {N : ℕ} {φ : (m → ℝ) → ℂ} {f : (m ⊕ m → ℝ) → ℂ} {τ : Matrix m m ℂ}

def frequency₄ (N : ℕ) (k : m → ℤ) (i : m) : ℝ := k i / N

def coeff (N : ℕ) (φ : (m → ℝ) → ℂ) (v : m → ℝ) : ℂ :=
  ∫ s in {s : m → ℝ | ∀ i, s i ∈ Set.Ioc 0 1}, e (-((N : ℝ) • s ⬝ᵥ v) : ℝ) * φ ((N : ℝ) • s)

theorem coeff_const_mul (c : ℂ) (v : m → ℝ) : coeff N (fun s => c * φ s) v = c * coeff N φ v := by
  simp only [coeff, mul_left_comm _ c, integral_const_mul]

theorem differentiable_setIntegral {F : (m → ℝ) → ℂ → ℂ} (hc : Continuous F.uncurry)
    (hd : ∀ s, Differentiable ℂ (F s)) {S K : Set (m → ℝ)} (hK : IsCompact K) (hS : S ⊆ K) :
    Differentiable ℂ fun t => ∫ s in S, F s t := fun z => by
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall z (1 + 1))).exists_bound_of_continuousOn hc.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t s => F s t) (F' := fun t s => deriv (F s) t)
    (bound := fun _ => C / 1) (closedBall_mem_nhds z one_pos)
    (.of_forall fun t => (hc.uncurry_right t).aestronglyMeasurable)
    (((hc.uncurry_right z).continuousOn.integrableOn_compact hK).mono_set hS)
    ((measurable_deriv_with_param hc).comp measurable_prodMk_right).aestronglyMeasurable ?_
    ((continuousOn_const.integrableOn_compact hK).mono_set hS)
    (.of_forall fun s t _ => (hd s t).hasDerivAt)).2.differentiableAt
  exact ae_restrict_of_ae_restrict_of_subset hS <| ae_restrict_of_forall_mem hK.measurableSet fun s hs t ht =>
    norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hd s).diffContOnCl fun w hw =>
      hC (s, w) ⟨hs, (dist_triangle w t z).trans (add_le_add hw.le ht)⟩

theorem differentiable_coeff (N : ℕ) {F : (m → ℝ) → ℂ → ℂ} (hc : Continuous F.uncurry)
    (hd : ∀ s, Differentiable ℂ (F s)) (v : m → ℝ) : Differentiable ℂ fun t => coeff N (F · t) v :=
  differentiable_setIntegral (K := Set.Icc 0 1) (by fun_prop) (fun _ => (hd _).const_mul _) isCompact_Icc
    fun _ h => ⟨fun i => (h i).1.le, fun i => (h i).2⟩

omit [Fintype m] in
theorem exists_torus (hc : Continuous φ) (hp : ∀ (j : m → ℤ) x, φ (x + fun i => (N : ℝ) * j i) = φ x) :
    ∃ F : C(UnitAddTorus m, ℂ), ∀ x : m → ℝ, F (fun i => x i) = φ ((N : ℝ) • x) := by
  let q : C(m → ℝ, UnitAddTorus m) := ⟨fun x i => x i, by fun_prop⟩
  have hq : IsQuotientMap q := (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  suffices H : Function.FactorsThrough (ContinuousMap.mk _ (hc.comp (continuous_const_smul (N : ℝ)))) q from
    ⟨hq.lift _ H, DFunLike.congr_fun (hq.lift_comp _ H)⟩
  intro x y hxy
  choose k hk using fun i => AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (congrFun hxy i))
  refine (hp k _).symm.trans (congrArg φ (funext fun i => ?_))
  simp [show (k i : ℝ) = -x i + y i by simpa using hk i, mul_add]

section series
variable [NeZero N]

theorem mFourier_eq (k : m → ℤ) (x : m → ℝ) : mFourier k (fun i => x i) = e ((N : ℝ) • x ⬝ᵥ frequency₄ N k : ℝ) := by
  have := NeZero.ne (N : ℂ)
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ← Complex.exp_sum, e, dotProduct, ofReal_sum,
    Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by simp [frequency₄]; field_simp)

theorem coeff_eq {F : UnitAddTorus m → ℂ} (h : ∀ x : m → ℝ, F (fun i => x i) = φ ((N : ℝ) • x)) (k : m → ℤ) :
    coeff N φ (frequency₄ N k) = mFourierCoeff F k := by
  have : frequency₄ N (-k) = -frequency₄ N k := funext fun _ => by simp [frequency₄, neg_div]
  simp only [mFourierCoeff_eq_integral _ _ fun _ => 0, zero_add, h, mFourier_eq (N := N), this, dotProduct_neg]
  rfl

variable (hc : Continuous φ) (hp : ∀ (j : m → ℤ) x, φ (x + fun i => (N : ℝ) * j i) = φ x)
include hc hp

theorem coeff_translate (w : m → ℝ) (k : m → ℤ) :
    coeff N (fun s => φ (w + s)) (frequency₄ N k) = e (w ⬝ᵥ frequency₄ N k : ℝ) * coeff N φ (frequency₄ N k) := by
  obtain ⟨F, hF⟩ := exists_torus hc hp
  obtain ⟨w, rfl⟩ : ∃ x, (N : ℝ) • x = w := ⟨_, smul_inv_smul₀ (NeZero.ne _) w⟩
  rw [coeff_eq hF, coeff_eq (F := fun t => F ((fun i => (w i : UnitAddCircle)) + t))
    fun x => (hF (w + x)).trans (by rw [smul_add]), ← mFourier_eq, mFourierCoeff, mFourierCoeff, ← integral_const_mul]
  generalize (fun i => (w i : UnitAddCircle)) = a
  refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_))
    (integral_add_left_eq_self (μ := .pi fun _ => AddCircle.haarAddCircle) _ a)
  have : mFourier (-k) (a + t) = mFourier (-k) a * mFourier (-k) t := by
    simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, Pi.add_apply, smul_add, AddCircle.toCircle_add,
      Circle.coe_mul, Finset.prod_mul_distrib]
  simp [this, ← mul_assoc, ← mFourier_add, mFourier_zero]

theorem hasSum_coeff (x : m → ℝ) (hs : Summable fun k => coeff N φ (frequency₄ N k) * e (x ⬝ᵥ frequency₄ N k : ℝ)) :
    HasSum (fun k => coeff N φ (frequency₄ N k) * e (x ⬝ᵥ frequency₄ N k : ℝ)) (φ x) := by
  obtain ⟨F, hF⟩ := exists_torus hc hp
  obtain ⟨x, rfl⟩ : ∃ w, (N : ℝ) • w = x := ⟨_, smul_inv_smul₀ (NeZero.ne _) x⟩
  simp only [← hF, coeff_eq hF, ← mFourier_eq]
  exact hasSum_mFourier_series_apply_of_summable
    (.of_norm (by simpa only [norm_mul, norm_e_ofReal, mul_one, coeff_eq hF] using hs.norm)) _

end series

def form (τ : Matrix m m ℂ) (x y : m → ℝ) : ℂ := (x ⬝ᵥ τ.map re *ᵥ y : ℝ) + (x ⬝ᵥ τ.map im *ᵥ y : ℝ) * I

def term (τ : Matrix m m ℂ) (v x y : m → ℝ) : ℂ := e (form τ (v - y) (v - y) / 2) * e (x ⬝ᵥ v - x ⬝ᵥ y / 2 : ℝ)

theorem weylReal_elim (a b x y : m → ℝ) : weylReal (Sum.elim a b) f (Sum.elim x y) =
    e ((a ⬝ᵥ y - x ⬝ᵥ b) / 2 : ℝ) * f (Sum.elim (x + a) (y + b)) := by
  simp [weylReal, pairing, dotProduct, Sum.elim_add_add, mul_comm]

theorem hasSum_term (hτ : IsPositive (τ.map im)) (x y : m → ℝ) :
    HasSum (fun j : m → ℤ => term τ (Int.cast ∘ j) x y) (realTheta τ (Sum.elim x y)) := by
  simp only [term, form, ← quadratic_eq]
  refine (Summable.hasSum_iff (.of_norm ?_)).2 (tsum_congr fun j => ?_)
  · simpa only [norm_mul, norm_e_quadratic, norm_e_ofReal, mul_one, sub_eq_add_neg _ y] using hτ.summable (-y)
  rw [e_add]
  congr 2
  · simp
  · simp only [dotProduct, Finset.sum_div, ← Finset.sum_sub_distrib, ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp; ring

def IsThetaSeries (τ : Matrix m m ℂ) (N : ℕ) (c : (m → ℤ) → ℂ) : Prop :=
  ∃ θ ∈ thetaSpan τ, ∀ x y, HasSum (fun k => c k * term τ (frequency₄ N k) x y) (θ (Sum.elim x y))

theorem isThetaSeries_character [NeZero N] (hτ : IsPositive (τ.map im)) (q : m → ℚ) :
    IsThetaSeries τ N fun k => e ((fun i => (q i : ℝ)) ⬝ᵥ frequency₄ N k : ℝ) := by
  classical
  set b : m → ℝ := fun i => q i
  let θ (r : m → ℝ) := e (b ⬝ᵥ r / 2 : ℝ) • weylReal (Sum.elim b (-r)) (realTheta τ)
  refine ⟨∑ r : m → Fin N, θ (frequency₄ N fun i => r i), sum_mem fun r _ => Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨Sum.elim q fun i => -((r i : ℕ) / N), congrArg (weylReal · _) ?_⟩, fun x y => ?_⟩
  · ext (i | i) <;> simp [b, frequency₄]
  have h₁ (r : m → ℝ) : HasSum (fun j : m → ℤ => e (b ⬝ᵥ (Int.cast ∘ j + r) : ℝ) * term τ (Int.cast ∘ j + r) x y)
      (θ r (Sum.elim x y)) := by
    simp only [θ, Pi.smul_apply, weylReal_elim]
    refine (((hasSum_term hτ _ _).mul_left _).mul_left _).congr_fun fun j => ?_
    simp only [term, ← e_add, show Int.cast ∘ j - (y + -r) = Int.cast ∘ j + r - y by abel, dotProduct_add,
      add_dotProduct, dotProduct_neg]
    congr 1; push_cast; ring
  let E : (m → Fin N) × (m → ℤ) ≃ (m → ℤ) := (Equiv.prodComm _ _).trans <|
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (.piCongrRight fun _ => (Int.divModEquiv N).symm)
  have h₂ (z : (m → Fin N) × (m → ℤ)) : frequency₄ N (E z) = Int.cast ∘ z.2 + frequency₄ N fun i => z.1 i :=
    funext fun i => by simp [E, frequency₄, add_div, NeZero.ne N]
  have h₃ {g : (m → Fin N) × (m → ℤ) → ℂ} {s : _ → ℂ} (h : ∀ r, HasSum (fun j => g (r, j)) (s r)) :
      HasSum g (∑ r, s r) := by
    have : Summable g := .of_norm <| (summable_prod_of_nonneg fun _ => norm_nonneg _).2
      ⟨fun r => (h r).summable.norm, .of_finite⟩
    exact this.hasSum_iff.2 ((this.hasSum.prod_fiberwise h).unique (hasSum_fintype s))
  rw [← E.hasSum_iff, Finset.sum_apply]
  exact h₃ fun r => by simpa only [Function.comp_apply, h₂] using h₁ _

theorem isThetaSeries_of_periodic [NeZero N] (hτ : IsPositive (τ.map im)) {M : ℕ} [NeZero M] {c : (m → ℤ) → ℂ}
    (hc : ∀ k j : m → ℤ, c (fun i => k i + M * j i) = c k) : IsThetaSeries τ N c := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d : (m → ZMod M) → ℂ, c = fun k => d fun i => k i :=
    ⟨fun r => c fun i => (r i).val, funext fun k => .trans
      (by simp only [ZMod.val_intCast, Int.emod_add_mul_ediv]) (hc _ fun i => k i / M)⟩
  clear hc
  induction (AddChar.complexBasis _).mem_span d using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨⟨θ, hθ, h⟩, θ', hθ', h'⟩ := And.intro h h'
    exact ⟨_, add_mem hθ hθ', fun x y => by simpa [add_mul] using (h x y).add (h' x y)⟩
  | smul a _ _ h =>
    obtain ⟨θ, hθ, h⟩ := h
    exact ⟨_, Submodule.smul_mem _ a hθ, fun x y => by simpa [mul_assoc] using (h x y).mul_left a⟩
  | mem _ h =>
    obtain ⟨ψ, rfl⟩ := h
    choose l _ hl using fun i => (isPrimitiveRoot_exp M (NeZero.ne M)).eq_pow_of_pow_eq_one
      (ξ := ψ (Pi.single i 1)) (by rw [← ψ.map_nsmul_eq_pow, ← Pi.single_smul]; simp)
    convert isThetaSeries_character (N := N) hτ fun i => N * l i / M using 2 with k
    have hk : (fun i => (k i : ZMod M)) = ∑ i, k i • Pi.single i 1 := by ext; simp [Pi.single_apply]
    have := NeZero.ne (N : ℂ)
    rw [AddChar.complexBasis_apply, hk, e, dotProduct, ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine (map_prod ψ.toMonoidHom (fun i => .ofAdd (k i • Pi.single i 1)) _).trans (Finset.prod_congr rfl fun i _ => ?_)
    rw [AddChar.toMonoidHom_apply, toAdd_ofAdd, ψ.map_zsmul_eq_zpow, ← hl, ← Complex.exp_nat_mul, ← exp_int_mul]
    congr 1; simp [frequency₄]; field_simp

def slice (f : (m ⊕ m → ℝ) → ℂ) (y x : m → ℝ) : ℂ := e (x ⬝ᵥ y / 2 : ℝ) * f (Sum.elim x y)

omit [Fintype m] in
theorem continuous_elim (y : m → ℝ) : Continuous fun x : m → ℝ => Sum.elim x y :=
  continuous_pi <| by rintro (i | i); exacts [continuous_apply i, continuous_const (y := y i)]

theorem continuous_slice (hc : Continuous f) (y : m → ℝ) : Continuous (slice f y) :=
  .mul (by fun_prop) (hc.comp (continuous_elim y))

theorem slice_add (a b x y : m → ℝ) : slice f (y + b) (x + a) =
    e (x ⬝ᵥ b + x ⬝ᵥ y / 2 : ℝ) * (e (a ⬝ᵥ b / 2 : ℝ) * weylReal (Sum.elim a b) f (Sum.elim x y)) := by
  simp only [slice, weylReal_elim, ← mul_assoc, ← e_add, dotProduct_add, add_dotProduct]
  congr 2; push_cast; ring

theorem slice_periodic (h : HasLevel N f) (y : m → ℝ) (j : m → ℤ) (x : m → ℝ) :
    slice f y (x + fun i => (N : ℝ) * j i) = slice f y x := by
  have : weylReal (Sum.elim (fun i => (N : ℝ) * j i) 0) f = f :=
    .trans (congrArg (weylReal · f) (by ext (i | i) <;> simp)) (h (Sum.elim j 0))
  simpa [this, slice] using slice_add (f := f) (fun i => N * j i) 0 x y

theorem coeff_periodic (h : HasLevel N f) (y v : m → ℝ) (j : m → ℤ) :
    coeff N (slice f (y + fun i => (N : ℝ) * j i)) (v + fun i => (N : ℝ) * j i) = coeff N (slice f y) v := by
  have : weylReal (Sum.elim 0 fun i => (N : ℝ) * j i) f = f :=
    .trans (congrArg (weylReal · f) (by ext (i | i) <;> simp)) (h (Sum.elim 0 j))
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  generalize (N : ℝ) • s = x
  rw [← add_zero x, slice_add, this, add_zero]
  simp only [slice, ← mul_assoc, ← e_add, dotProduct_add, zero_dotProduct]
  congr 2; push_cast; ring

theorem eq_of_differentiable_re {g : ℝ → ℂ} (h : Differentiable ℂ fun t : ℂ => g t.re) : g 1 = g 0 := by
  refine is_const_of_deriv_eq_zero h (fun z => ?_) 1 0
  have := ((h _).hasDerivAt.comp ((0 : ℝ) : ℂ) ((hasDerivAt_mul_const I).const_add z)).comp_ofReal.deriv
  simpa using this.symm

def graph (τ : Matrix m m ℂ) (u : m → ℝ) : m ⊕ m → ℂ := Sum.elim (τ *ᵥ fun i => u i) fun i => u i

theorem area_graph (u : m → ℝ) : area (graph τ u) = -(u ⬝ᵥ τ.map im *ᵥ u) := by
  simp [area, pairing, graph, mulVec, dotProduct]

theorem line_graph (u : m → ℝ) (t : ℂ) :
    line (graph τ u) t = Sum.elim (t.re • τ.map re *ᵥ u + t.im • τ.map im *ᵥ u) (t.re • u) := by
  ext (i | i) <;> simp [line, graph, mulVec, dotProduct]

theorem coeff_add [NeZero N] (hc : Continuous f) (hN : HasLevel N f) {u : m → ℝ} (h : Annihilates (graph τ u) f)
    (k : m → ℤ) (y : m → ℝ) : coeff N (slice f (u + y)) (frequency₄ N k) =
      e (form τ (y - frequency₄ N k) u + form τ u u / 2) * coeff N (slice f y) (frequency₄ N k) := by
  let w (t : ℂ) := t.re • τ.map re *ᵥ u + t.im • τ.map im *ᵥ u
  have h₁ := differentiable_coeff N (F := fun s t =>
      e (s ⬝ᵥ y / 2 : ℝ) * (trivialisation (graph τ u) t * weylReal (Sum.elim s y) f (line (graph τ u) t)))
    (by
      obtain ⟨g, hg, he⟩ : ∃ g, Continuous g ∧ ∀ s : m → ℝ, Sum.elim s y = g s := ⟨_, continuous_elim y, fun _ => rfl⟩
      simp only [Function.uncurry_def, trivialisation, weylReal, he]
      fun_prop)
    (fun s => (differentiable_of_annihilates h _).const_mul _) (frequency₄ N k)
  have h₂ (s t) : e (s ⬝ᵥ y / 2 : ℝ) * (trivialisation (graph τ u) t * weylReal (Sum.elim s y) f (line (graph τ u) t)) =
      trivialisation (graph τ u) t * e (-(w t ⬝ᵥ y + w t ⬝ᵥ (t.re • u) / 2 : ℝ)) * slice f (t.re • u + y) (w t + s) := by
    rw [slice_add, mul_assoc, ← mul_assoc (e (-_)), ← e_add, neg_add_cancel, e_zero, one_mul, line_graph, mul_left_comm]
  simp only [h₂, coeff_const_mul, coeff_translate (continuous_slice hc _) (slice_periodic hN _)] at h₁
  generalize frequency₄ N k = v at *
  have h₃ := eq_of_differentiable_re (g := fun a =>
      e (-(a * form τ (y - v) u + a * a * form τ u u / 2)) * coeff N (slice f (a • u + y)) v) <| by
    convert Differentiable.fun_mul (a := fun t =>
      e (-(I * t * ((y - v) ⬝ᵥ τ.map im *ᵥ u : ℝ) + I * t * t * (u ⬝ᵥ τ.map im *ᵥ u : ℝ) / 4))) (by fun_prop) h₁
      using 2
    simp only [trivialisation, ← mul_assoc, ← e_add, area_graph, dotProduct_comm (w _)]
    congr 2
    apply Complex.ext <;> simp [w, form, normSq_apply] <;> ring
  simp only [ofReal_one, one_mul, one_smul, ofReal_zero, zero_mul, zero_div, zero_add, neg_zero, e_zero, zero_smul] at h₃
  rw [← h₃, ← mul_assoc, ← e_add, add_neg_cancel, e_zero, one_mul]

theorem isSymm_of_forall_add {A : (m → ℝ) → ℂ} {v : m → ℝ} (h0 : A v ≠ 0)
    (h : ∀ u y, A (u + y) = e (form τ (y - v) u + form τ u u / 2) * A y) : τ.IsSymm := by
  classical
  have h₁ (u y) : e (form τ y u - form τ u y) = 1 := by
    have := congrArg A (add_left_comm u y v)
    simp only [h, ← mul_assoc, mul_left_inj' h0, ← e_add, add_sub_cancel_right, sub_self] at this
    refine mul_right_cancel₀ (e_ne_zero _) (.trans ?_ (this.trans (one_mul _).symm))
    rw [← e_add]
    congr 1; simp [form]; ring
  refine .ext fun i j => ?_
  have h₂ (t : ℝ) : ∃ k : ℤ, t * (τ j i - τ i j) = k := by
    rw [← e_eq_one_iff, ← h₁ (Pi.single i t) (Pi.single j 1)]
    congr 1
    apply Complex.ext <;> simp [form] <;> ring
  obtain ⟨k, hk⟩ := h₂ 1
  obtain ⟨l, hl⟩ := h₂ (2 * k)⁻¹
  rw [ofReal_one, one_mul] at hk
  rw [← sub_eq_zero, hk]
  by_contra hk0
  have : (2 * l : ℂ) = 1 := by rw [← hl, hk]; push_cast; field_simp
  norm_cast at this
  omega

theorem mem_thetaSpan [NeZero N] (hτ : IsPositive (τ.map im)) (hc : Continuous f) (hN : HasLevel N f) (h0 : f ≠ 0)
    (h : ∀ u, Annihilates (graph τ u) f) : τ.IsSymm ∧ f ∈ thetaSpan τ := by
  let c (k : m → ℤ) := coeff N (slice f (frequency₄ N k)) (frequency₄ N k)
  obtain ⟨θ, hθ, hs⟩ := isThetaSeries_of_periodic (N := N) hτ (M := N * N) (c := c) fun k j => by
    have := NeZero.ne (N : ℝ)
    have : (frequency₄ N fun i => k i + (N * N : ℕ) * j i) = frequency₄ N k + fun i => (N : ℝ) * j i := by
      ext; simp [frequency₄]; field_simp
    simp only [c, this, coeff_periodic hN]
  obtain rfl : f = θ := funext fun z => by
    obtain ⟨x, y, rfl⟩ : ∃ x y, Sum.elim x y = z := ⟨_, _, Sum.elim_comp_inl_inr z⟩
    have : HasSum (fun k => coeff N (slice f y) (frequency₄ N k) * e (x ⬝ᵥ frequency₄ N k : ℝ)) (slice θ y x) := by
      refine ((hs x y).mul_left _).congr_fun fun k => ?_
      conv_lhs => rw [← sub_add_cancel y (frequency₄ N k), coeff_add hc hN (h _), mul_right_comm, mul_comm]
      rw [mul_left_comm _ (c k)]
      simp only [term, ← e_add]
      congr 2
      simp [form, mulVec_sub]; ring
    exact mul_left_cancel₀ (e_ne_zero _)
      ((hasSum_coeff (continuous_slice hc y) (slice_periodic hN y) x this.summable).unique this)
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    contrapose! h0
    exact funext fun z => by simpa [h0] using (hs (z ∘ .inl) (z ∘ .inr)).tsum_eq.symm
  exact ⟨isSymm_of_forall_add (A := fun y => coeff N (slice f y) (frequency₄ N k)) hk fun u => coeff_add hc hN (h u) k, hθ⟩

end Fourier

theorem exists_mem_thetaSpan {Y : Type} {f : Y → (m ⊕ m → ℝ) → ℂ} {o : Y} {K : Submodule ℂ (m ⊕ m → ℂ)}
    (hK : Fintype.card m ≤ Module.finrank ℂ K) (hc : ∀ y, Continuous (f y)) (hb : ∀ y, Nil.Bounded (f y))
    (h0 : f o ≠ 0) (he : ∀ x, f o (-x) = f o x) (hu : TendstoUniformly (fun x a => weylReal a (f o) x) (f o) (𝓝 0))
    (hl : ∃ c > 0, ∃ s : Finset Y, ∀ x, ∃ y ∈ s, c ≤ ‖f y x‖)
    (hh : ∀ n ∈ K, ∀ y a b, f y b ≠ 0 →
      DifferentiableAt ℂ (fun t => weylReal a (f y) (line n t) / weylReal b (f y) (line n t)) 0)
    (hp : ∀ a b, ∃ N > (0 : ℕ), ∀ (k : m ⊕ m → ℤ) x,
      f a (x + fun i => (N : ℝ) * k i) * f b x = f a x * f b (x + fun i => (N : ℝ) * k i)) :
    ∃ τ ∈ upperHalfSpace m, f o ∈ thetaSpan τ ∧ ∃ N > 0, HasLevel N (f o) := by
  have h₁ (n) (hn : n ∈ K) : Annihilates n (f o) := HasHolomorphicRatios.annihilates (hh n hn o) (hc o) he h0
  have h₂ (n) (hn : n ∈ K) := eq_zero_of_area_nonneg (h₁ n hn) (hb o) h0 hu
  obtain ⟨τ, hτ⟩ := exists_graph hK h₂
  obtain ⟨N, hN, hf⟩ := exists_hasLevel hc hb he hl
    (fun x => (exists_line_eq hK h₂ x).imp fun n hn => ⟨hn.2, hh n hn.1⟩) hp
  have := NeZero.of_pos hN
  have h₃ : IsPositive (τ.map im) := fun u hu => lt_of_not_ge fun h => hu <| funext fun i =>
    ofReal_injective (congrFun (h₂ (Fourier.graph τ u) (hτ _) (by rwa [Fourier.area_graph, neg_nonneg])) (.inr i))
  obtain ⟨hs, hθ⟩ := Fourier.mem_thetaSpan h₃ (hc o) hf h0 fun u => h₁ _ (hτ _)
  exact ⟨τ, ⟨hs, .of_dotProduct_mulVec_pos (hs.map im) h₃⟩, hθ, N, hN, hf⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
