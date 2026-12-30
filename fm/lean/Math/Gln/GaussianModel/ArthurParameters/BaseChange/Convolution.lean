import Mathlib
import Gln.GaussianModel.ArthurParameters.BaseChange.HilbertUnitaryRepresentations

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open MeasureTheory Filter Topology
open scoped InnerProductSpace CompactlySupported Pointwise
variable {Γ Δ H : Type} [Group Γ] [TopologicalSpace Γ] [Group Δ] [TopologicalSpace Δ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : Γ →* H ≃ₗᵢ[ℂ] H)

class IsCont : Prop where out (x) : Continuous (π · x)

theorem IsCont.comp [IsCont π] {j : Δ →* Γ} (c : Continuous j) : IsCont (π.comp j) := ⟨fun x => (IsCont.out (π := π) x).comp c⟩

@[fun_prop] theorem continuous_rep [IsCont π] {Z : Type} [TopologicalSpace Z] {g : Z → Γ} (c : Continuous g) (x) : Continuous fun z => π (g z) x :=
  (IsCont.out x).comp c

theorem isSmooth_const [IsCont π] (x) : IsSmooth π fun _ => x := fun _ pos =>
  ((((IsCont.out (π := π) x).sub (continuous_const (y := x))).norm.tendsto' 1 0 (by simp)).eventually_le_const pos).mono fun _ h _ => h

variable [IsTopologicalGroup Γ]

instance {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [R1Space X] [MulAction Γ X] [ContinuousSMul Γ X] (μ : Measure X)
    [SMulInvariantMeasure Γ X μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] : IsCont (regular Γ μ) := ⟨fun f => by
  borelize Γ
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  exact (DomMulAct.continuous_mk.comp continuous_inv).smul (continuous_const (y := f))⟩

def reflect (f : C_c(Γ, ℝ)) : C_c(Γ, ℝ) := ⟨⟨fun g => f g⁻¹, by fun_prop⟩, f.2.comp_homeomorph (.inv Γ)⟩

@[simp] theorem reflect_apply (f : C_c(Γ, ℝ)) (g) : reflect f g = f g⁻¹ := rfl
@[simp] theorem reflect_reflect (f : C_c(Γ, ℝ)) : reflect (reflect f) = f := by ext; simp

variable [MeasurableSpace Γ] [BorelSpace Γ] [LocallyCompactSpace Γ] [SecondCountableTopology Γ] (ν : Measure Γ) [ν.IsHaarMeasure] [IsCont π] [CompleteSpace H]
  (f h : C_c(Γ, ℝ))
set_option linter.unusedSectionVars false

theorem integrable_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Γ → V} (c : Continuous F) : Integrable (fun g => f g • F g) ν :=
  (f.continuous.smul c).integrable_of_hasCompactSupport f.2.smul_right

theorem norm_integral_smul_le {F : Γ → H} {c} (le : ∀ g, f g ≠ 0 → ‖F g‖ ≤ c) : ‖∫ g, f g • F g ∂ν‖ ≤ (∫ g, |f g| ∂ν) * c := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (f.integrable.abs.mul_const _) (.of_forall fun g => ?_)
  by_cases e : f g = 0 <;> simp [norm_smul, e, le]

def conv : H →L[ℂ] H := LinearMap.mkContinuous
  { toFun x := ∫ g, f g • π g x ∂ν
    map_add' x y := by simpa using integral_add (integrable_smul ν f (IsCont.out (π := π) x)) (integrable_smul ν f (IsCont.out (π := π) y))
    map_smul' c x := by simp [smul_comm _ c, integral_smul] } _ fun x => norm_integral_smul_le ν f fun g _ => ((π g).norm_map x).le

theorem conv_apply (x) : conv π ν f x = ∫ g, f g • π g x ∂ν := rfl
theorem norm_conv_le : ‖conv π ν f‖ ≤ ∫ g, |f g| ∂ν := LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem map_conv {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (B : H →L[ℂ] V) (x) : B (conv π ν f x) = ∫ g, f g • B (π g x) ∂ν := by
  simp [conv_apply, ← B.integral_comp_comm (integrable_smul ν f (IsCont.out (π := π) x))]

theorem inner_conv (y x) : ⟪y, conv π ν f x⟫_ℂ = ∫ g, f g • ⟪y, π g x⟫_ℂ ∂ν := map_conv π ν f (innerSL ℂ y) x

theorem commute_conv {B : H →L[ℂ] H} (c : ∀ g x, B (π g x) = π g (B x)) : Commute B (conv π ν f) :=
  ContinuousLinearMap.ext fun x => (map_conv π ν f B x).trans (by simp [c, conv_apply])

theorem conv_add : conv π ν (f + h) = conv π ν f + conv π ν h := ContinuousLinearMap.ext fun x => by
  simpa [conv_apply, add_smul] using integral_add (integrable_smul ν f (IsCont.out (π := π) x)) (integrable_smul ν h (IsCont.out (π := π) x))

theorem conv_smul (c : ℝ) : conv π ν (c • f) = c • conv π ν f := by ext; simp [conv_apply, mul_smul, integral_smul]

theorem rep_conv (a x) : π a (conv π ν f x) = ∫ g, f (a⁻¹ * g) • π g x ∂ν := by
  rw [← integral_mul_left_eq_self _ a]; simpa using map_conv π ν f (op π a) x

theorem star_conv [ν.IsInvInvariant] : star (conv π ν f) = conv π ν (reflect f) := .symm <| (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => by
  rw [← inner_conj_symm, inner_conv, inner_conv, ← integral_conj, ← integral_inv_eq_self]
  simp [inner_rep, -map_inv]

theorem support_convolve : (fun g => ∫ a, f a * h (a⁻¹ * g) ∂ν).support ⊆ tsupport f * tsupport h := fun g ne =>
  let ⟨a, ne⟩ := exists_ne_zero_of_integral_ne_zero ne
  ⟨a, subset_closure (left_ne_zero_of_mul ne), _, subset_closure (right_ne_zero_of_mul ne), mul_inv_cancel_left a g⟩

def convolve : C_c(Γ, ℝ) where
  toFun g := ∫ a, f a * h (a⁻¹ * g) ∂ν
  continuous_toFun := continuousOn_univ.1 (continuousOn_integral_of_compact_support f.hasCompactSupport (by fun_prop) fun _ _ _ m => by
    simp [image_eq_zero_of_notMem_tsupport m])
  hasCompactSupport' := .of_support_subset_isCompact (IsCompact.mul f.2 h.2) (support_convolve ν f h)

theorem convolve_apply (g) : convolve ν f h g = ∫ a, f a * h (a⁻¹ * g) ∂ν := rfl

theorem conv_convolve : conv π ν (convolve ν f h) = conv π ν f * conv π ν h := ContinuousLinearMap.ext fun x => by
  change ∫ g, _ ∂ν = ∫ a, f a • π a (conv π ν h x) ∂ν
  simp only [rep_conv, convolve_apply, ← integral_smul_const, ← integral_smul, smul_smul]
  refine integral_integral_swap (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_support_subset_isCompact ((IsCompact.mul f.2 h.2).prod f.2) ?_))
  rintro ⟨g, a⟩ ne
  replace ne := left_ne_zero_of_smul ne
  have m : a ∈ tsupport f := subset_closure (left_ne_zero_of_mul ne)
  exact ⟨⟨a, m, _, subset_closure (right_ne_zero_of_mul ne), mul_inv_cancel_left a g⟩, m⟩

theorem exists_bump {V} (m : V ∈ 𝓝 (1 : Γ)) : ∃ f : C_c(Γ, ℝ), reflect f = f ∧ (∀ g, 0 ≤ f g) ∧ ∫ g, f g ∂ν = 1 ∧ ∀ g, f g ≠ 0 → g ∈ V := by
  obtain ⟨b, one, zero, k, r⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : Γ))) (isOpen_interior (s := V)).isClosed_compl
    (by simpa [mem_interior_iff_mem_nhds])
  let f : C_c(Γ, ℝ) := ⟨b, k⟩ * reflect ⟨b, k⟩
  have p (g) : 0 ≤ f g := mul_nonneg (r _).1 (r _).1
  have : 0 < ∫ g, f g ∂ν := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) f.2 p (by simp [f, one rfl])
  refine ⟨(∫ g, f g ∂ν)⁻¹ • f, by ext; simp [f, mul_comm], fun g => mul_nonneg (by positivity) (p g), by simp [integral_const_mul, this.ne'],
    fun g ne => interior_subset (by_contra fun h => ne (by simp [f, zero h]))⟩

variable {π ν f} in
theorem norm_conv_sub (p : ∀ g, 0 ≤ f g) (one : ∫ g, f g ∂ν = 1) {x ε} (le : ∀ g, f g ≠ 0 → ‖π g x - x‖ ≤ ε) : ‖conv π ν f x - x‖ ≤ ε := by
  simpa [smul_sub, integral_sub (integrable_smul ν f (IsCont.out (π := π) x)) (integrable_smul ν f continuous_const), integral_smul_const, one,
    abs_of_nonneg (p _), conv_apply] using norm_integral_smul_le ν f le

theorem eventually_conv {ε : ℝ} (pos : 0 < ε) : ∀ᶠ a in 𝓝 1, ∀ x, ‖π a (conv π ν f x) - conv π ν f x‖ ≤ ε * ‖x‖ := by
  obtain ⟨Z, k, m⟩ := exists_compact_mem_nhds (1 : Γ)
  have := continuousOn_integral_of_compact_support (μ := ν) (f := fun a g => |f (a⁻¹ * g) - f g|) (s := Z) (k.mul f.2) (by fun_prop) fun a g p q => by
    have z (a) (p : a ∈ Z) : f (a⁻¹ * g) = 0 := image_eq_zero_of_notMem_tsupport fun h => q ⟨a, p, _, h, mul_inv_cancel_left a g⟩
    simpa [z a p] using z 1 (mem_of_mem_nhds m)
  filter_upwards [(this.continuousAt m).tendsto.eventually_le_const (u := ε) (by simpa)] with a le x
  let h : C_c(Γ, ℝ) := ⟨⟨fun g => f (a⁻¹ * g), by fun_prop⟩, f.2.comp_homeomorph (.mulLeft a⁻¹)⟩
  rw [show π a (conv π ν f x) = conv π ν h x from rep_conv .., ← sub_add_cancel h f, conv_add]
  simpa using ContinuousLinearMap.le_of_opNorm_le _ ((norm_conv_le π ν (h - f)).trans le) x

end ArthurParameters.Change
