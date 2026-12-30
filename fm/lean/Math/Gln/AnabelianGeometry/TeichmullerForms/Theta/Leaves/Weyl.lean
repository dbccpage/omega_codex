import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.InvariantMean
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.Lattices
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
open Filter Holomorphic Siegel Siegel.Theta
open scoped BoundedContinuousFunction ComplexConjugate InnerProductSpace

variable {m : Type} [Fintype m]

def IsEigen (a : m ⊕ m → ℝ) (s : ℝ) (f : (m ⊕ m → ℝ) → ℂ) : Prop := ∀ x, weylReal a f x = e s * f x

def weylOp (a : m ⊕ m → ℝ) : ((m ⊕ m → ℝ) →ᵇ ℂ) →L[ℂ] (m ⊕ m → ℝ) →ᵇ ℂ :=
  .mul ℂ _ (.ofNormedAddCommGroup (fun x => e (-pairing x a / 2 : ℝ)) (by unfold pairing; fun_prop) 1
    fun _ => (norm_e_ofReal _).le) ∘L BoundedContinuousFunction.compContinuousCLM ℂ ℂ (.addRight a)

theorem coe_weylOp (a : m ⊕ m → ℝ) (f : (m ⊕ m → ℝ) →ᵇ ℂ) : weylOp a f = weylReal a f := rfl

theorem norm_weylReal (a : m ⊕ m → ℝ) (f x) : ‖weylReal a f x‖ = ‖f (x + a)‖ := by
  rw [weylReal, norm_mul, norm_e_ofReal, one_mul]

section operators
variable {a b : m ⊕ m → ℝ} {s t : ℝ} {f g : (m ⊕ m → ℝ) →ᵇ ℂ}

theorem isEigen_iff : IsEigen a s f ↔ weylOp a f = e s • f := (DFunLike.ext_iff (g := e s • f) (f := weylOp a f)).symm

theorem weylOp_weylOp (a b : m ⊕ m → ℝ) (f : (m ⊕ m → ℝ) →ᵇ ℂ) :
    weylOp b (weylOp a f) = e (pairing a b / 2 : ℝ) • weylOp (b + a) f := by
  classical
  ext x
  simp only [BoundedContinuousFunction.smul_apply, coe_weylOp, weylReal, smul_eq_mul, ← mul_assoc, ← e_add, add_assoc,
    pairing_add_left, pairing_add_right, pairing_swap b a]
  push_cast
  ring_nf

theorem weylOp_comm (a b : m ⊕ m → ℝ) (f : (m ⊕ m → ℝ) →ᵇ ℂ) :
    weylOp b (weylOp a f) = e (pairing a b : ℝ) • weylOp a (weylOp b f) := by
  simp only [weylOp_weylOp, smul_smul, ← e_add, pairing_swap b a, add_comm a]
  push_cast
  ring_nf

theorem weylOp_neg (a : m ⊕ m → ℝ) (f : (m ⊕ m → ℝ) →ᵇ ℂ) : weylOp (-a) (weylOp a f) = f := by
  ext x
  rw [weylOp_weylOp]
  simp [coe_weylOp, weylReal, pairing, mul_comm]

theorem IsEigen.weylOp (h : IsEigen b s f) (a : m ⊕ m → ℝ) : IsEigen b (pairing a b + s) (weylOp a f) := by
  rw [isEigen_iff, weylOp_comm, isEigen_iff.1 h, map_smul, smul_smul, Complex.ofReal_add, e_add]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : ((m ⊕ m → ℝ) →ᵇ ℂ) →L[ℂ] H}

variable (T a) in
def IsUnitary : Prop := ∀ f, ‖T (weylOp a f)‖ = ‖T f‖

theorem isUnitary_toHilbert (a : m ⊕ m → ℝ) : IsUnitary a toHilbert := fun f =>
  norm_toHilbert_eq a (norm_weylReal a f)

theorem IsUnitary.inner_eq (h : IsUnitary a T) (f g) : ⟪T (weylOp a f), T (weylOp a g)⟫_ℂ = ⟪T f, T g⟫_ℂ := by
  simp only [inner_eq_sum_norm_sq_div_four, ← map_smul, ← map_add, ← map_sub, h _]

theorem IsUnitary.exists_int (h : IsUnitary a T) (hf : IsEigen a s f) (hg : IsEigen a t g) (h0 : ⟪T f, T g⟫_ℂ ≠ 0) :
    ∃ k : ℤ, t - s = k := by
  have := h.inner_eq f g
  rw [isEigen_iff.1 hf, isEigen_iff.1 hg, map_smul, map_smul, inner_smul_right, inner_smul_left, ← mul_assoc,
    mul_eq_right₀ h0, conj_e, ← e_add, e_eq_one_iff, Complex.conj_ofReal] at this
  exact_mod_cast this

end operators

variable [DecidableEq m] {β γ : Matrix.symplecticGroup m ℚ}

section functions
variable {f : (m ⊕ m → ℝ) → ℂ}

variable (β f) in
def InLeaf : Prop := ∀ v : m ⊕ m → ℤ, IsEigen (ratAct β (Int.cast ∘ v)) ((splitForm v : ℤ) / 2) f

variable (β) in
def leafSpace : Submodule ℂ ((m ⊕ m → ℝ) →ᵇ ℂ) where
  carrier := {f | InLeaf β f}
  zero_mem' _ := isEigen_iff.2 (by simp)
  add_mem' hf hg v := isEigen_iff.2 (by rw [map_add, isEigen_iff.1 (hf v), isEigen_iff.1 (hg v), smul_add])
  smul_mem' c _ hf v := isEigen_iff.2 (by rw [map_smul, isEigen_iff.1 (hf v), smul_comm])

theorem InLeaf.of_mem_thetaGroup (h : InLeaf β f) (hγ : β⁻¹ * γ ∈ thetaGroup m) : InLeaf γ f := fun v x => by
  obtain ⟨u, hu, e⟩ := hγ
  obtain ⟨k, hk⟩ := hu.two_dvd v
  have := h (u.mulVec v) x
  rw [← ratAct_intCast e, ratAct_ratAct, mul_inv_cancel_left] at this
  rw [this, eq_add_of_sub_eq' hk]
  exact congrArg (· * f x) (e_congr k (by push_cast; ring))

theorem weylReal_ratAct (β : Matrix.symplecticGroup m ℚ) (a : m ⊕ m → ℝ) (f x) :
    weylReal (ratAct β a) (f ∘ ratAct β⁻¹) x = weylReal a f (ratAct β⁻¹ x) := by
  simp [weylReal, pairing_ratAct_right]

theorem inLeaf_realTheta (β : Matrix.symplecticGroup m ℚ) (τ : Matrix m m ℂ) : InLeaf β (realTheta τ ∘ ratAct β⁻¹) := by
  intro v x
  rw [weylReal_ratAct, weylReal, Function.comp_def, realTheta_add_int, ← mul_assoc, ← e_add]
  congr 2
  push_cast [splitForm]
  ring

theorem InLeaf.exists_isCompact (h : InLeaf β f) :
    ∃ C, IsCompact C ∧ ∀ x, ∃ c ∈ C, ∀ a, ‖f (x + a)‖ = ‖f (c + a)‖ := by
  refine ⟨ratAct β '' Set.Icc 0 1, isCompact_Icc.image (LinearMap.continuous_on_pi _), fun x =>
    ⟨_, ⟨ratAct β⁻¹ x - Int.cast ∘ (⌊ratAct β⁻¹ x ·⌋), ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩,
      rfl⟩, fun a => ?_⟩⟩
  have (v : _) (y : _) := congrArg norm (h v y)
  simp only [norm_weylReal, norm_mul, norm_e_ofReal, one_mul] at this
  exact .trans (by simp [sub_add_eq_add_sub]) (this (⌊ratAct β⁻¹ x ·⌋) _)

theorem InLeaf.exists_coe_eq (h : InLeaf β f) (hf : Continuous f) : ∃ g ∈ leafSpace β, g = f := by
  obtain ⟨C, hC, e⟩ := h.exists_isCompact
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨.ofNormedAddCommGroup f hf B fun x => ?_, h, rfl⟩
  obtain ⟨c, hc, e⟩ := e x
  exact .trans (by simpa using (e 0).le) (hB c hc)

theorem exists_coe_eq_realTheta (β : Matrix.symplecticGroup m ℚ) {τ : Matrix m m ℂ} (hτ : τ ∈ upperHalfSpace m) :
    ∃ θ ∈ leafSpace β, θ = realTheta τ ∘ ratAct β⁻¹ :=
  (inLeaf_realTheta β τ).exists_coe_eq ((continuous_realTheta hτ).comp (LinearMap.continuous_on_pi _))

end functions

variable {f θ : (m ⊕ m → ℝ) →ᵇ ℂ}

theorem InLeaf.eq_zero (h : InLeaf β f) (h0 : toHilbert f = 0) : f = 0 :=
  let ⟨_, hC, h⟩ := h.exists_isCompact
  eq_zero_of_toHilbert hC h h0

theorem InLeaf.exists_int (hθ : InLeaf β θ) (hf : InLeaf β f) {a : m ⊕ m → ℝ}
    (h : ⟪toHilbert f, toHilbert (weylOp a θ)⟫_ℂ ≠ 0) (v : m ⊕ m → ℤ) :
    ∃ k : ℤ, pairing a (ratAct β (Int.cast ∘ v)) = k := by
  simpa using (isUnitary_toHilbert _).exists_int (hf v) ((hθ v).weylOp a) h

theorem InLeaf.exists_quotient (hθ : InLeaf β θ) :
    ∃ T : ((m ⊕ m → ℝ) →ᵇ ℂ) →L[ℂ] UniformSpace.Completion (PreBesicovitch (m ⊕ m → ℝ)),
      (∀ a, IsUnitary a T) ∧ T θ = 0 ∧ ∀ f ∈ leafSpace β, T f = 0 → ∃ c : ℂ, f = c • θ := by
  let S := Submodule.span ℂ (Set.range (weylOp · θ))
  let K := S.map toHilbert.toLinearMap
  let T := Kᗮ.starProjection ∘L toHilbert
  have hT (f) : T f = 0 ↔ toHilbert f ∈ Kᗮᗮ := Submodule.starProjection_apply_eq_zero_iff _
  have h0 (a) : T (weylOp a θ) = 0 :=
    (hT _).2 (K.le_orthogonal_orthogonal ⟨_, Submodule.subset_span ⟨a, rfl⟩, rfl⟩)
  have hS (a) : S ≤ (T ∘L weylOp a).ker := Submodule.span_le.2 (Set.range_subset_iff.2 fun b => by
    simp [weylOp_weylOp, h0])
  have hle (a f) : ‖T (weylOp a f)‖ ≤ ‖T f‖ := by
    have : closure K ⊆ {k | ‖T (weylOp a f)‖ ≤ ‖toHilbert f - k‖} := by
      refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
      rintro _ ⟨g, hg, rfl⟩
      have : ‖T (weylOp a (f - g))‖ ≤ _ := (Kᗮ.norm_starProjection_apply_le _).trans (isUnitary_toHilbert a _).le
      simpa [show T (weylOp a g) = 0 from hS a hg] using this
    exact (this (K.orthogonal_orthogonal_eq_closure.le (Kᗮ.sub_starProjection_mem_orthogonal (toHilbert f)))).trans
      (congrArg norm (sub_sub_cancel _ _)).le
  have hU (a) : IsUnitary a T := fun f => (hle a f).antisymm (by simpa only [weylOp_neg] using hle (-a) (weylOp a f))
  have hTθ : T θ = 0 := by rw [← norm_eq_zero, ← hU 0, h0, norm_zero]
  refine ⟨T, hU, hTθ, fun f hf hTf => ?_⟩
  obtain ⟨_, hv, hc⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := ℂ ∙ toHilbert θ) (toHilbert f)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [← map_smul, ← map_sub, Submodule.mem_orthogonal_singleton_iff_inner_left] at hc
  have hg : InLeaf β ⇑(f - c • θ) := (leafSpace β).sub_mem hf ((leafSpace β).smul_mem c hθ)
  have : S ≤ (innerSL ℂ (toHilbert (f - c • θ)) ∘L toHilbert).ker := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => by_contra fun h : ⟪_, toHilbert _⟫_ℂ ≠ 0 => ?_)
    have (k : _) : ∃ z : ℤ, ratAct β⁻¹ a k = z := by
      obtain ⟨v, hv⟩ := exists_pairing_eq_apply ℝ k
      simpa only [pairing_ratAct_right, hv] using hθ.exists_int hg h v
    choose z hz using this
    rw [show a = ratAct β (Int.cast ∘ z) by simp [Function.comp_def, ← hz], isEigen_iff.1 (hθ z), map_smul,
      inner_smul_right, hc] at h
    exact h (mul_zero _)
  refine ⟨c, sub_eq_zero.1 (hg.eq_zero (inner_self_eq_zero.1 ((hT _).1 (by simp [hTf, hTθ]) _ ?_)))⟩
  exact (K.mem_orthogonal' _).2 fun _ ⟨g, hg, e⟩ => e ▸ this hg

end MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
