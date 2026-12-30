import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open MeasureTheory Filter Topology
open scoped InnerProductSpace
variable {Γ H X : Type} [Group Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : Γ →* H ≃ₗᵢ[ℂ] H) (I J : Subgroup Γ)

variable (Γ) in
def regular [MeasurableSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X] (μ : Measure X) [SMulInvariantMeasure Γ X μ] : Γ →* Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  .mk' (fun γ => ⟨DistribMulAction.toLinearEquiv ℂ _ (DomMulAct.mk γ⁻¹), fun f => DomMulAct.norm_smul_Lp _ f⟩) fun a b =>
    LinearIsometryEquiv.ext fun f => show DomMulAct.mk (a * b)⁻¹ • f = DomMulAct.mk a⁻¹ • DomMulAct.mk b⁻¹ • f by simp [mul_smul]

theorem coe_regular [MeasurableSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ] (γ f) :
    regular Γ μ γ f =ᵐ[μ] fun ω => f (γ⁻¹ • ω) := DomMulAct.smul_Lp_ae_eq (DomMulAct.mk γ⁻¹) f

def op : Γ →* H →L[ℂ] H where
  toFun γ := (π γ).toLinearIsometry.toContinuousLinearMap
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp] theorem op_apply (γ x) : op π γ x = π γ x := rfl

def IsSmooth [TopologicalSpace Γ] (φ : ℕ → H) : Prop := ∀ ε > 0, ∀ᶠ g in 𝓝 1, ∀ k, ‖π g (φ k) - φ k‖ ≤ ε

def IsNull (φ : ℕ → H) : Prop := ∀ y, Tendsto (fun k => ⟪y, φ k⟫_ℂ) atTop (𝓝 0)

def fixed : Submodule ℂ H where
  carrier := {x | ∀ k ∈ I, π k x = x}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

theorem isClosed_fixed : IsClosed (fixed π I : Set H) := by
  change IsClosed {x | ∀ k ∈ I, π k x = x}
  simp only [Set.ofPred_forall]
  exact isClosed_biInter fun k _ => isClosed_eq (π k).continuous continuous_id

variable [CompleteSpace H]

instance : CompleteSpace (fixed π I) := (isClosed_fixed π I).completeSpace_coe

def proj : H →L[ℂ] H := (fixed π I).starProjection

def coset (x : Γ) : H →L[ℂ] H := proj π I * op π x * proj π I

theorem proj_mem (x) : proj π I x ∈ fixed π I := Submodule.starProjection_apply_mem _ _
theorem norm_proj_le (x) : ‖proj π I x‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le _ _
theorem inner_proj (x y) : ⟪proj π I x, y⟫_ℂ = ⟪x, proj π I y⟫_ℂ := Submodule.inner_starProjection_left_eq_right _ _ _
theorem coset_apply (γ x) : coset π I γ x = proj π I (π γ (proj π I x)) := rfl
theorem norm_coset_le (γ x) : ‖coset π I γ x‖ ≤ ‖x‖ := (norm_proj_le ..).trans (((π γ).norm_map _).trans_le (norm_proj_le ..))

omit [CompleteSpace H] in
theorem inner_rep (γ x y) : ⟪π γ x, y⟫_ℂ = ⟪x, π γ⁻¹ y⟫_ℂ := by rw [map_inv]; exact (π γ).inner_map_eq_flip x y

theorem inner_coset (γ x y) : ⟪coset π I γ x, y⟫_ℂ = ⟪x, coset π I γ⁻¹ y⟫_ℂ := by simp only [coset_apply, inner_proj, inner_rep]

variable {π I J}

theorem proj_eq_self {x} : proj π I x = x ↔ x ∈ fixed π I := Submodule.starProjection_eq_self_iff
@[simp] theorem proj_proj (x) : proj π I (proj π I x) = proj π I x := proj_eq_self.2 (proj_mem π I x)

theorem proj_rep {k} (m : k ∈ I) (x) : proj π I (π k x) = proj π I x :=
  ext_inner_right ℂ fun y => by rw [inner_proj, inner_rep, proj_mem π I y _ (inv_mem m), inner_proj]

theorem proj_proj_of_le (le : J ≤ I) (x) : proj π I (proj π J x) = proj π I x :=
  ext_inner_right ℂ fun y => by rw [inner_proj, inner_proj, proj_eq_self.2 fun k m => proj_mem π I y k (le m), inner_proj]

theorem proj_eq_mean {S : Type} [Fintype S] [Nonempty S] (k : S → Γ) (m : ∀ s, k s ∈ I) {x}
    (h : ∀ γ ∈ I, ∃ σ : S → S, σ.Injective ∧ ∀ s, π γ (π (k s) x) = π (k (σ s)) x) : proj π I x = (Fintype.card S : ℂ)⁻¹ • ∑ s, π (k s) x := by
  have : ∑ s, π (k s) x ∈ fixed π I := fun γ mem => by
    obtain ⟨σ, inj, e⟩ := h γ mem
    simpa only [map_sum, e] using (Finite.injective_iff_bijective.1 inj).sum_comp fun s => π (k s) x
  rw [← proj_eq_self.2 this]
  simp [proj_rep (m _), ← Nat.cast_smul_eq_nsmul ℂ]

def joint {J : Type} (T : J → H →L[ℂ] H) : Set (J → ℂ) := {z | ∀ s : Finset J, ∀ ε > 0, ∃ x, x ≠ 0 ∧ ∀ j ∈ s, ‖T j x - z j • x‖ < ε * ‖x‖}

end ArthurParameters.Change
