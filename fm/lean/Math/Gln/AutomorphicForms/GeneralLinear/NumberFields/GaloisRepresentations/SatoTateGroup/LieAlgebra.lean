import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.ComponentAverages

open Matrix MeasureTheory
open ModelCorollaries.Statement (Rep mat mat_inv mat_apply)
open Subgroup (connectedComponentOfOne)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (Irr Scalar traceNormSq)
open GeneralLinearForms.Link.SatoTateComponents (LieIrr)

namespace lie
open GaussianFoundations.Lie
open scoped Matrix.Norms.Operator
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace.MetrizableSpace Γ] [IsLie Γ] {d : ℕ} (ρ : Rep Γ d)

theorem cont : Continuous (mat ρ) := continuous_subtype_val.comp ρ.continuous
def D : Alg Γ →L[ℝ] ComplexSquareMatrix₆ d := diff (mat ρ)
theorem D_star (a : Alg Γ) : (D ρ a)ᴴ = -D ρ a := @star_diff _ _ _ _ _ _ _ _ _ _ _ _ (cont ρ) _ _ ⟨continuous_id.matrix_conjTranspose⟩ (fun g => (mat_inv ρ g).symm) a
theorem D_lie (a b : Alg Γ) : D ρ ⁅a, b⁆ = D ρ a * D ρ b - D ρ b * D ρ a := diff_lie (cont ρ) a b
theorem D_Ad (g : Γ) (a : Alg Γ) : D ρ (Ad g a) = mat ρ g * D ρ a * mat ρ g⁻¹ := diff_Ad (cont ρ) g a
theorem D_exp (a : Alg Γ) : mat ρ (Exp a) = NormedSpace.exp (D ρ a) := map_Exp (cont ρ) a
theorem D_smul (t : ℝ) (a : Alg Γ) : D ρ (t • a) = (t : ℂ) • D ρ a := by rw [map_smul]; rfl

theorem mem_alg (A : Subalgebra ℂ (ComplexSquareMatrix₆ d)) (h : ∀ a, D ρ a ∈ A) : ∀ y ∈ connectedComponentOfOne Γ, (ρ y).1 ∈ A := by
  have k (a) : mat ρ (Exp a) ∈ A := D_exp ρ a ▸ NormedSpace.exp_mem (R := ℂ) (s := A) A.toSubmodule.closed_of_finiteDimensional (h a)
  let S : Subgroup Γ := ⟨⟨⟨{g | mat ρ g ∈ A ∧ mat ρ g⁻¹ ∈ A}, fun a b => ⟨by rw [map_mul]; exact A.mul_mem a.1 b.1, by rw [_root_.mul_inv_rev, map_mul]; exact A.mul_mem b.2 a.2⟩⟩,
    by simp [A.one_mem]⟩, fun a => ⟨a.2, by rw [inv_inv]; exact a.1⟩⟩
  exact fun y m => (SatoTateComponents.component_le_of_isOpen (isOpen_of_Exp_mem (S := S) fun a => ⟨k a, Exp_neg a ▸ k (-a)⟩) m).1

theorem exists_scalar (h : Irr ρ) (a : Alg Γ) : ∃ z, Scalar (D ρ z) ∧ (D ρ z).trace = (D ρ a).trace := by
  borelize Γ
  obtain ⟨μ, _, _⟩ := ST.exists_haar Γ
  have := FiniteDimensional.complete ℝ (Alg Γ)
  have i : Integrable (fun g => Ad g a) μ := SatoTateComponents.integrable μ (continuous_Ad.clm_apply continuous_const)
  refine ⟨∫ g, Ad g a ∂μ, ModelCorollaries.Statement.IsIrreducible.schur h _ fun x => ?_, ?_⟩
  · have : Ad x (∫ g, Ad g a ∂μ) = ∫ g, Ad g a ∂μ := by
      rw [← (Ad x).integral_comp_comm i, ← integral_mul_left_eq_self (fun g => Ad g a) x]; simp
    have := congrArg (D ρ · * mat ρ x) this
    rw [D_Ad, Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one] at this
    exact this.symm
  · refine (((traceLinearMap _ ℝ ℂ).toContinuousLinearMap.comp (D ρ)).integral_comp_comm i).symm.trans ?_
    have (g : Γ) : (D ρ (Ad g a)).trace = (D ρ a).trace := by rw [D_Ad, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
    simp [this]

theorem form {B : ComplexSquareMatrix₆ d} (h : ∀ x, (ρ x).1ᵀ * B * (ρ x).1 ∈ ℂ ∙ B) (a : Alg Γ) : (D ρ a)ᵀ * B + B * D ρ a ∈ ℂ ∙ B := by
  have k : HasDerivAt (fun t : ℝ => mat ρ (Exp (t • a))) (D ρ a) 0 := hasDerivAt_diff (cont ρ) a
  have l := ((((transposeLinearEquiv _ _ ℝ ℂ).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ k).mul_const B).mul k).tendsto_slope
  simp only [zero_smul, Exp_zero, map_one, Function.comp] at l
  simpa using! (ℂ ∙ B).closed_of_finiteDimensional.mem_of_tendsto l (.of_forall fun t => (ℂ ∙ B).smul_of_tower_mem _ (sub_mem (h _) (h _)))

def W : Submodule ℂ (ComplexSquareMatrix₆ d) := Submodule.span ℂ (insert 1 (Set.range (D ρ)))
theorem one_mem : 1 ∈ W ρ := Submodule.subset_span (.inl rfl)
theorem D_mem (a) : D ρ a ∈ W ρ := Submodule.subset_span (.inr ⟨a, rfl⟩)
variable {ρ} in
theorem W_map {S : Submodule ℂ (ComplexSquareMatrix₆ d)} (f : ComplexSquareMatrix₆ d →ₗ[ℂ] ComplexSquareMatrix₆ d) (o : f 1 ∈ S) (h : ∀ a, f (D ρ a) ∈ S) : ∀ X ∈ W ρ, f X ∈ S :=
  (Submodule.span_le (p := S.comap f)).2 (Set.insert_subset o (Set.range_subset_iff.2 h))
variable {ρ} in
theorem W_form {X : ComplexSquareMatrix₆ d} (m : X ∈ W ρ) : ∃ a b, ∃ c : ℂ, X = D ρ a + Complex.I • D ρ b + c • 1 := by
  induction m using Submodule.span_induction with
  | mem x h => rcases h with rfl | ⟨a, rfl⟩; exacts [⟨0, 0, 1, by simp⟩, ⟨a, 0, 0, by simp⟩]
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add x y _ _ h k =>
    obtain ⟨⟨a, b, c, rfl⟩, a', b', c', rfl⟩ := And.intro h k
    exact ⟨a + a', b + b', c + c', by simp only [map_add]; module⟩
  | smul z x _ h =>
    obtain ⟨a, b, c, rfl⟩ := h
    refine ⟨z.re • a - z.im • b, z.im • a + z.re • b, z * c, ?_⟩
    simp only [map_add, map_sub, D_smul]
    match_scalars <;> simp [Complex.ext_iff]
theorem star_form (a b) (c : ℂ) : (D ρ a + Complex.I • D ρ b + c • 1)ᴴ = -D ρ a + Complex.I • D ρ b + conj c • 1 := by
  simp [conjTranspose_add, conjTranspose_smul, D_star]

theorem starLie : StarLie (W ρ) := by
  refine ⟨one_mem ρ, fun X m => ⟨?_, W_map (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X) (by simp) fun b =>
    W_map (LinearMap.mulRight ℂ (D ρ b) - LinearMap.mulLeft ℂ (D ρ b)) (by simp) (fun a => by simpa [D_lie] using D_mem ρ ⁅a, b⁆) X m⟩⟩
  obtain ⟨a, b, c, rfl⟩ := W_form m
  exact star_form ρ a b c ▸ add_mem (add_mem (neg_mem (D_mem ρ a)) (Submodule.smul_mem _ _ (D_mem ρ b))) (Submodule.smul_mem _ _ (one_mem ρ))

theorem exps (h : Irr ρ) : Exps (W ρ) ρ.1.range := fun X m s t => by
  obtain ⟨a, b, c, e⟩ := W_form m
  obtain ⟨z, ⟨w, k⟩, l⟩ := exists_scalar ρ h a
  have e' : X = D ρ (a - z) + (w + (c - conj c) / 2) • 1 := by
    have := e ▸ star_form ρ a b c
    rw [map_sub, k]
    linear_combination (norm := module) (2⁻¹ : ℂ) • (e - this + s)
  have := congr(trace $e')
  rw [t, map_sub, trace_add, trace_sub, l, sub_self, zero_add, trace_smul, trace_one, eq_comm, smul_eq_zero_iff_left (by simpa using h.1.ne')] at this
  exact ⟨_, ⟨Exp (a - z), rfl⟩, by rw [e', this, zero_smul, add_zero]; exact D_exp ρ _⟩
end lie
open lie

theorem s_lie : SatoTateComponents.ForLie fun Γ _ _ _ => St_lie Γ := fun Γ _ _ _ _ _ _ d ρ h => by
  refine ⟨W ρ, starLie ρ, fun x => W_map (LinearMap.mulRight ℂ (star (ρ x).1) ∘ₗ LinearMap.mulLeft ℂ (ρ x).1) (by simpa using one_mem ρ) fun a => ?_, exps ρ h,
    fun k => ⟨starLie ρ, k.1, fun V st => k.2 V fun y => ?_⟩, fun k y m => ?_,
    fun B k => W_map (LinearMap.mulRight ℂ B ∘ₗ (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap + LinearMap.mulLeft ℂ B) ?_ (form ρ k)⟩
  · have := D_mem ρ (GaussianFoundations.Lie.Ad x a)
    rwa [D_Ad, mat_inv] at this
  · exact mem_alg ρ {
      carrier := {M | ∀ x ∈ V, M *ᵥ x ∈ V}
      mul_mem' := fun a b x m => by rw [← mulVec_mulVec]; exact a _ (b x m)
      add_mem' := fun a b x m => by rw [add_mulVec]; exact add_mem (a x m) (b x m)
      algebraMap_mem' := fun c x m => by simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec] using V.smul_mem c m } (fun a => st ⟨_, D_mem ρ a⟩) y y.2
  · have e (X : ComplexSquareMatrix₆ d) : X ∈ (⊥ : Subalgebra ℂ (ComplexSquareMatrix₆ d)) ↔ Scalar X := by simp [Algebra.mem_bot, Scalar, Algebra.algebraMap_eq_smul_one, eq_comm]
    exact (e _).1 (mem_alg ρ ⊥ (fun a => (e _).2 (k _ (D_mem ρ a))) y m)
  · simpa using add_mem (Submodule.mem_span_singleton_self B) (Submodule.mem_span_singleton_self B)

end GeneralLinearForms.Link.SatoTateGroupIdentification
