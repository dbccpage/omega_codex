import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NoncommRing

namespace GaussianCohomology
open Function Submodule Module

class RegularRing (R : Type*) [Ring R] : Prop where
  regular (x : R) : ∃ y, x * y * x = x

instance (priority := 80) (R : Type*) [DivisionRing R] : RegularRing R := ⟨fun x => ⟨x⁻¹, by simp⟩⟩

instance {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, RegularRing (R i)] : RegularRing (∀ i, R i) := ⟨fun x => by
  choose y h using fun i => RegularRing.regular (x i)
  exact ⟨y, funext h⟩⟩

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem quasi_of_sub {f : M →ₗ[R] N} (g : N →ₗ[R] M)
    (h : ∃ s : N →ₗ[R] M, ∀ x, (f - f ∘ₗ g ∘ₗ f) (s ((f - f ∘ₗ g ∘ₗ f) x)) = (f - f ∘ₗ g ∘ₗ f) x) : ∃ g : N →ₗ[R] M, ∀ x, f (g (f x)) = f x := by
  obtain ⟨s, h⟩ := h
  refine ⟨g + (.id - g ∘ₗ f) ∘ₗ s ∘ₗ (.id - f ∘ₗ g), fun x => ?_⟩
  have := h x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at this ⊢
  rw [map_add, map_sub, this]; abel

variable [RegularRing R]

instance : RegularRing Rᵐᵒᵖ := ⟨fun x => let ⟨y, h⟩ := RegularRing.regular x.unop; ⟨.op y, MulOpposite.unop_injective (by simpa [mul_assoc] using h)⟩⟩

theorem exists_functional [Projective R M] (v : M) : ∃ φ : M →ₗ[R] R, φ v • v = v := by
  have key (s : Finset M) : ∀ w : M →₀ R, (∀ i ∉ s, w i = 0) → ∃ φ : (M →₀ R) →ₗ[R] R, φ w • w = w := by
    induction s using Finset.cons_induction with
    | empty => exact fun w h => ⟨0, by ext; simp [h]⟩
    | cons i s _ ih =>
      intro w h
      obtain ⟨y, r⟩ := RegularRing.regular (w i)
      obtain ⟨φ, e⟩ := ih (w - (w i * y) • w) fun j n => by
        by_cases e : j = i
        · simp [e, r]
        · simp [h j (by simp [e, n])]
      let ψ : (M →₀ R) →ₗ[R] R := (Finsupp.lapply i).smulRight y
      refine ⟨ψ + (φ ∘ₗ (.id - ψ.smulRight w)).smulRight (1 - w i * y), ?_⟩
      change (w i * y + φ (w - (w i * y) • w) * (1 - w i * y)) • w = w
      rw [add_smul, mul_smul (φ _), sub_smul, one_smul, e]; abel
  obtain ⟨s, h⟩ := Projective.out (R := R) (P := M)
  obtain ⟨φ, e⟩ := key (s v).support (s v) (by simp)
  exact ⟨φ ∘ₗ s, h.injective (by simpa using e)⟩

theorem exists_retraction_of_fg [Projective R M] {A : Submodule R M} (h : A.FG) : ∃ p : M →ₗ[R] M, (∀ x, p x ∈ A) ∧ ∀ x ∈ A, p x = x := by
  induction A, h using fg_sup_span_induction with
  | bot => exact ⟨0, by simp⟩
  | sup A v _ ih =>
    obtain ⟨p, m, e⟩ := ih
    obtain ⟨φ, r⟩ := exists_functional (R := R) (v - p v)
    refine ⟨p + (φ ∘ₗ (.id - p)).smulRight (v - p v), fun x => add_mem (mem_sup_left (m x))
      (smul_mem _ _ (sub_mem (mem_sup_right (mem_span_singleton_self v)) (mem_sup_left (m v)))), ?_⟩
    refine sup_le (c := LinearMap.eqLocus (p + (φ ∘ₗ (.id - p)).smulRight (v - p v)) .id) (fun x h => by simp [e x h]) ((span_singleton_le_iff_mem ..).2 ?_)
    change p v + φ (v - p v) • (v - p v) = v
    rw [r]; abel

theorem exists_retraction [Projective R M] (A : Submodule R M) [h : Module.Finite R A] : ∃ p : M →ₗ[R] A, ∀ x : A, p x = x :=
  let ⟨p, m, e⟩ := exists_retraction_of_fg (Module.Finite.iff_fg.1 h); ⟨p.codRestrict A m, fun x => Subtype.ext (e x x.2)⟩

theorem exists_complement [Projective R M] (A : Submodule R M) [Module.Finite R A] : ∃ B, IsCompl A B :=
  let ⟨_, h⟩ := exists_retraction A; ⟨_, LinearMap.isCompl_of_proj h⟩

instance (priority := 80) projective_submodule [Projective R M] (A : Submodule R M) [Module.Finite R A] : Projective R A :=
  let ⟨p, h⟩ := exists_retraction A; .of_split A.subtype p (LinearMap.ext h)

instance (priority := 80) projective_quotient [Projective R M] (A : Submodule R M) [Module.Finite R A] : Projective R (M ⧸ A) := by
  obtain ⟨p, h⟩ := exists_retraction A
  exact .of_split (A.liftQ (.id - A.subtype ∘ₗ p) fun x m => by simp [h ⟨x, m⟩]) A.mkQ (by ext; simp)

theorem exists_quasi [Module.Finite R M] [Projective R N] (f : M →ₗ[R] N) : ∃ g : N →ₗ[R] M, ∀ x, f (g (f x)) = f x := by
  obtain ⟨p, h⟩ := exists_retraction f.range
  obtain ⟨g, e⟩ := projective_lifting_property f.rangeRestrict p f.surjective_rangeRestrict
  exact ⟨g, fun x => congr($(congr($e (f x)).trans (h ⟨_, x, rfl⟩)).1)⟩

instance (priority := 80) finite_ker [Module.Finite R M] [Projective R N] (f : M →ₗ[R] N) : Module.Finite R f.ker := by
  obtain ⟨g, h⟩ := exists_quasi f
  exact .of_surjective (M := M) ((LinearMap.id - g ∘ₗ f).codRestrict f.ker (by simp [h])) fun x => ⟨x, Subtype.ext (show x.1 - g (f x) = x by simp)⟩

theorem exists_leftInverse [Module.Finite R M] [Projective R N] (f : M →ₗ[R] N) (i : Injective f) : ∃ g : N →ₗ[R] M, g ∘ₗ f = .id :=
  (exists_quasi f).imp fun _ h => LinearMap.ext fun x => i (h x)

theorem projective_of_injective [Module.Finite R M] [Projective R N] (f : M →ₗ[R] N) (i : Injective f) : Projective R M :=
  let ⟨g, h⟩ := exists_leftInverse f i; .of_split f g h

instance (priority := 80) finite_comap [Module.Finite R M] [Projective R N] (f : M →ₗ[R] N) (A : Submodule R N) [Module.Finite R A] :
    Module.Finite R (A.comap f) := by
  rw [← A.ker_mkQ, ← LinearMap.ker_comp]; infer_instance

instance (priority := 80) finite_inf [Projective R M] (A B : Submodule R M) [Module.Finite R A] [Module.Finite R B] : Module.Finite R ↥(A ⊓ B) := by
  rw [← map_comap_subtype]; infer_instance

instance [Module.Finite R M] [Projective R M] : RegularRing (Module.End R M) := ⟨fun f => (exists_quasi f).imp fun _ => LinearMap.ext⟩

theorem exists_quasi_matrix {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ R) : ∃ B : Matrix κ ι R, A * B * A = A := by
  classical
  obtain ⟨g, h⟩ := exists_quasi A.vecMulLinear
  obtain ⟨B, rfl⟩ := Matrix.toLinearMapRight'.surjective g
  exact ⟨B, Matrix.ext_iff_vecMul.2 fun v => by simpa [Matrix.mul_assoc] using h v⟩

end GaussianCohomology
