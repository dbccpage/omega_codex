import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace Arakelov.Hodge
open Module ComplexConjugate

class Plane (E : Type) extends NormedAddCommGroup E, NormedSpace ℂ E, Module.Finite ℂ E

instance {σ : Type} [Fintype σ] : Plane (σ → ℂ) where

variable {E E' E'' : Type} [Plane E] [Plane E'] [Plane E'']

instance instFiniteComplexContinuousLinearMapRealId : Module.Finite ℂ (E →L[ℝ] ℂ) := .of_restrictScalars_finite ℝ ..

variable (E) in
def Ext : Type := ExteriorAlgebra ℂ (E →L[ℝ] ℂ)

namespace Ext

instance instRing : Ring (Ext E) := inferInstanceAs (Ring (ExteriorAlgebra ..))
instance instAlgebraComplex : Algebra ℂ (Ext E) := inferInstanceAs (Algebra ℂ (ExteriorAlgebra ..))
instance : Module.Finite ℂ (Ext E) := .of_basis (M := ExteriorAlgebra ..) (finBasis ℂ (E →L[ℝ] ℂ)).ExteriorAlgebra

section
open scoped Matrix.Norms.Operator
instance : NormedRing (Ext E) := fast_instance% .induced _ _ _ (Algebra.leftMulMatrix_injective (finBasis ℂ (Ext E)))
instance : NormedAlgebra ℂ (Ext E) := ⟨(NormedAlgebra.induced ℂ _ _ (Algebra.leftMulMatrix (finBasis ℂ (Ext E)))).norm_smul_le⟩
end

def ι : (E →L[ℝ] ℂ) →ₗ[ℂ] Ext E := ExteriorAlgebra.ι ℂ

def map (L : E →L[ℝ] E') : Ext E' →ₐ[ℂ] Ext E := ExteriorAlgebra.map ⟨⟨(·.comp L), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def const : Ext E →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv

def contract (v : E) : Module.End ℂ (Ext E) := CliffordAlgebra.contractLeft (Q := 0) (⟨⟨(· v), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Dual ℂ (E →L[ℝ] ℂ))

variable (w w' : E →L[ℝ] ℂ) (a b : Ext E) (v : E) (L : E' →L[ℝ] E)

@[simp] theorem ι_sq : ι w * ι w = 0 := ExteriorAlgebra.ι_sq_zero w
@[simp] theorem map_ι : map L (ι w) = ι (w.comp L) := ExteriorAlgebra.map_apply_ι ..
@[simp] theorem const_ι : const (ι w) = 0 := ExteriorAlgebra.lift_ι_apply ..
@[simp] theorem contract_one : contract v 1 = 0 := CliffordAlgebra.contractLeft_one ..
@[simp] theorem contract_ι_mul : contract v (ι w * a) = w v • a - ι w * contract v a := CliffordAlgebra.contractLeft_ι_mul ..

@[elab_as_elim, induction_eliminator] theorem induction {P : Ext E → Prop} (one : ∀ c : ℂ, P (c • 1)) (add : ∀ a b, P a → P b → P (a + b))
    (ι_mul : ∀ w a, P a → P (ι w * a)) (a) : P a :=
  CliffordAlgebra.left_induction _ (P := P) (fun c => (congrArg P (Algebra.algebraMap_eq_smul_one c)).mpr (one c)) add (fun a w => ι_mul w a) a

theorem exists_bar : ∃ f : Ext E →+* Ext E, (∀ (c : ℂ) a, f (c • a) = conj c • f a) ∧ ∀ w, f (ι w) = ι (Complex.conjCLE.toContinuousLinearMap.comp w) := by
  let A : Algebra ℂ (Ext E) := .compHom _ (starRingEnd ℂ)
  obtain ⟨g, h⟩ : ∃ g : @LinearMap ℂ ℂ _ _ (.id ℂ) (E →L[ℝ] ℂ) (Ext E) _ _ _ A.toModule, ∀ w, g w = ι (Complex.conjCLE.toContinuousLinearMap.comp w) :=
    ⟨@LinearMap.mk _ _ _ _ _ _ _ _ _ _ A.toModule ⟨fun w => ι (Complex.conjCLE.toContinuousLinearMap.comp w), by simp⟩
      fun c w => (congrArg ι (by ext; simp)).trans (ι.map_smul (conj c) (Complex.conjCLE.toContinuousLinearMap.comp w)), fun _ => rfl⟩
  let f := @ExteriorAlgebra.lift ℂ _ _ _ _ (Ext E) _ A ⟨g, by simp [h]⟩
  exact ⟨f.toRingHom, fun c a => (congrArg f (Algebra.smul_def (A := ExteriorAlgebra ..) c a)).trans ((f.map_mul' ..).trans
    ((congrArg (· * f a) (f.commutes c)).trans (@Algebra.smul_def _ _ _ _ instAlgebraComplex (conj c) (f a)).symm)), fun w => (@ExteriorAlgebra.lift_ι_apply ℂ _ _ _ _ (Ext E) _ A ..).trans (h w)⟩

attribute [irreducible] ι map const contract

def bar : Ext E →ₗ⋆[ℂ] Ext E := ⟨exists_bar.choose.toAddMonoidHom.toAddHom, exists_bar.choose_spec.1⟩

@[simp] theorem bar_one : bar (1 : Ext E) = 1 := RingHom.map_one _
@[simp] theorem bar_mul : bar (a * b) = bar a * bar b := RingHom.map_mul ..
@[simp] theorem bar_ι : bar (ι w) = ι (Complex.conjCLE.toContinuousLinearMap.comp w) := exists_bar.choose_spec.2 w

@[simp] theorem bar_bar : bar (bar a) = a := by induction a <;> simp_all; congr 2; ext; simp

@[simp] theorem map_map (M : E'' →L[ℝ] E') : map M (map L a) = map (L.comp M) a := by induction a <;> simp_all; rfl
@[simp] theorem map_id : map (.id ℝ E) a = a := by induction a <;> simp_all
@[simp] theorem const_map : const (map L a) = const a := by induction a <;> simp_all
theorem map_zero_eq : map (0 : E' →L[ℝ] E) a = const a • 1 := by induction a <;> simp_all [add_smul]
@[simp] theorem map_bar : map L (bar a) = bar (map L a) := by induction a <;> simp_all; rfl
@[simp] theorem contract_map (v) : contract v (map L a) = map L (contract (L v) a) := by induction a <;> simp_all

def scale (z : ℂ) : Ext E →ₐ[ℂ] Ext E := map (z • .id ℝ E)

theorem scale_ι (t : ℝ) : scale t (ι w) = (t : ℂ) • ι w := by rw [scale, map_ι, ← map_smul]; congr 1; ext; simp
@[simp] theorem par_ι : scale (-1) (ι w) = -ι w := by simpa using scale_ι w (-1)
@[simp] theorem scale_scale (z z') : scale z (scale z' a) = scale (z' * z) a := by rw [scale, scale, map_map]; congr 2; ext; simp [mul_smul]
@[simp] theorem scale_one : scale 1 a = a := by simp [scale]

theorem map_scale {z : ℂ} {z'} (h : ∀ v, L (z' • v) = z • L v) : map L (scale z a) = scale z' (map L a) := by simp only [scale, map_map]; congr 2; ext; simp [h]

theorem ι_swap : ι w * ι w' = -(ι w' * ι w) := eq_neg_of_add_eq_zero_right (by have := ι_sq (w + w'); simpa [add_mul, mul_add] using this)

theorem ι_mul : ι w * a = scale (-1) a * ι w := by
  induction a with
  | ι_mul w' a ih => rw [← mul_assoc, ι_swap, neg_mul, mul_assoc, ih]; simp [mul_assoc]
  | _ => simp_all [mul_add, add_mul]

theorem contract_mul : contract v (a * b) = contract v a * b + scale (-1) a * contract v b := by
  induction a <;> simp_all [mul_assoc, add_mul, sub_mul, mul_add] <;> abel

def pair : List E → Ext E →ₗ[ℂ] ℂ
  | [] => const.toLinearMap
  | v :: l => pair l ∘ₗ contract v

@[simp] theorem pair_nil : pair [] a = const a := rfl
@[simp] theorem pair_cons (l) : pair (v :: l) a = pair l (contract v a) := rfl
@[simp] theorem pair_map (l) : pair l (map L a) = pair (l.map L) a := by induction l generalizing a <;> simp_all

@[simp] theorem pair_bar (l) : pair l (bar a) = conj (pair l a) := by
  induction l generalizing a with
  | nil => induction a <;> simp_all
  | cons v l ih => rw [pair_cons, pair_cons, ← ih]; congr 1; induction a <;> simp_all

theorem pair_scale (t : ℝ) (l) : pair l (scale t a) = t ^ l.length * pair l a := by
  induction l generalizing a with
  | nil => simp [scale]
  | cons v l ih =>
    have : contract v (scale t a) = (t : ℂ) • scale t (contract v a) := by induction a <;> simp_all [scale_ι, smul_sub, -Complex.coe_smul]
    simp [this, ih, -Complex.coe_smul]; ring

def null (T : Set E) : Submodule ℂ (Ext E) := ⨅ (l : List E) (_ : ∀ v ∈ l, v ∈ T), (pair l).ker

variable {a} {T : Set E}

theorem mem_null : a ∈ null T ↔ ∀ l, (∀ v ∈ l, v ∈ T) → pair l a = 0 := by simp [null]

theorem map_null {T'} (h : a ∈ null T) (k : Set.MapsTo L T' T) : map L a ∈ null T' :=
  mem_null.2 fun l m => (pair_map ..).trans (mem_null.1 h _ (List.forall_mem_map.2 fun v n => k (m v n)))

theorem mul_null (h : a ∈ null T) : a * b ∈ null T ∧ b * a ∈ null T := by
  simp only [mem_null, ← forall_and] at h ⊢
  intro l m
  induction l generalizing a b with
  | nil => simpa using ⟨.inl (h [] m), .inr (h [] m)⟩
  | cons v l ih =>
    rw [List.forall_mem_cons] at m
    simp [contract_mul, ih _ h m.2, fun b => ih (a := contract v a) b (fun l k => h (v :: l) (List.forall_mem_cons.2 ⟨m.1, k⟩)) m.2,
      fun b => ih (a := scale (-1) a) b (fun l k => by simpa [h l k] using pair_scale a (-1) l) m.2]

end Ext
end Arakelov.Hodge
