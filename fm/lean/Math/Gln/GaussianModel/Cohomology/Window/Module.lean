import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic

namespace GaussianCohomology
open Function TensorProduct

structure WindowAlgebraModule (k Λ B : Type) [CommRing k] [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] where
  carrier : Type
  [group : AddCommGroup carrier]
  [module : Module Λ carrier]
  [base : Module k carrier]
  [tower : IsScalarTower k Λ carrier]
  act : B →ₗ[k] carrier →ₗ[Λ] carrier
  act_one (v : carrier) : act 1 v = v
  act_mul (a b : B) (v : carrier) : act (a * b) v = act b (act a v)

namespace WindowAlgebraModule
attribute [instance] group module base tower
attribute [simp] act_one
variable {k Λ B B' : Type} [CommRing k] [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] {l m n : Type}

instance : CoeSort (WindowAlgebraModule k Λ B) Type := ⟨carrier⟩

variable (V V' : WindowAlgebraModule k Λ B)

def IsHom (f : V →ₗ[Λ] V') : Prop := ∀ b v, f (V.act b v) = V'.act b (f v)

def Stable (U : Submodule Λ V) : Prop := ∀ b, ∀ v ∈ U, V.act b v ∈ U

abbrev comap (φ : B' →ₐ[k] B) : WindowAlgebraModule k Λ B' where
  carrier := V
  act := V.act ∘ₗ φ.toLinearMap
  act_one := by simp
  act_mul := by simp [act_mul]

abbrev left (V : WindowAlgebraModule k Λ (B ⊗[k] B')) : WindowAlgebraModule k Λ B := V.comap Algebra.TensorProduct.includeLeft
abbrev right (V : WindowAlgebraModule k Λ (B ⊗[k] B')) : WindowAlgebraModule k Λ B' := V.comap Algebra.TensorProduct.includeRight

def actPi {ι : Type} (V : ι → WindowAlgebraModule k Λ B) : B →ₗ[k] (∀ i, V i) →ₗ[Λ] ∀ i, V i where
  toFun b := .pi fun i => (V i).act b ∘ₗ .proj i
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem actPi_apply {ι : Type} (V : ι → WindowAlgebraModule k Λ B) (b v i) : actPi V b v i = (V i).act b (v i) := rfl

abbrev pi {ι : Type} (V : ι → WindowAlgebraModule k Λ B) : WindowAlgebraModule k Λ B where
  carrier := ∀ i, V i
  act := actPi V
  act_one _ := by ext; simp
  act_mul _ _ _ := by ext; simp [act_mul]

abbrev pow (n : Type) : WindowAlgebraModule k Λ B := pi fun _ : n => V

variable (U : Submodule Λ V) (h : V.Stable U)

def actSub : B →ₗ[k] U →ₗ[Λ] U where
  toFun b := (V.act b).restrict (h b)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem val_actSub (b) (u : U) : (V.actSub U h b u).1 = V.act b u := rfl

abbrev sub : WindowAlgebraModule k Λ B where
  carrier := U
  act := V.actSub U h
  act_one _ := by ext; simp
  act_mul _ _ _ := by ext; simp [act_mul]

def actQuot : B →ₗ[k] (V ⧸ U) →ₗ[Λ] V ⧸ U where
  toFun b := U.mapQ U (V.act b) (h b)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem actQuot_mk (b) (v : V) : V.actQuot U h b (Submodule.Quotient.mk v) = Submodule.Quotient.mk (V.act b v) := rfl

abbrev quot : WindowAlgebraModule k Λ B where
  carrier := V ⧸ U
  act := V.actQuot U h
  act_one := U.mkQ_surjective.forall.2 (by simp)
  act_mul _ _ := U.mkQ_surjective.forall.2 (by simp [act_mul])

theorem isHom_subtype : (V.sub U h).IsHom V U.subtype := fun _ _ => rfl
theorem isHom_mkQ : V.IsHom (V.quot U h) U.mkQ := fun _ _ => rfl

variable {V V'} in
theorem IsHom.ker {f} (h : V.IsHom V' f) : V.Stable f.ker := fun b v e => by simp_all [IsHom]

variable {V V'} in
theorem IsHom.range {f} (h : V.IsHom V' f) : V'.Stable f.range := by rintro b _ ⟨v, rfl⟩; exact ⟨_, h b v⟩

def actSelf (ρ : B →ₐ[k] Λ) : B →ₗ[k] Λ →ₗ[Λ] Λ where
  toFun b := .mulRight Λ (ρ b)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem actSelf_apply (ρ : B →ₐ[k] Λ) (b v) : actSelf ρ b v = v * ρ b := rfl

abbrev self (ρ : B →ₐ[k] Λ) : WindowAlgebraModule k Λ B where
  carrier := Λ
  act := actSelf ρ
  act_one := by simp
  act_mul := by simp [mul_assoc]

theorem stable_span {ρ : B →ₐ[k] Λ} {t : Λ} (h : ∀ b, Commute t (ρ b)) : (self ρ).Stable (Λ ∙ t) := fun b v hv => by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hv
  exact Submodule.mem_span_singleton.2 ⟨r * ρ b, by simp [mul_assoc, (h b).eq]⟩

abbrev ideal (ρ : B →ₐ[k] Λ) (t : Λ) (h : ∀ b, Commute t (ρ b)) : WindowAlgebraModule k Λ B := (self ρ).sub (Λ ∙ t) (stable_span h)

variable [Fintype l] [Fintype m] (a : Matrix m n B)

def mat : (m → V) →ₗ[Λ] n → V := .pi fun j => ∑ i, V.act (a i j) ∘ₗ .proj i

theorem mat_apply (v : m → V) (j : n) : V.mat a v j = ∑ i, V.act (a i j) (v i) := by simp [mat]

theorem mat_mat (b : Matrix l m B) (v : l → V) : V.mat a (V.mat b v) = V.mat (b * a) v := by
  ext; simpa [mat_apply, Matrix.mul_apply, act_mul] using Finset.sum_comm

@[simp] theorem mat_zero : V.mat (0 : Matrix m n B) = 0 := LinearMap.ext fun _ => by ext; simp [mat_apply]

theorem mat_comap (φ : B' →ₐ[k] B) (a : Matrix m n B') : (V.comap φ).mat a = V.mat (a.map φ) := rfl

theorem mat_self (ρ : B →ₐ[k] Λ) (v : m → Λ) : (self ρ).mat a v = Matrix.vecMul v (a.map ρ) := by
  ext; simp [mat_apply, Matrix.vecMul, dotProduct]

variable {V V'} in
theorem IsHom.mat {f} (h : V.IsHom V' f) (v : m → V) (j : n) : f (V.mat a v j) = V'.mat a (fun i => f (v i)) j := by
  simp [mat_apply, h _ _]

theorem val_mat (v : m → U) (j : n) : ((V.sub U h).mat a v j).1 = V.mat a (fun i => v i) j := (V.isHom_subtype U h).mat ..

theorem mat_pi {ι : Type} (V : ι → WindowAlgebraModule k Λ B) (v : m → ∀ i, V i) (j : n) (i : ι) : (pi V).mat a v j i = (V i).mat a (fun p => v p i) j := by
  simp [mat_apply]

theorem act_tmul (V : WindowAlgebraModule k Λ (B ⊗[k] B')) (b : B) (b' : B') (v : V) : V.act (b ⊗ₜ 1) (V.act (1 ⊗ₜ b') v) = V.act (b ⊗ₜ b') v := by
  simp [← act_mul]

theorem act_tmul' (V : WindowAlgebraModule k Λ (B ⊗[k] B')) (b : B) (b' : B') (v : V) : V.act (1 ⊗ₜ b') (V.act (b ⊗ₜ 1) v) = V.act (b ⊗ₜ b') v := by
  simp [← act_mul]

theorem isHom_left (V : WindowAlgebraModule k Λ (B ⊗[k] B')) : (V.right.pow m).IsHom (V.right.pow n) (V.left.mat a) := fun b v => by
  ext; simp [mat_apply, act_tmul, act_tmul']

theorem isHom_right (V : WindowAlgebraModule k Λ (B' ⊗[k] B)) : (V.left.pow m).IsHom (V.left.pow n) (V.right.mat a) := fun b v => by
  ext; simp [mat_apply, act_tmul, act_tmul']

abbrev image (V : WindowAlgebraModule k Λ (B ⊗[k] B')) (a : Matrix m n B) : WindowAlgebraModule k Λ B' := (V.right.pow n).sub _ (V.isHom_left a).range

end WindowAlgebraModule
end GaussianCohomology
