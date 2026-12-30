import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.TensorIsField

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

theorem isFunField_of_isConstantBaseChange (k K : Type) [Field k] [Field K] [Algebra k K] (Q : ℕ) (F : Type)
    [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) : B.IsFunField (AlgebraicClosure k) F := by
  letI : Algebra k F := ((algebraMap (AlgebraicClosure k) F).comp (algebraMap k _)).toAlgebra
  haveI : IsScalarTower k (AlgebraicClosure k) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : K →ₐ[k] F := { ι with commutes' := fun a => h.1 a }
  exact ConstantExtensionFunctionField.funField (ka := k) (E := K) (E₁ := K) (c := k) hK f h.2.1


open scoped TensorProduct

def ConstantTensorMap (k K : Type) [Field k] [Field K] [Algebra k K] (F : Type)
    [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
    (h1 : ∀ a : k, ι (algebraMap k K a) = algebraMap (AlgebraicClosure k) F (algebraMap k _ a)) :
    AlgebraicClosure k ⊗[k] K →+* F :=
  letI : Algebra k F := ((algebraMap (AlgebraicClosure k) F).comp (algebraMap k _)).toAlgebra
  haveI : IsScalarTower k (AlgebraicClosure k) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  (Algebra.TensorProduct.lift (Algebra.ofId (AlgebraicClosure k) F)
    ({ ι with commutes' := fun a => h1 a } : K →ₐ[k] F) (fun _ _ => Commute.all _ _)).toRingHom

theorem constantTensorMap_tmul (k K : Type) [Field k] [Field K] [Algebra k K] (F : Type)
    [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
    (h1 : ∀ a : k, ι (algebraMap k K a) = algebraMap (AlgebraicClosure k) F (algebraMap k _ a))
    (a : AlgebraicClosure k) (x : K) :
    ConstantTensorMap k K F ι h1 (a ⊗ₜ x) = algebraMap (AlgebraicClosure k) F a * ι x := by
  simp [ConstantTensorMap, Algebra.TensorProduct.lift_tmul]

theorem constantTensorMap_bij (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ)
    (F : Type) [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
    (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) :
    Function.Bijective (ConstantTensorMap k K F ι h.1) := by
  refine ⟨?_, ?_⟩
  · letI : Field (AlgebraicClosure k ⊗[k] K) := (ConstantTensorIsField.isField hK.2.2).toField
    exact (ConstantTensorMap k K F ι h.1).injective
  · intro y
    have hy : y ∈ Algebra.adjoin (AlgebraicClosure k) (Set.range ι) := by
      rw [h.2.1]; exact Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨b, rfl⟩ := hz
      exact ⟨1 ⊗ₜ b, by rw [constantTensorMap_tmul, map_one, one_mul]⟩
    | algebraMap a => exact ⟨a ⊗ₜ 1, by rw [constantTensorMap_tmul, map_one, mul_one]⟩
    | add y z _ _ hy hz =>
      obtain ⟨u, rfl⟩ := hy; obtain ⟨w, rfl⟩ := hz; exact ⟨u + w, map_add _ _ _⟩
    | mul y z _ _ hy hz =>
      obtain ⟨u, rfl⟩ := hy; obtain ⟨w, rfl⟩ := hz; exact ⟨u * w, map_mul _ _ _⟩


def ConstantExtensionAut (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ)
    (F : Type) [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
    (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s)
    (γ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) : F ≃+* F :=
  let e := RingEquiv.ofBijective _ (constantTensorMap_bij k K Q F ι s hK h)
  e.symm.trans ((Algebra.TensorProduct.congr γ (AlgEquiv.refl (R := k) (A₁ := K))).toRingEquiv.trans e)

theorem constantExtensionAut_tmul (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ)
    (F : Type) [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
    (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s)
    (γ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (a : AlgebraicClosure k) (x : K) :
    ConstantExtensionAut k K Q F ι s hK h γ (algebraMap (AlgebraicClosure k) F a * ι x) =
      algebraMap (AlgebraicClosure k) F (γ a) * ι x := by
  have e1 : algebraMap (AlgebraicClosure k) F a * ι x = ConstantTensorMap k K F ι h.1 (a ⊗ₜ x) :=
    (constantTensorMap_tmul k K F ι h.1 a x).symm
  rw [e1]
  unfold ConstantExtensionAut
  simp only [RingEquiv.trans_apply]
  rw [show (RingEquiv.ofBijective _ (constantTensorMap_bij k K Q F ι s hK h)).symm
      (ConstantTensorMap k K F ι h.1 (a ⊗ₜ x)) = a ⊗ₜ x from
    (RingEquiv.ofBijective _ (constantTensorMap_bij k K Q F ι s hK h)).symm_apply_apply (a ⊗ₜ x)]
  simp [constantTensorMap_tmul]

theorem constantExtensionAut_iota (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ)
    (F : Type) [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
    (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s)
    (γ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (x : K) :
    ConstantExtensionAut k K Q F ι s hK h γ (ι x) = ι x := by
  have := constantExtensionAut_tmul k K Q F ι s hK h γ 1 x
  simpa using this

theorem constantExtensionAut_const (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ)
    (F : Type) [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
    (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s)
    (γ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (a : AlgebraicClosure k) :
    ConstantExtensionAut k K Q F ι s hK h γ (algebraMap (AlgebraicClosure k) F a) =
      algebraMap (AlgebraicClosure k) F (γ a) := by
  have := constantExtensionAut_tmul k K Q F ι s hK h γ a 1
  simpa using this


def ConstantExtensionKAut (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ)
    (F : Type) [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
    (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s)
    (γ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) : B.ConstantPreservingAut₃ (AlgebraicClosure k) F :=
  ⟨ConstantExtensionAut k K Q F ι s hK h γ, fun c => ⟨γ c, constantExtensionAut_const k K Q F ι s hK h γ c⟩,
    fun c => ⟨γ.symm c, by
      rw [RingEquiv.symm_apply_eq, constantExtensionAut_const, AlgEquiv.apply_symm_apply]⟩⟩

theorem constantExtensionKAut_symm_iota (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ)
    (F : Type) [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
    (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s)
    (γ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (x : K) :
    (ConstantExtensionKAut k K Q F ι s hK h γ).σ.symm (ι x) = ι x := by
  rw [RingEquiv.symm_apply_eq]; exact (constantExtensionAut_iota k K Q F ι s hK h γ x).symm

end ConstantBaseChange
end G
end PadicSections
