import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.CrystallineInclusion
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Mathlib.RingTheory.Flat.Basic

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped TensorProduct
open PadicHodge PadicHodge.G PadicHodge.W ArtinSoluble.P Filter Topology

namespace ArtinGaloisProofs.CrystallineDeRhamInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

instance algZD : Algebra ℤ_[p] (BdRPlus p) := ((aD p).comp (algebraMap ℤ_[p] (Ainf p))).toAlgebra

instance isScalarTower_padicInt_bdRPlus : IsScalarTower ℤ_[p] ℚ_[p] (BdRPlus p) :=
  IsScalarTower.of_algebraMap_eq fun a => (qD_eq_aD_algebraMap a).symm

def ιD : BdRPlus p →ₐ[ℤ_[p]] BdR p where
  toRingHom := dD p
  commutes' _ := rfl

theorem ιD_inj : Function.Injective (ιD (p := p)) := dD_injective

def σP (g : Γ p) : BdRPlus p →ₐ[ℤ_[p]] BdRPlus p where
  toRingHom := σDp g
  commutes' a := dD_injective (by
    change dD p (σDp g _) = dD p _
    rw [← sD_d]
    change σD g (ιD (algebraMap ℤ_[p] (BdRPlus p) a)) = ιD (algebraMap ℤ_[p] (BdRPlus p) a)
    rw [AlgHom.commutes, AlgHom.commutes])

theorem σP_ι (g : Γ p) (x : BdRPlus p) : σD g (ιD x) = ιD (σP g x) := sD_d g x

instance flat_padicInt_algClosure : Module.Flat ℤ_[p] (Qp p) := inferInstance

theorem cmap_injective₂ {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B']
    (f : B →ₐ[ℤ_[p]] B') (hf : Function.Injective f) : Function.Injective (coeffTensorMap (Qp p) f) := by
  have := Module.Flat.lTensor_preserves_injective_linearMap (M := Qp p) f.toLinearMap hf
  exact this

def jQ : Qp p ⊗[ℤ_[p]] Bcris p →ₐ[Qp p] BdRScalarExtension p := coeffTensorMap (Qp p) BcrisToBdR
def pQ : Qp p ⊗[ℤ_[p]] BdRPlus p →ₐ[Qp p] BdRScalarExtension p := coeffTensorMap (Qp p) ιD

theorem jQ_injective : Function.Injective (jQ (p := p)) := cmap_injective₂ _ JB_injective₂
theorem pQ_injective : Function.Injective (pQ (p := p)) := cmap_injective₂ _ ιD_inj

theorem tmap_cmap_comm {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B']
    (f : B →ₐ[ℤ_[p]] B') (u : B →ₐ[ℤ_[p]] B) (u' : B' →ₐ[ℤ_[p]] B') (h : ∀ x, u' (f x) = f (u x))
    (x : Qp p ⊗[ℤ_[p]] B) : algClosureTensorMap u' (coeffTensorMap (Qp p) f x) = coeffTensorMap (Qp p) f (algClosureTensorMap u x) := by
  induction x with
  | zero => simp
  | tmul a b => simp [algClosureTensorMap, coeffTensorMap, h]
  | add x y hx hy => simp [map_add, hx, hy]

theorem jQ_equivariant (g : Γ p) (x : Qp p ⊗[ℤ_[p]] Bcris p) : algClosureTensorMap (σD g) (jQ x) = jQ (algClosureTensorMap (σB g) x) :=
  tmap_cmap_comm BcrisToBdR (σB g) (σD g) (fun y => (JB_equivariant g y).symm) x

theorem pQ_equivariant (g : Γ p) (x : Qp p ⊗[ℤ_[p]] BdRPlus p) : algClosureTensorMap (σD g) (pQ x) = pQ (algClosureTensorMap (σP g) x) :=
  tmap_cmap_comm ιD (σP g) (σD g) (σP_ι g) x

theorem fix_tens {x : Qp p ⊗[ℤ_[p]] Bcris p} :
    coeffTensorMap (Qp p) (φB (p := p)) x = x ↔ x ∈ LinearMap.range ((BeM p).subtype.lTensor (Qp p)) := by
  have he := Module.Flat.lTensor_exact (Qp p)
    (LinearMap.exact_subtype_ker_map ((φB (p := p)).toLinearMap - LinearMap.id))
  have e : ((φB (p := p)).toLinearMap - LinearMap.id).lTensor (Qp p) x = coeffTensorMap (Qp p) φB x - x := by
    induction x with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, TensorProduct.tmul_sub]
    | add x y hx hy => rw [map_add, hx, hy, map_add]; abel
  rw [← sub_eq_zero, ← e]
  exact he x

theorem fix_of {b : Bcris p} (h : φB b = b) (a : Qp p) :
    coeffTensorMap (Qp p) (φB (p := p)) (a ⊗ₜ b) = a ⊗ₜ b := by simp [coeffTensorMap, h]

def evP (δ : Γ p) : Qp p ⊗[ℤ_[p]] BdRPlus p →ₐ[ℤ_[p]] BdRPlus p :=
  Algebra.TensorProduct.productMap
    { toRingHom := (fD p).comp (δ : Qp p →+* Qp p), commutes' := fun a => by
        change fD p (δ (algebraMap ℤ_[p] (Qp p) a)) = _
        rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), AlgEquiv.commutes,
          ← IsScalarTower.algebraMap_apply]
        exact algClosureToBdRPlus_padicInt a }
    (AlgHom.id _ _)

theorem evP_tmul (δ : Γ p) (a : Qp p) (b : BdRPlus p) : evP δ (a ⊗ₜ b) = fD p (δ a) * b := rfl

theorem evP_smul (δ : Γ p) (a : Qp p) (x : Qp p ⊗[ℤ_[p]] BdRPlus p) :
    evP δ (a • x) = fD p (δ a) * evP δ x := by
  induction x with
  | zero => simp
  | tmul b y => rw [TensorProduct.smul_tmul', evP_tmul, evP_tmul, smul_eq_mul, map_mul, map_mul, mul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]

theorem evP_tmap_galois (δ g : Γ p) (x : Qp p ⊗[ℤ_[p]] BdRPlus p) :
    evP δ (algClosureTensorMap (σP g) x) = σDp g (evP (g⁻¹ * δ) x) := by
  induction x with
  | zero => simp
  | tmul a b =>
    rw [evP_tmul, map_mul, galois_algClosureToBdRPlus]
    simp only [algClosureTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, evP_tmul]
    rw [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply g, mul_inv_cancel, AlgEquiv.one_apply]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem exists_open_subgroup_evP_mul_eq (x : Qp p ⊗[ℤ_[p]] BdRPlus p) (δ : Γ p) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ u ∈ U, evP (u * δ) x = evP δ x := by
  induction x with
  | zero => exact ⟨⊤, isOpen_univ, fun u _ => by simp⟩
  | tmul a b =>
    have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {δ a}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    obtain ⟨U, hU, h⟩ := open_fix (IntermediateField.adjoin ℚ_[p] {δ a})
    exact ⟨U, hU, fun u hu => by
      rw [evP_tmul, evP_tmul, AlgEquiv.mul_apply, h u hu _ (IntermediateField.mem_adjoin_simple_self _ _)]⟩
  | add x y hx hy =>
    obtain ⟨U, hU, h⟩ := hx
    obtain ⟨V, hV, h'⟩ := hy
    exact ⟨U ⊓ V, hU.inter hV, fun u hu => by rw [map_add, map_add, h u hu.1, h' u hu.2]⟩

end
end ArtinGaloisProofs.CrystallineDeRhamInclusion
