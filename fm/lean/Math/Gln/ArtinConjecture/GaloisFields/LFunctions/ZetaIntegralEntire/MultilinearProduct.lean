import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.SummandLeftEquivariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder TensorProduct
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false

section gen
variable {M N₁ N₂ N₃ : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N₁] [Module ℝ N₁]
  [AddCommGroup N₂] [Module ℝ N₂] [AddCommGroup N₃] [Module ℝ N₃]

def multilinearProd {ι₁ ι₂ : Type} (b : N₁ →ₗ[ℝ] N₂ →ₗ[ℝ] N₃) (f : MultilinearMap ℝ (fun _ : ι₁ => M) N₁)
    (g : MultilinearMap ℝ (fun _ : ι₂ => M) N₂) : MultilinearMap ℝ (fun _ : ι₁ ⊕ ι₂ => M) N₃ :=
  (TensorProduct.lift b).compMultilinearMap (f.domCoprod g)

lemma multilinearProd_apply {ι₁ ι₂ : Type} (b : N₁ →ₗ[ℝ] N₂ →ₗ[ℝ] N₃) (f : MultilinearMap ℝ (fun _ : ι₁ => M) N₁)
    (g : MultilinearMap ℝ (fun _ : ι₂ => M) N₂) (w : ι₁ ⊕ ι₂ → M) :
    multilinearProd b f g w = b (f fun i => w (.inl i)) (g fun i => w (.inr i)) := by
  simp [multilinearProd, MultilinearMap.domCoprod_apply]

def tsumML {ι L : Type} [TopologicalSpace N₁] [IsTopologicalAddGroup N₁] [ContinuousConstSMul ℝ N₁] [T2Space N₁]
    (S : L → MultilinearMap ℝ (fun _ : ι => M) N₁) (hS : ∀ w, Summable fun l => S l w) :
    MultilinearMap ℝ (fun _ : ι => M) N₁ where
  toFun w := ∑' l, S l w
  map_update_add' w i x y := by
    simp only [MultilinearMap.map_update_add]
    exact (hS _).tsum_add (hS _)
  map_update_smul' w i c x := by
    simp only [MultilinearMap.map_update_smul]
    exact (hS _).tsum_const_smul c

lemma tsumML_apply {ι L : Type} [TopologicalSpace N₁] [IsTopologicalAddGroup N₁] [ContinuousConstSMul ℝ N₁] [T2Space N₁]
    (S : L → MultilinearMap ℝ (fun _ : ι => M) N₁) (hS : ∀ w, Summable fun l => S l w) (w : ι → M) :
    tsumML S hS w = ∑' l, S l w := rfl

lemma alt_det {ι : Type} [Fintype ι] [DecidableEq ι] [Module.Free ℝ M] [Module.Finite ℝ M]
    (Ω : M [⋀^ι]→ₗ[ℝ] ℂ) (B : Module.Basis ι ℝ M) (L : M →ₗ[ℝ] M) :
    Ω (fun j => L (B j)) = ((LinearMap.det L : ℝ) : ℂ) * Ω B := by
  have key : ∀ f : M [⋀^ι]→ₗ[ℝ] ℝ, f (fun j => L (B j)) = LinearMap.det L * f B := fun f => by
    conv_lhs => rw [f.eq_smul_basis_det B]
    rw [AlternatingMap.smul_apply, smul_eq_mul, show (fun j => L (B j)) = L ∘ B from rfl, Module.Basis.det_comp,
      Module.Basis.det_self]
    ring
  have hre := key (Complex.reLm.compAlternatingMap Ω)
  have him := key (Complex.imLm.compAlternatingMap Ω)
  simp only [LinearMap.compAlternatingMap_apply, Complex.reLm_coe, Complex.imLm_coe] at hre him
  apply Complex.ext <;> simp [hre, him]

end gen

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def dlogLinearMap₂ (x : X.H) : X.H →ₗ[ℝ] ℂ where
  toFun v := X.dlog x v
  map_add' v v' := by simp only [Setup.dlog, Pi.add_apply, hermitianMatrix_map_add₃, Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Setup.dlog, Pi.smul_apply, hermitianMatrix_map_smul₃, Matrix.mul_smul, Matrix.trace_smul, Finset.smul_sum,
      RingHom.id_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Complex.real_smul, smul_eq_mul]

def duRowLinearMap (x x' : X.H) (l : GL (Fin N) K) : X.H × X.H →ₗ[ℝ] (X.ι → ℂ) where
  toFun w j := X.du x x' l w j.1 j.2.1 j.2.2
  map_add' w w' := by
    funext j
    simp only [Setup.du, Prod.fst_add, Prod.snd_add, Pi.add_apply, hermitianMatrix_map_add₃, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_apply, Matrix.add_apply]
    ring
  map_smul' c w := by
    funext j
    simp only [Setup.du, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hermitianMatrix_map_smul₃, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_apply, Matrix.smul_apply, RingHom.id_apply, Complex.real_smul, smul_eq_mul]
    ring

def smulB : ℂ →ₗ[ℝ] (X.δ → ℂ) →ₗ[ℝ] (X.δ → ℂ) :=
  LinearMap.mk₂ ℝ (fun c v => c • v) (fun _ _ _ => add_smul _ _ _) (fun _ _ _ => smul_assoc _ _ _)
    (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => smul_comm _ _ _)

def matrixBilinearPairing (Q : Matrix X.δ X.δ ℂ) : (X.δ → ℂ) →ₗ[ℝ] (X.δ → ℂ) →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun v' v => v' ⬝ᵥ Q *ᵥ v) (fun _ _ _ => add_dotProduct _ _ _)
    (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => by rw [mulVec_add, dotProduct_add])
    (fun _ _ _ => by rw [mulVec_smul, dotProduct_smul])

def smdMultilinear (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (x x' : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (l : GL (Fin N) K) : MultilinearMap ℝ (fun _ : κ X => X.H × X.H) ℂ :=
  (φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace)) •
  multilinearProd (LinearMap.mul ℝ ℂ) (MultilinearMap.ofSubsingleton ℝ (X.H × X.H) ℂ () (dlogLinearMap₂ X x ∘ₗ LinearMap.fst ℝ X.H X.H))
    (multilinearProd (matrixBilinearPairing X (X.Q x x' l)) (α.toAlternatingMap.toMultilinearMap.compLinearMap fun _ => LinearMap.fst ℝ X.H X.H)
      (multilinearProd (smulB X) (((Matrix.detRowAlternating (R := ℂ) (n := X.ι)).toMultilinearMap.restrictScalars ℝ).compLinearMap
        fun _ => duRowLinearMap X x x' l) (β.toAlternatingMap.toMultilinearMap.compLinearMap fun _ => LinearMap.snd ℝ X.H X.H)))

lemma dlogLinearMap_apply₂ (x v : X.H) : dlogLinearMap₂ X x v = X.dlog x v := rfl

lemma detRowAlternating_apply_eq_det (M : Matrix X.ι X.ι ℂ) : Matrix.detRowAlternating M = M.det := rfl

lemma toAlternatingMap_toMultilinearMap_apply {n : ℕ} (α : X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ)) (v : Fin n → X.H) :
    α.toAlternatingMap.toMultilinearMap v = α v := rfl

lemma smdMultilinear_apply (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (x x' : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (l : GL (Fin N) K) (w : κ X → X.H × X.H) :
    smdMultilinear X φ a a' x x' α β l w = dlogKernelSummand X φ a a' x x' α β l w := by
  simp only [smdMultilinear, _root_.smul_apply, multilinearProd_apply, MultilinearMap.ofSubsingleton_apply_apply,
    LinearMap.comp_apply, LinearMap.mul_apply', MultilinearMap.compLinearMap_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, MultilinearMap.coe_restrictScalars, dlogKernelSummand, dlogLinearMap_apply₂, duRowLinearMap, smulB, matrixBilinearPairing, LinearMap.mk₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, mulVec_smul, dotProduct_smul]
  show _ * (X.dlog x (w (Sum.inl ())).1 * ((Matrix.of fun i j : X.ι => X.du x x' l (w (.inr (.inr (.inl i)))) j.1 j.2.1 j.2.2).det *
    ((α fun i => (w (.inr (.inl i))).1) ⬝ᵥ X.Q x x' l *ᵥ β fun i => (w (.inr (.inr (.inr i)))).2))) = _
  ring

end ArtinGaloisProofs.ThetaIntegralHolomorphy
