import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinAllFieldsProofs.PadicTransport
open scoped Matrix

section gen
variable {K : Type} [Field K] (ι : K ≃+* ℂ) {G : Type} [Group G] {V : Type} [Fintype V] [DecidableEq V]
  (τ : G →* Matrix V V K) (Y : GL V ℂ) {W : Type} [AddCommGroup W] [Module ℂ W] (i : W →ₗ[ℂ] (G → V → ℂ))

def vs (v : V → ℂ) : V → K := fun r => ι.symm (v r)

theorem vs_map_mulVec (A : Matrix V V K) (v : V → ℂ) : vs ι (A.map ι *ᵥ v) = A *ᵥ vs ι v := by
  funext r
  simp only [vs, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, RingEquiv.symm_apply_apply]

def vm (v : V → K) : V → ℂ := fun r => ι (v r)

theorem vs_vm_cancel (v : V → K) : vs ι (vm ι v) = v := by funext r; simp [vs, vm]

theorem vm_vs_cancel (v : V → ℂ) : vm ι (vs ι v) = v := by funext r; simp [vs, vm]

theorem vm_mulVec_eq_map_mulVec (A : Matrix V V K) (v : V → K) : vm ι (A *ᵥ v) = A.map ι *ᵥ vm ι v := by
  funext r
  simp only [vm, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

theorem vs_map_add (v v' : V → ℂ) : vs ι (v + v') = vs ι v + vs ι v' := by
  funext r; simp [vs]

theorem padicVector_smul (c : ℂ) (v : V → ℂ) : vs ι (c • v) = ι.symm c • vs ι v := by
  funext r; simp [vs]

theorem eq_of_vs_eq {v v' : V → ℂ} (h : vs ι v = vs ι v') : v = v' := by
  funext r; exact ι.symm.injective (congrFun h r)

def trF (y : W) (x : G) : V → K := τ x⁻¹ *ᵥ vs ι (((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) *ᵥ i y x)

def trL : W →ₛₗ[ι.symm.toRingHom] (G → V → K) where
  toFun y := trF ι τ Y i y
  map_add' y y' := by
    funext x; simp only [trF, map_add, Pi.add_apply, Matrix.mulVec_add, vs_map_add]
  map_smul' c y := by
    funext x
    simp only [trF, map_smul, Pi.smul_apply, Matrix.mulVec_smul, padicVector_smul, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]

theorem padicTransport_apply (y : W) (x : G) : trL ι τ Y i y x = τ x⁻¹ *ᵥ vs ι (((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) *ᵥ i y x) := rfl

theorem tau_inv_mul (x : G) : τ x * τ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

theorem tau_inv_mul' (x : G) : τ x⁻¹ * τ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem Y_inv_mul : ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) * (Y : Matrix V V ℂ) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem Y_mul_inv : (Y : Matrix V V ℂ) * ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem i_of_tr (y : W) (x : G) : i y x = (Y : Matrix V V ℂ) *ᵥ (((τ x).map ι) *ᵥ (vm ι (trL ι τ Y i y x))) := by
  have h1 : (τ x).map ι *ᵥ (vm ι (trL ι τ Y i y x)) = ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) *ᵥ i y x := by
    apply eq_of_vs_eq ι
    rw [vs_map_mulVec]
    have : vs ι (vm ι (trL ι τ Y i y x)) = trL ι τ Y i y x := by
      funext r; simp [vs, vm]
    rw [this, padicTransport_apply, Matrix.mulVec_mulVec, tau_inv_mul, Matrix.one_mulVec]
  rw [h1, Matrix.mulVec_mulVec, Y_mul_inv, Matrix.one_mulVec]

theorem padicTransport_injective (hi : Function.Injective i) : Function.Injective (trL ι τ Y i) := by
  intro y y' h
  apply hi
  funext x
  rw [i_of_tr ι τ Y i y x, i_of_tr ι τ Y i y' x, h]

theorem padicTransport_left_invariant (δ : G) (ρ : Matrix V V ℂ) (hρ : (Y : Matrix V V ℂ) * (τ δ).map ι = ρ * Y) (y : W)
    (hy : ∀ x, i y (δ * x) = ρ *ᵥ i y x) (x : G) : trL ι τ Y i y (δ * x) = trL ι τ Y i y x := by
  have hρ' : ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) * ρ = (τ δ).map ι * ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) := by
    calc ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) * ρ
        = ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) * ρ * ((Y : Matrix V V ℂ) * ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ)) := by
          rw [Y_mul_inv, Matrix.mul_one]
      _ = ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) * (ρ * (Y : Matrix V V ℂ)) * ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) * ((Y : Matrix V V ℂ) * (τ δ).map ι) * ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) := by
          rw [hρ]
      _ = (τ δ).map ι * ((Y⁻¹ : GL V ℂ) : Matrix V V ℂ) := by
          rw [← Matrix.mul_assoc, Y_inv_mul, Matrix.one_mul]
  rw [padicTransport_apply, padicTransport_apply, hy, Matrix.mulVec_mulVec, hρ', ← Matrix.mulVec_mulVec, vs_map_mulVec,
    Matrix.mulVec_mulVec, mul_inv_rev, map_mul, Matrix.mul_assoc, tau_inv_mul', Matrix.mul_one]

theorem padicTransport_right_equivariant (y y' : W) (g : G) (hy : ∀ x, i y' x = i y (x * g)) (x : G) :
    trL ι τ Y i y' x = τ g *ᵥ trL ι τ Y i y (x * g) := by
  rw [padicTransport_apply, padicTransport_apply, hy, Matrix.mulVec_mulVec, mul_inv_rev, map_mul, ← Matrix.mul_assoc, tau_inv_mul,
    Matrix.one_mul]

def cF (f : G → V → K) (x : G) : V → ℂ := (Y : Matrix V V ℂ) *ᵥ (vm ι (τ x *ᵥ f x))

theorem padicTransport_eq_of_eq_complexForm (f : G → V → K) (y : W) (hy : i y = cF ι τ Y f) : trL ι τ Y i y = f := by
  funext x
  rw [padicTransport_apply, hy, cF, Matrix.mulVec_mulVec, Y_inv_mul, Matrix.one_mulVec]
  rw [vs_vm_cancel, Matrix.mulVec_mulVec, tau_inv_mul', Matrix.one_mulVec]

theorem cF_mul_left_eq_mulVec (f : G → V → K) (δ : G) (ρ : Matrix V V ℂ) (hρ : (Y : Matrix V V ℂ) * (τ δ).map ι = ρ * Y)
    (hf : ∀ x, f (δ * x) = f x) (x : G) : cF ι τ Y f (δ * x) = ρ *ᵥ cF ι τ Y f x := by
  rw [cF, cF, hf, map_mul, ← Matrix.mulVec_mulVec, vm_mulVec_eq_map_mulVec, Matrix.mulVec_mulVec, hρ, ← Matrix.mulVec_mulVec]

theorem cF_mul_right_invariant (f : G → V → K) (u : G) (hf : ∀ x, τ u *ᵥ f (x * u) = f x) (x : G) :
    cF ι τ Y f (x * u) = cF ι τ Y f x := by
  rw [cF, cF, map_mul, ← Matrix.mulVec_mulVec, hf]

end gen
end ArtinAllFieldsProofs.PadicTransport
