import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.ComplexesToMatrices

section
variable {K0 : Type} {O : Type*} [Field K0] [Ring O]

def rightT (Z : Submodule K0 (O → K0)) (hr : ∀ f ∈ Z, ∀ S : O, (fun T => f (T * S)) ∈ Z) (S : O) : Module.End K0 Z :=
  (LinearMap.funLeft K0 K0 (· * S)).restrict (fun f hf => hr f hf S)

theorem rightT_apply (Z : Submodule K0 (O → K0)) (hr : ∀ f ∈ Z, ∀ S : O, (fun T => f (T * S)) ∈ Z) (S : O) (f : Z) (T : O) :
    ((rightT Z hr S f : Z) : O → K0) T = (f : O → K0) (T * S) := rfl

def rightTHom (Z : Submodule K0 (O → K0)) (hadd : ∀ f ∈ Z, ∀ T T' : O, f (T + T') = f T + f T')
    (hr : ∀ f ∈ Z, ∀ S : O, (fun T => f (T * S)) ∈ Z) : O →+* Module.End K0 Z where
  toFun := rightT Z hr
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun T => by
    rw [rightT_apply, mul_one]; rfl)
  map_mul' S S' := LinearMap.ext fun f => Subtype.ext (funext fun T => by
    rw [rightT_apply, Module.End.mul_apply, rightT_apply, rightT_apply, mul_assoc])
  map_zero' := LinearMap.ext fun f => Subtype.ext (funext fun T => by
    rw [rightT_apply, mul_zero]
    have h0 := hadd f f.2 0 0
    rw [add_zero] at h0
    have : (f : O → K0) 0 = 0 := by linear_combination -h0
    rw [this]; rfl)
  map_add' S S' := LinearMap.ext fun f => Subtype.ext (funext fun T => by
    rw [rightT_apply, mul_add, hadd f f.2, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, rightT_apply, rightT_apply])

theorem exists_rep_of_submodule (Z : Submodule K0 (O → K0)) [FiniteDimensional K0 Z]
    (hadd : ∀ f ∈ Z, ∀ T T' : O, f (T + T') = f T + f T')
    (hr : ∀ f ∈ Z, ∀ S : O, (fun T => f (T * S)) ∈ Z)
    (hl : ∀ f ∈ Z, ∀ S : O, (fun T => f (S * T)) ∈ Z) :
    ∃ (h : ℕ) (m : O →+* Matrix (Fin h) (Fin h) K0),
      (∀ (T T' : O) (c : K0), (∀ f ∈ Z, ∀ X, f (X * T') = c * f (X * T)) → m T' = c • m T) ∧
      (∀ i j, (fun T => m T i j) ∈ Z) ∧
      (∀ f ∈ Z, f ∈ Submodule.span K0 (Set.range fun ij : Fin (h) × Fin (h) => fun T => m T ij.1 ij.2)) := by
  classical
  let b := Module.finBasis K0 Z
  let m : O →+* Matrix (Fin (Module.finrank K0 Z)) (Fin (Module.finrank K0 Z)) K0 :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp (rightTHom Z hadd hr)
  have hm : ∀ S i j, m S i j = b.repr (rightT Z hr S (b j)) i := fun S i j =>
    LinearMap.toMatrixAlgEquiv_apply b _ i j
  refine ⟨Module.finrank K0 Z, m, ?_, ?_, ?_⟩
  · intro T T' c hc
    have hR : rightT Z hr T' = c • rightT Z hr T :=
      LinearMap.ext fun f => Subtype.ext (funext fun X => by
        rw [rightT_apply, hc f f.2 X, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, rightT_apply, smul_eq_mul])
    ext i j
    rw [Matrix.smul_apply, hm, hm, hR, LinearMap.smul_apply, map_smul, Finsupp.smul_apply]
  · intro i j
    let W : Submodule K0 (Module.Dual K0 Z) :=
      { carrier := {φ | (fun S => φ (rightT Z hr S (b j))) ∈ Z}
        add_mem' := fun {φ ψ} hφ hψ => by
          show (fun S => (φ + ψ) (rightT Z hr S (b j))) ∈ Z
          exact Z.add_mem hφ hψ
        zero_mem' := by
          show (fun S => (0 : Module.Dual K0 Z) (rightT Z hr S (b j))) ∈ Z
          exact Z.zero_mem
        smul_mem' := fun c φ hφ => by
          show (fun S => (c • φ) (rightT Z hr S (b j))) ∈ Z
          exact Z.smul_mem c hφ }
    have hev : ∀ T : O, (LinearMap.proj T ∘ₗ Z.subtype : Module.Dual K0 Z) ∈ W := fun T => by
      show (fun S => (LinearMap.proj T ∘ₗ Z.subtype : Module.Dual K0 Z) (rightT Z hr S (b j))) ∈ Z
      exact hl _ (b j).2 T
    have hco : W.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]; intro f hf
      rw [Submodule.mem_dualCoannihilator] at hf
      have : (f : O → K0) = 0 := funext fun T => hf _ (hev T)
      exact (Submodule.mem_bot K0).mpr (Subtype.ext this)
    have hW : W = ⊤ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hco, Submodule.dualAnnihilator_bot]
    have hc : b.coord i ∈ W := hW ▸ Submodule.mem_top
    have e : (fun S => m S i j) = fun S => b.coord i (rightT Z hr S (b j)) := funext fun S => by
      rw [hm]; rfl
    rw [e]; exact hc
  · intro f hf
    have hb : ∀ j, ((b j : Z) : O → K0) = ∑ i, ((b i : Z) : O → K0) 1 • fun T => m T i j := by
      intro j; funext S
      have h1 : ((b j : Z) : O → K0) (1 * S) = ∑ i, b.repr (rightT Z hr S (b j)) i * ((b i : Z) : O → K0) 1 := by
        have := congrArg (fun x : Z => (x : O → K0) 1) (b.sum_repr (rightT Z hr S (b j)))
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          rightT_apply] at this
        exact this.symm
      rw [one_mul] at h1
      rw [h1, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, hm, mul_comm]
    have hf' : f = ∑ j, b.repr ⟨f, hf⟩ j • ((b j : Z) : O → K0) := by
      have := congrArg (fun x : Z => (x : O → K0)) (b.sum_repr ⟨f, hf⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [hf']
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [hb j]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

end
end ArtinAllFieldsProofs.ComplexesToMatrices
