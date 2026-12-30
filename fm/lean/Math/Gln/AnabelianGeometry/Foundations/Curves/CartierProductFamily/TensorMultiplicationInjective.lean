import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.SemilinearInjective

noncomputable section

open Classical

namespace PadicSections.G.TensorMapInjectivity

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.DoubleCartierSemilinear PadicSections.G.GaloisActionBiforms PadicSections.G.BiformFamilyDimension PadicSections.G.SemilinearInjectiveSurjective

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem cartierSurjectiveIffInjective_holds (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) : CartierSurjectiveIffInjective := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C₁ C₂ h1 h2 Δ₁ Δ₂ W W' hW hW' hmap hd
  have : IsAlgClosed Ω := hUm.2.2.1
  have : CharP K p := hUm.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : Fact p.Prime := ⟨hp⟩
  choose rt hrt using fun c : Ω => IsAlgClosed.exists_pow_nat_eq c hp.pos
  have hφ : ∀ (c : Ω) (t : TensorFunctionField C₁ C₂), C2 p Δ₁ Δ₂ (c • t) = rt c • C2 p Δ₁ Δ₂ t := by
    intro c t
    conv_lhs => rw [← hrt c]
    exact c2_semi hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ _ t
  have hτ : Function.Surjective rt := fun r => ⟨r ^ p, by
    apply frobenius_inj Ω p
    simp only [frobenius_def]
    rw [hrt]⟩
  have hτ0 : ∀ c, rt c = 0 ↔ c = 0 := by
    intro c
    constructor
    · intro h0; rw [← hrt c, h0, zero_pow hp.ne_zero]
    · rintro rfl; exact pow_eq_zero_iff hp.ne_zero |>.mp (hrt 0)
  exact ⟨fun ho => semi_inj (C2 p Δ₁ Δ₂) rt hφ hτ hτ0 W W' hmap ho hd,
    fun hi => semi_onto (C2 p Δ₁ Δ₂) rt hφ hτ hτ0 W W' hmap hi hd⟩

theorem lift_inv_semi {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (r : Ω) (x : C.F) :
    (C.lift σ).σ.symm (r • x) = σ.symm r • (C.lift σ).σ.symm x := by
  apply (C.lift σ).σ.injective
  rw [RingEquiv.apply_symm_apply, lift_semi hC σ, RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

theorem sg2_inj (hTn2 : TensorDifferentialAuxiliaryA) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω} (h1 : C₁.IsCurveModel)
    (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (σ : Ω ≃ₐ[K] Ω) (t : TensorFunctionField C₁ C₂)
    (ht : TensorGaloisAction C₁ C₂ σ t = 0) : t = 0 := by
  let f : C₁.F →+ C₂.F →+ TensorFunctionField C₁ C₂ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun x' => (C₁.lift σ).σ.symm x ⊗ₜ[Ω] (C₂.lift σ).σ.symm x')
      (fun a b => by simp only [map_add, TensorProduct.tmul_add]))
    (fun a b => by ext x'; simp only [map_add, TensorProduct.add_tmul, AddMonoidHom.mk'_apply,
      AddMonoidHom.add_apply])
  let ψ : TensorFunctionField C₁ C₂ →+ TensorFunctionField C₁ C₂ := TensorProduct.liftAddHom f (fun r x x' => by
    simp only [f, AddMonoidHom.mk'_apply, lift_inv_semi h1 σ, lift_inv_semi h2 σ,
      TensorProduct.smul_tmul])
  have hinv : ∀ s : TensorFunctionField C₁ C₂, ψ (TensorGaloisAction C₁ C₂ σ s) = s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul x x' =>
      rw [sg2_tmul hTn2 hp hU h1 h2 Δ₁ Δ₂ σ]
      simp [ψ, f, TensorProduct.liftAddHom_tmul]
    | add s s' h h' => rw [map_add, map_add, h, h']
  rw [← hinv t, ht, map_zero]

theorem mul_inj {C₁ C₂ : Cv K Ω} (f : C₁.F) (f' : C₂.F) (hf : f ≠ 0) (hf' : f' ≠ 0)
    (t : TensorFunctionField C₁ C₂) (ht : (f ⊗ₜ[Ω] f') * t = 0) : t = 0 := by
  have e : (f⁻¹ ⊗ₜ[Ω] f'⁻¹) * (f ⊗ₜ[Ω] f') = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hf, inv_mul_cancel₀ hf',
      Algebra.TensorProduct.one_def]
  calc t = ((f⁻¹ ⊗ₜ[Ω] f'⁻¹) * (f ⊗ₜ[Ω] f')) * t := by rw [e, one_mul]
    _ = 0 := by rw [mul_assoc, ht, mul_zero]

end PadicSections.G.TensorMapInjectivity
