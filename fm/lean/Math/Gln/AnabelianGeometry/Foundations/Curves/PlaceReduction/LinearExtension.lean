import Mathlib

noncomputable section

namespace PadicSections.G.ThetaVarieties

open scoped TensorProduct

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Algebra L F]
  [IsScalarTower L Ω F]

theorem exists_ringHom_extension_span_of_linearDisjoint (W : Subring F) (hLW : ∀ c : L, algebraMap L F c ∈ W) (τ : W →+* Ω)
    (hτ : ∀ c : L, τ ⟨_, hLW c⟩ = algebraMap L Ω c)
    (hli : ∀ (ι : Type) (b : ι → F), (∀ i, b i ∈ W) → LinearIndependent L b →
      LinearIndependent Ω b) :
    ∃ (S : Subring F) (lam : S →+* Ω),
      (∀ a : Ω, ∃ h : algebraMap Ω F a ∈ S, lam ⟨_, h⟩ = a) ∧
      (∀ (f : F) (hf : f ∈ W), ∃ h : f ∈ S, lam ⟨f, h⟩ = τ ⟨f, hf⟩) := by
  classical
  let iLW : Algebra L W := ((algebraMap L F).codRestrict W hLW).toAlgebra
  have hsm : ∀ (r : L) (y : W), ((r • y : W) : F) = algebraMap L F r * (y : F) := by
    intro r y; rw [Algebra.smul_def]; rfl
  let fW : W →ₐ[L] F :=
    { toRingHom := W.subtype
      commutes' := fun _ => rfl }
  let fΩ : Ω →ₐ[L] F := IsScalarTower.toAlgHom L Ω F
  let φ : Ω ⊗[L] W →ₐ[L] F := Algebra.TensorProduct.lift fΩ fW (fun _ _ => Commute.all _ _)
  let τ' : W →ₐ[L] Ω :=
    { toRingHom := τ
      commutes' := fun c => hτ c }
  let lT : Ω ⊗[L] W →ₐ[L] Ω := Algebra.TensorProduct.lift (AlgHom.id L Ω) τ'
    (fun _ _ => Commute.all _ _)
  have hfW : ∀ x : W, fW x = (x : F) := fun _ => rfl
  have hfΩ : ∀ a : Ω, fΩ a = algebraMap Ω F a := fun _ => rfl
  have hsmul : ∀ (o : Ω) (t : Ω ⊗[L] W), φ (o • t) = fΩ o * φ t := by
    intro o t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a l =>
      rw [TensorProduct.smul_tmul']
      simp only [φ, Algebra.TensorProduct.lift_tmul, smul_eq_mul, map_mul, mul_assoc]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
  let b := Module.Basis.ofVectorSpace L W
  let bT := Algebra.TensorProduct.basis Ω b
  have hbF : LinearIndependent L (fun i => (b i : F)) := by
    let g : W →ₗ[L] F :=
      { toFun := fun x => (x : F)
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => by
          show ((c • x : W) : F) = c • (x : F)
          rw [hsm, Algebra.smul_def] }
    exact b.linearIndependent.map' g (by
      rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have hli' := hli _ (fun i => (b i : F)) (fun i => (b i).2) hbF
    rw [linearIndependent_iff] at hli'
    have key := hli' (bT.repr t) ?_
    · simpa using key
    · rw [Finsupp.linearCombination_apply]
      have e := congr_arg φ (bT.linearCombination_repr t)
      rw [ht, Finsupp.linearCombination_apply, map_finsuppSum] at e
      rw [← e]
      refine Finsupp.sum_congr (fun i _ => ?_)
      rw [hsmul, Algebra.smul_def]
      simp [bT, φ, hfW, hfΩ, Algebra.TensorProduct.basis_apply]
  let e := AlgEquiv.ofInjective φ hinj
  refine ⟨φ.range.toSubring, (lT.toRingHom.comp e.symm.toRingEquiv.toRingHom), ?_, ?_⟩
  · intro a
    have hm : algebraMap Ω F a ∈ φ.range.toSubring := ⟨a ⊗ₜ 1, by simp [φ, hfΩ]⟩
    refine ⟨hm, ?_⟩
    have : e.symm ⟨_, hm⟩ = a ⊗ₜ 1 := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      simp [e, φ, hfΩ]
    simp only [RingHom.comp_apply]
    change lT (e.symm ⟨_, hm⟩) = _
    rw [this]
    simp [lT]
  · intro f hf
    have hm : f ∈ φ.range.toSubring := ⟨1 ⊗ₜ ⟨f, hf⟩, by simp [φ, hfW]⟩
    refine ⟨hm, ?_⟩
    have : e.symm ⟨_, hm⟩ = 1 ⊗ₜ ⟨f, hf⟩ := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      simp [e, φ, hfW]
    simp only [RingHom.comp_apply]
    change lT (e.symm ⟨_, hm⟩) = _
    rw [this]
    simp [lT, τ']

end PadicSections.G.ThetaVarieties
