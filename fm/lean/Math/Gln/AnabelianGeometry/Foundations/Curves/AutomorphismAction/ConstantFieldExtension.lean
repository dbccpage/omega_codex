import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TensorProductDomain

noncomputable section

namespace PadicSections.G.ConstantFieldExtensionLift

open TensorProduct

theorem cons (k Ω Fk : Type) [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [Field Fk]
    [Algebra k Fk] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra Fk F) (_ : Algebra k F)
      (_ : IsScalarTower k Ω F) (_ : IsScalarTower k Fk F),
      (∀ (ι : Type) (b : ι → Fk), LinearIndependent k b →
        LinearIndependent Ω (fun i => algebraMap Fk F (b i))) ∧
      IntermediateField.adjoin Ω (Set.range (algebraMap Fk F)) = ⊤ ∧
      ∃ lift : (Ω ≃ₐ[k] Ω) → B.ConstantPreservingAut₃ Ω F, ∀ σ,
        (∀ a : Ω, (lift σ).σ (algebraMap Ω F a) = algebraMap Ω F (σ a)) ∧
        ∀ f : Fk, (lift σ).σ (algebraMap Fk F f) = algebraMap Fk F f := by
  classical
  haveI : IsDomain (Ω ⊗[k] Fk) := isDomain_tensorProduct_of_isAlgClosed₂ k Ω Fk
  let F := FractionRing (Ω ⊗[k] Fk)
  let iF : Ω ⊗[k] Fk →+* F := algebraMap _ F
  letI iL : Algebra Fk F := RingHom.toAlgebra (iF.comp
    (Algebra.TensorProduct.includeRight : Fk →ₐ[k] Ω ⊗[k] Fk).toRingHom)
  have hLF : ∀ x : Fk, algebraMap Fk F x = iF ((1 : Ω) ⊗ₜ x) := fun x => rfl
  have hAF : ∀ a : Ω, algebraMap Ω F a = iF (a ⊗ₜ (1 : Fk)) := fun a => by
    rw [IsScalarTower.algebraMap_apply Ω (Ω ⊗[k] Fk) F]; rfl
  haveI t1 : IsScalarTower k Ω F := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply k (Ω ⊗[k] Fk) F, hAF]; rfl)
  haveI t2 : IsScalarTower k Fk F := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply k (Ω ⊗[k] Fk) F, hLF]
    congr 1
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one (A := Fk),
      TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one (A := Ω), TensorProduct.smul_tmul'])
  have hli : ∀ (ι : Type) (b : ι → Fk), LinearIndependent k b →
      LinearIndependent Ω (fun i => algebraMap Fk F (b i)) := by
    intro ι b hb
    have h1 : LinearIndependent Ω (fun i => (1 : Ω) ⊗ₜ[k] b i) :=
      Module.Flat.linearIndependent_one_tmul hb
    exact h1.map' (IsScalarTower.toAlgHom Ω (Ω ⊗[k] Fk) F).toLinearMap
      (LinearMap.ker_eq_bot.2 (IsFractionRing.injective (Ω ⊗[k] Fk) F))
  have htop : IntermediateField.adjoin Ω (Set.range (algebraMap Fk F)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, z, -, rfl⟩ := IsFractionRing.div_surjective (A := Ω ⊗[k] Fk) x
    have key : ∀ y : Ω ⊗[k] Fk, iF y ∈ IntermediateField.adjoin Ω (Set.range (algebraMap Fk F)) := by
      intro y
      induction y with
      | zero => simp
      | tmul a b =>
        have : iF (a ⊗ₜ b) = algebraMap Ω F a * algebraMap Fk F b := by
          rw [hAF, hLF, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [this]
        exact mul_mem (IntermediateField.algebraMap_mem _ a)
          (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)
      | add y z hy hz => rw [map_add]; exact add_mem hy hz
    exact div_mem (key y) (key z)
  let tw : (Ω ≃ₐ[k] Ω) → (Ω ⊗[k] Fk ≃+* Ω ⊗[k] Fk) := fun σ =>
    (Algebra.TensorProduct.congr σ (AlgEquiv.refl : Fk ≃ₐ[k] Fk)).toRingEquiv
  have htw : ∀ σ a b, tw σ (a ⊗ₜ b) = σ a ⊗ₜ b := fun σ a b => rfl
  let ext : (Ω ≃ₐ[k] Ω) → (F ≃+* F) := fun σ => IsFractionRing.ringEquivOfRingEquiv (tw σ)
  have hext : ∀ σ y, ext σ (iF y) = iF (tw σ y) := fun σ y =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (tw σ) y
  have hextΩ : ∀ σ (a : Ω), ext σ (algebraMap Ω F a) = algebraMap Ω F (σ a) := by
    intro σ a; rw [hAF, hext, htw, hAF]
  have hextL : ∀ σ (f : Fk), ext σ (algebraMap Fk F f) = algebraMap Fk F f := by
    intro σ f; rw [hLF, hext, htw, map_one]
  have hsymm : ∀ σ : Ω ≃ₐ[k] Ω, (ext σ).symm = ext σ.symm := by
    intro σ
    apply RingEquiv.ext
    intro x
    apply (ext σ).injective
    rw [RingEquiv.apply_symm_apply]
    obtain ⟨y, z, -, rfl⟩ := IsFractionRing.div_surjective (A := Ω ⊗[k] Fk) x
    rw [map_div₀, map_div₀, hext, hext, hext, hext]
    have : ∀ y, tw σ (tw σ.symm y) = y := by
      intro y
      induction y with
      | zero => simp
      | tmul a b => rw [htw, htw, AlgEquiv.apply_symm_apply]
      | add y z hy hz => rw [map_add, map_add, hy, hz]
    rw [this, this]
  refine ⟨F, inferInstance, inferInstance, iL, inferInstance, t1, t2, hli, htop,
    fun σ => ⟨ext σ, fun c => ⟨σ c, hextΩ σ c⟩, fun c => ⟨σ.symm c, by rw [hsymm]; exact hextΩ _ c⟩⟩,
    fun σ => ⟨hextΩ σ, hextL σ⟩⟩

end PadicSections.G.ConstantFieldExtensionLift
