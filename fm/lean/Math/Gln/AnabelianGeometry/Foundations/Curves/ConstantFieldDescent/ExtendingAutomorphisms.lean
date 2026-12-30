import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TensorProductDomain
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.TwistedTensorProduct

noncomputable section

namespace PadicSections.G.ExtendingAutomorphisms

open TensorProduct PadicSections.G.TwistedTensorAlgebra

theorem cons2 (k Ω Fk : Type) [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [Field Fk]
    [Algebra k Fk] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra Fk F) (_ : Algebra k F)
      (_ : IsScalarTower k Ω F) (_ : IsScalarTower k Fk F),
      (∀ (ι : Type) (b : ι → Fk), LinearIndependent k b →
        LinearIndependent Ω (fun i => algebraMap Fk F (b i))) ∧
      IntermediateField.adjoin Ω (Set.range (algebraMap Fk F)) = ⊤ ∧
      ∀ (d : k ≃+* k) (σ : Ω ≃+* Ω) (s : Fk ≃+* Fk),
        (∀ c, σ (algebraMap k Ω c) = algebraMap k Ω (d c)) →
        (∀ c, s (algebraMap k Fk c) = algebraMap k Fk (d c)) →
        ∃ τ : F ≃+* F, (∀ a : Ω, τ (algebraMap Ω F a) = algebraMap Ω F (σ a)) ∧
          ∀ f : Fk, τ (algebraMap Fk F f) = algebraMap Fk F (s f) := by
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
  refine ⟨F, inferInstance, inferInstance, iL, inferInstance, t1, t2, hli, htop, ?_⟩
  intro d σ s hσ hs
  let τ : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv (twEquiv d σ s hσ hs)
  have hτ : ∀ y, τ (iF y) = iF (twEquiv d σ s hσ hs y) := fun y =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (twEquiv d σ s hσ hs) y
  refine ⟨τ, fun a => ?_, fun f => ?_⟩
  · rw [hAF, hτ, twEquiv_tmul, map_one, hAF]
  · rw [hLF, hτ, twEquiv_tmul, map_one, hLF]

end PadicSections.G.ExtendingAutomorphisms
