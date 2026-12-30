import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

theorem isFractionRing_of_exists_mul_eq {K F : Type} [Field K] [Field F] [Algebra K F] (R : Subalgebra K F)
    (h : ∀ f : F, ∃ a ∈ R, ∃ s ∈ R, s ≠ 0 ∧ f * s = a) : IsFractionRing R F := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have : (y : F) ≠ 0 := by
      intro h0
      have : y = 0 := Subtype.ext h0
      exact (nonZeroDivisors.ne_zero hy) this
    exact isUnit_iff_ne_zero.2 this
  · intro z
    obtain ⟨a, ha, s, hs, hs0, hz⟩ := h z
    refine ⟨(⟨a, ha⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero ?_⟩), hz⟩
    intro h0; exact hs0 (congrArg Subtype.val h0)
  · intro x y hxy
    exact ⟨1, by rw [Subtype.ext hxy]⟩

end UltralimitFunctionField
end G
end PadicSections

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B TensorProduct

section
variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

def ConstantTensorMulHom (k1 KK F1 F : Type) [Field k1] [Field KK] [Field F1] [Field F]
    [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
    [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F] : KK ⊗[k1] F1 →ₐ[KK] F :=
  Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId KK F) (IsScalarTower.toAlgHom k1 F1 F)

theorem constantTensorMulHom_tmul (c : KK) (a : F1) :
    ConstantTensorMulHom k1 KK F1 F (c ⊗ₜ a) = algebraMap KK F c * algebraMap F1 F a := by
  simp [ConstantTensorMulHom]

theorem constantTensorMulHom_injective (hM : IsModel k1 KK F1 F) : Function.Injective (ConstantTensorMulHom k1 KK F1 F) := by
  let b := Module.Basis.ofVectorSpace k1 F1
  let b' := Algebra.TensorProduct.basis KK b
  have hv := linearIndependent_algebraMap_model hM _ b b.linearIndependent
  have heq : (ConstantTensorMulHom k1 KK F1 F).toLinearMap =
      (Finsupp.linearCombination KK (fun i => algebraMap F1 F (b i))) ∘ₗ b'.repr.toLinearMap := by
    refine b'.ext fun i => ?_
    simp [b', Algebra.TensorProduct.basis_apply, constantTensorMulHom_tmul]
  have : Function.Injective (ConstantTensorMulHom k1 KK F1 F).toLinearMap := by
    rw [heq, LinearMap.coe_comp]
    exact Function.Injective.comp (f := b'.repr.toLinearMap) hv b'.repr.injective
  exact this

end

end UltralimitFunctionField
end G
end PadicSections

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B TensorProduct

section
variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem exists_algEquiv_extending_constant_aut (hM : IsModel k1 KK F1 F) (τ : KK ≃+* KK)
    (hτ : ∀ r : k1, τ (algebraMap k1 KK r) = algebraMap k1 KK r) :
    ∃ σ : F ≃ₐ[F1] F, ∀ c : KK, σ (algebraMap KK F c) = algebraMap KK F (τ c) := by
  have htop := hM.2.2.2.2.1
  set φ := ConstantTensorMulHom k1 KK F1 F with hφ
  have hinj := constantTensorMulHom_injective hM
  set R := φ.range
  let e : (KK ⊗[k1] F1) ≃ₐ[KK] R := AlgEquiv.ofInjective φ hinj
  let τk : KK ≃ₐ[k1] KK := AlgEquiv.ofRingEquiv (f := τ) hτ
  let α : KK ⊗[k1] F1 ≃ₐ[k1] KK ⊗[k1] F1 := Algebra.TensorProduct.congr τk AlgEquiv.refl
  let ρ : R ≃+* R := (e.symm.toRingEquiv.trans α.toRingEquiv).trans e.toRingEquiv
  have hsub : Algebra.adjoin KK (Set.range (algebraMap F1 F)) ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨1 ⊗ₜ a, by
      show ConstantTensorMulHom k1 KK F1 F (1 ⊗ₜ a) = _
      rw [constantTensorMulHom_tmul, map_one, one_mul]⟩
  have hfr : ∀ f : F, ∃ a ∈ R, ∃ s ∈ R, s ≠ 0 ∧ f * s = a := by
    intro f
    have hf : f ∈ IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) := by
      rw [htop]; trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
    by_cases hs0 : s = 0
    · exact ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by simp [hs0]⟩
    · exact ⟨r, hsub hr, s, hsub hs, hs0, by field_simp⟩
  have := isFractionRing_of_exists_mul_eq R hfr
  let σ0 : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv ρ
  have key : ∀ y, σ0 (φ y) = φ (α y) := by
    intro y
    have h1 : ∀ z, algebraMap R F (e z) = φ z := fun z => rfl
    rw [← h1, IsFractionRing.ringEquivOfRingEquiv_algebraMap, ← h1]
    have h2 : ρ (e y) = e (α y) := by
      show e (α (e.symm (e y))) = e (α y)
      rw [AlgEquiv.symm_apply_apply]
    rw [h2]
  refine ⟨AlgEquiv.ofRingEquiv (f := σ0) (fun a => ?_), fun c => ?_⟩
  · have := key (1 ⊗ₜ a)
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul] at this
    simpa [hφ, constantTensorMulHom_tmul, τk] using this
  · have := key (c ⊗ₜ 1)
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul] at this
    simpa [hφ, constantTensorMulHom_tmul, τk] using this

theorem exists_algEquiv_mem_gg_extending (hM : IsModel k1 KK F1 F) (τ : KK ≃+* KK)
    (hτ : ∀ r : k1, τ (algebraMap k1 KK r) = algebraMap k1 KK r) :
    ∃ σ : F ≃ₐ[F1] F, σ ∈ GG KK F1 F ∧ ∀ c : KK, σ (algebraMap KK F c) = algebraMap KK F (τ c) := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_extending_constant_aut hM τ hτ
  refine ⟨σ, ?_, hσ⟩
  ext x
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨τ c, (hσ c).symm⟩
  · rintro ⟨c, rfl⟩; exact ⟨τ.symm c, by simp only [hσ, RingEquiv.apply_symm_apply]⟩

end

end UltralimitFunctionField
end G
end PadicSections
