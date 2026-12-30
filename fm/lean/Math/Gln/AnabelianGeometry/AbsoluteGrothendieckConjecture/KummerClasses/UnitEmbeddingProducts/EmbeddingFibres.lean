import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.UnitEmbeddingProducts.FreeInvolution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.UnitEmbeddingProducts.AllEmbeddings

namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
open NumberField ComplexEmbedding
open scoped ComplexConjugate

variable {k : Type} [Field k] [NumberField k] (F : IntermediateField ℚ k)

instance instNumberFieldEmbeddingBase : NumberField F := {}

def embeddingsOver (ψ : F →+* ℂ) : Type :=
  letI := ψ.toAlgebra
  k →ₐ[F] ℂ

noncomputable instance instFintypeEmbeddingsOver (ψ : F →+* ℂ) : Fintype (embeddingsOver F ψ) := by
  letI := ψ.toAlgebra
  exact (inferInstance : Fintype (k →ₐ[F] ℂ))

def embeddingsOverToRingHom (ψ : F →+* ℂ) (σ : embeddingsOver F ψ) : k →+* ℂ :=
  letI := ψ.toAlgebra
  (σ : k →ₐ[F] ℂ).toRingHom

theorem card_embeddingsOver (ψ : F →+* ℂ) : Fintype.card (embeddingsOver F ψ) = Module.finrank F k := by
  letI := ψ.toAlgebra
  exact AlgHom.card F k ℂ

theorem prod_embeddingsOver_eq_norm (ψ : F →+* ℂ) (x : k) :
    ∏ σ : embeddingsOver F ψ, embeddingsOverToRingHom F ψ σ x = ψ (Algebra.norm F x) := by
  letI := ψ.toAlgebra
  exact (Algebra.norm_eq_prod_embeddings F ℂ x).symm

theorem conj_unit_pow_torsionOrder_eq [IsCMField F] (u : (𝓞 F)ˣ) (ψ : F →+* ℂ) :
    (conj (ψ ((u : 𝓞 F) : F))) ^ Units.torsionOrder F =
      (ψ ((u : 𝓞 F) : F)) ^ Units.torsionOrder F := by
  have h1 : (IsCMField.unitsMulComplexConjInv F u) ^ Units.torsionOrder F = 1 :=
    pow_card_eq_one'
  have h2 : u ^ Units.torsionOrder F = (IsCMField.unitsComplexConj F u) ^ Units.torsionOrder F := by
    have h := congrArg Subtype.val h1
    rw [SubgroupClass.coe_pow, IsCMField.unitsMulComplexConjInv_apply, mul_pow, inv_pow,
      OneMemClass.coe_one] at h
    exact mul_inv_eq_one.mp h
  have h3 := congrArg (fun v : (𝓞 F)ˣ => ψ ((v : 𝓞 F) : F)) h2
  have h4 : ((IsCMField.unitsComplexConj F u : 𝓞 F) : F) =
      IsCMField.complexConj F ((u : 𝓞 F) : F) := rfl
  simp only [Units.val_pow_eq_pow_val, map_pow, h4,
    IsCMField.complexEmbedding_complexConj] at h3
  exact h3.symm

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
