import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicCharacterExistence.Defs

set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.AlgebraicCharacterExistence₂

theorem cmOf : IsCMFieldOfCMGalois := by
  intro K _ hcm
  obtain ⟨hTC, hst, hag⟩ := hcm
  obtain ⟨φ0⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨Φ0, -⟩ := AutomorphicRepresentationsGL.La.ext_emb φ0
  obtain ⟨c0, hc0⟩ := CharactersWithLocalConditions.exists_conj Φ0
  have cc0 : RegularReciprocity.St.IsComplexConjugationElement c0 := ⟨Φ0, hc0⟩
  have c2 : c0 * c0 = 1 := AutomorphicRepresentationsGL.La.complexConjugation_sq cc0
  let f : K →ₐ[ℚ] K :=
    { toFun := fun x => ⟨c0 x, hst c0 cc0 x x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp)
      commutes' := fun r => Subtype.ext (by simp) }
  let σ : K ≃ₐ[ℚ] K := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  have hσ : ∀ x : K, ((σ x : K) : Qb) = c0 x := fun x => rfl
  have key : ∀ φ : K →+* ℂ, ∀ x, starRingEnd ℂ (φ x) = φ (σ x) := by
    intro φ x
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj Φ
    rw [← hΦ, ← hΦ, ← hc, hσ, hag c c0 ⟨Φ, hc⟩ cc0 x x.2]
  have σne : σ ≠ 1 := by
    intro h
    obtain ⟨x, hx, hne⟩ := hTC c0 cc0
    apply hne
    have := congrArg (fun s : K ≃ₐ[ℚ] K => ((s ⟨x, hx⟩ : K) : Qb)) h
    simpa [hσ] using this
  have σ2 : σ ^ 2 = 1 := by
    rw [pow_two]
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    change c0 (c0 x) = x
    rw [← AlgEquiv.mul_apply, c2]; rfl
  have : IsTotallyComplex K := ⟨fun w => by
    rw [InfinitePlace.isComplex_iff]
    intro hr
    apply σne
    refine AlgEquiv.ext fun x => w.embedding.injective ?_
    rw [← key]
    exact congrFun (congrArg DFunLike.coe hr) x⟩
  let L : IntermediateField ℚ K := IntermediateField.fixedField (Subgroup.zpowers σ)
  have hfix : ∀ x : L, σ (x : K) = x := fun x => x.2 ⟨σ, Subgroup.mem_zpowers σ⟩
  let σL : K ≃ₐ[L] K := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun x => hfix x)
  have : IsTotallyReal L := ⟨fun w => by
    obtain ⟨W, rfl⟩ := w.comap_surjective (K := K)
    dsimp only
    rw [← InfinitePlace.mk_embedding W, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff]
    exact ComplexEmbedding.IsConj.isReal_comp (σ := σL) (RingHom.ext fun x => key W.embedding x)⟩
  have : Algebra.IsQuadraticExtension L K := ⟨by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers,
      orderOf_eq_prime σ2 σne]⟩
  exact IsCMField.ofCMExtension L K

end ArtinGaloisProofs.AlgebraicCharacterExistence₂
