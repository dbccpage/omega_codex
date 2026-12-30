import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Kummer

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem exists_aeval_eq_of_mem_adjoin_simple {F A : Type} [Field F] [Field A] [Algebra F A] [Algebra.IsAlgebraic F A]
    (β : A) (k : A) (hk : k ∈ F⟮β⟯) : ∃ q : Polynomial F, Polynomial.aeval β q = k := by
  have hi : IsIntegral F β := Algebra.IsIntegral.isIntegral β
  have : k ∈ (F⟮β⟯).toSubalgebra := hk
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at this
  obtain ⟨q, hq⟩ := this
  exact ⟨q, hq⟩

theorem exists_kummer_generator₂ {F A : Type} [Field F] [Field A] [Algebra F A] [IsAlgClosed A]
    [Algebra.IsAlgebraic F A] (n : ℕ) (hn : 1 ≤ n) (ζ : F) (hζ : IsPrimitiveRoot ζ n) (β γ : A)
    (U : Subgroup (A ≃ₐ[F] A)) (hU : ∀ σ, σ ∈ U ↔ σ β = β)
    (χ : U →* Multiplicative (ZMod n)) (hχ : ∀ σ : U, (σ : A ≃ₐ[F] A) γ = γ → χ σ = 1) :
    ∃ w : A, w ≠ 0 ∧ ∃ q : Polynomial F, w ^ n = Polynomial.aeval β q ∧
      ∀ σ : U, (σ : A ≃ₐ[F] A) w = algebraMap F A ζ ^ (Multiplicative.toAdd (χ σ)).val * w := by
  set K := F⟮β⟯ with hK
  have hβK : β ∈ K := IntermediateField.mem_adjoin_simple_self F β
  have : Algebra.IsAlgebraic K A := Algebra.IsAlgebraic.tower_top (K := F) K
  have hcl : IsAlgClosure K A := ⟨inferInstance, inferInstance⟩
  have hζK : IsPrimitiveRoot (algebraMap F K ζ) n :=
    hζ.map_of_injective (algebraMap F K).injective
  let res : (A ≃ₐ[K] A) →* (A ≃ₐ[F] A) :=
    { toFun := fun σ => σ.restrictScalars F, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hres : ∀ σ, res σ ∈ U := by
    intro σ; rw [hU]
    show σ (algebraMap K A ⟨β, hβK⟩) = algebraMap K A ⟨β, hβK⟩
    exact σ.commutes _
  let χK : (A ≃ₐ[K] A) →* Multiplicative (ZMod n) := χ.comp (res.codRestrict U hres)
  obtain ⟨w, hw0, ⟨f, hf⟩, hσ⟩ := kummerTheoryOrderDividing_holds K A hcl n hn (algebraMap F K ζ) hζK χK
    ⟨{γ}, fun σ hs => hχ _ (hs γ (Finset.mem_singleton_self γ))⟩
  obtain ⟨q, hq⟩ := exists_aeval_eq_of_mem_adjoin_simple (F := F) β (f : A) f.2
  refine ⟨w, hw0, q, ?_, ?_⟩
  · rw [hq, ← hf]; rfl
  · intro σ
    have hfix : ∀ k : K, (σ : A ≃ₐ[F] A) (algebraMap K A k) = algebraMap K A k := by
      intro k
      obtain ⟨q', hq'⟩ := exists_aeval_eq_of_mem_adjoin_simple (F := F) β (k : A) k.2
      show (σ : A ≃ₐ[F] A) (k : A) = k
      rw [← hq', ← Polynomial.aeval_algHom_apply, (hU _).1 σ.2]
    let σK : A ≃ₐ[K] A := { (σ : A ≃ₐ[F] A) with commutes' := hfix }
    have h1 := hσ σK
    have h2 : res.codRestrict U hres σK = σ := by
      ext a; rfl
    have h3 : χK σK = χ σ := by
      show χ (res.codRestrict U hres σK) = χ σ
      rw [h2]
    rw [h3, ← IsScalarTower.algebraMap_apply] at h1
    exact h1
