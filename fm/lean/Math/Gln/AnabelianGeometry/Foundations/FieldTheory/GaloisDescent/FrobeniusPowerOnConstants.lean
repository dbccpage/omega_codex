import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.ConstantLevelsOpen
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.CyclotomicCharacter
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.FrobeniusOnConstants

namespace PadicSections
namespace G

theorem exists_aut_eq_frobenius_pow_on_constants (ka K L : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    [Field L] [Algebra K L] (m : ℕ) (hm : 1 ≤ m) (g : L ≃ₐ[K] L) : ∃ j : ℕ,
      ∀ x : L, x ^ (Nat.card ka ^ m) = x → g x = x ^ (Nat.card ka ^ j) := by
  classical
  have := Fintype.ofFinite ka
  obtain ⟨hp, k, hk1, hk⟩ := CyclotomicCharacterLemmas.card_eq ka
  have : Fact (ringChar ka).Prime := ⟨hp⟩
  have : CharP ka (ringChar ka) := ringChar.charP ka
  have : CharP K (ringChar ka) := charP_of_injective_algebraMap (algebraMap ka K).injective _
  have : CharP L (ringChar ka) :=
    charP_of_injective_algebraMap (algebraMap K L).injective _
  let f : L →+* L := iterateFrobenius L (ringChar ka) (k * m)
  have hf : ∀ x, f x = x ^ (Nat.card ka ^ m) := by
    intro x
    simp only [f, iterateFrobenius_def, hk, pow_mul]
  let T : Subfield L := f.eqLocusField (RingHom.id _)
  have hT : ∀ x, x ∈ T ↔ x ^ (Nat.card ka ^ m) = x := by
    intro x
    show f x = x ↔ _
    rw [hf]
  have : Finite T :=
    ((ConstantFieldLevels.finite_S ka L m hm).subset (fun x hx => (hT x).1 hx)).to_subtype
  let ι : ka →+* L := (algebraMap K L).comp (algebraMap ka K)
  have hι : ∀ a, ι a ∈ T := by
    intro a
    rw [hT, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
  letI : Algebra ka T := (ι.codRestrict T hι).toAlgebra
  have hgT : ∀ x ∈ T, g x ∈ T := by
    intro x hx
    rw [hT] at hx ⊢
    rw [← map_pow, hx]
  let ρ : T →ₐ[ka] T :=
    { toFun := fun x => ⟨g x, hgT x x.2⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun x y => Subtype.ext (map_mul g (x : L) (y : L))
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun x y => Subtype.ext (map_add g (x : L) (y : L))
      commutes' := fun r => Subtype.ext (g.commutes (algebraMap ka K r)) }
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow ka T).2 ρ
  refine ⟨n.1, fun x hx => ?_⟩
  have h1 := congrArg (fun φ : T →ₐ[ka] T => ((φ ⟨x, (hT x).2 hx⟩ : T) : L)) hn
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at h1
  rw [Nat.card_eq_fintype_card]
  exact h1.symm

end G
end PadicSections
