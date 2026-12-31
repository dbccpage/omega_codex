import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G
namespace ConstantExtensionClosed

open scoped TensorProduct
open IntermediateField

theorem tr_int {A X B Y : Type} [CommRing A] [CommRing X] [CommRing B] [CommRing Y]
    [Algebra A X] [Algebra B Y] (g : X →+* Y) (h : A →+* B)
    (hc : ∀ a, g (algebraMap A X a) = algebraMap B Y (h a)) {e : X} (he : IsIntegral A e) :
    IsIntegral B (g e) := by
  obtain ⟨p, hm, hp⟩ := he
  refine ⟨p.map h, hm.map h, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap B Y).comp h = g.comp (algebraMap A X) := RingHom.ext fun a => (hc a).symm
  rw [this, ← Polynomial.hom_eval₂, hp, map_zero]

variable {ka E E₁ c k L : Type} [Field ka] [Field E] [Field E₁] [Field c] [Field k] [Field L]
  [Algebra ka E] [Algebra E E₁] [Algebra ka E₁] [IsScalarTower ka E E₁] [Algebra ka c]
  [Algebra c E₁] [IsScalarTower ka c E₁] [Algebra.IsAlgebraic ka c] [Algebra c k]
  [Algebra.IsAlgebraic c k] [Algebra k L] [Algebra c L] [IsScalarTower c k L]

theorem fg (hE : B.IsFunField ka E) [FiniteDimensional E E₁] (f : E₁ →ₐ[c] L)
    (hgen : Algebra.adjoin k (Set.range f) = ⊤) : (⊤ : IntermediateField k L).FG := by
  have h1 : Algebra.EssFiniteType ka E := fg_top_iff.1 hE.1
  have h2 : Algebra.EssFiniteType ka E₁ := Algebra.EssFiniteType.comp ka E E₁
  have h3 : Algebra.EssFiniteType c E₁ := Algebra.EssFiniteType.of_comp ka c E₁
  let φ : k ⊗[c] E₁ →ₐ[k] L :=
    Algebra.TensorProduct.lift (Algebra.ofId k L) f (fun _ _ => Commute.all _ _)
  have hs : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    refine ⟨1 ⊗ₜ y, ?_⟩
    simp [φ]
  exact fg_top_iff.2 (Algebra.EssFiniteType.of_surjective φ hs)

theorem transc {t : E} (ht : Transcendental ka t) (f : E₁ →ₐ[c] L) :
    Transcendental k (f (algebraMap E E₁ t)) := by
  intro hx
  have h1 : IsIntegral c (f (algebraMap E E₁ t)) := isIntegral_trans (A := k) _ hx.isIntegral
  have h2 : IsIntegral c (algebraMap E E₁ t) := (isIntegral_algHom_iff f f.toRingHom.injective).1 h1
  have h3 : IsIntegral ka (algebraMap E E₁ t) := isIntegral_trans (A := c) _ h2
  have h4 : IsIntegral ka t := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ka E E₁)
    (algebraMap E E₁).injective).1 h3
  exact ht h4.isAlgebraic

theorem closed [IsAlgClosed k] (a : L) (ha : IsAlgebraic k a) : a ∈ Set.range (algebraMap k L) :=
  minpoly.mem_range_of_degree_eq_one k a
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral))

end ConstantExtensionClosed
end G
end PadicSections
