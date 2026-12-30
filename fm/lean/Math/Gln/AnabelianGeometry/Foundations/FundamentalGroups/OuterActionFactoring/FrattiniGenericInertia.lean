import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.ProfiniteGaloisGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.StabilizerStable
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.QuotientIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def GenericPointPlaceUnique : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F], IsBaseChangeFunctionField k L A F →
    ∀ P P' : HPlace A F,
      (∀ a : L, P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1) →
      (∀ a : L, P'.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1) →
      P = P'

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

theorem towerEmbeddings_same_image (io io' : twT k L A l S →+* ExtendedTower k L A F AA l S)
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (hio' : ∀ a : L, io' (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (y : twT k L A l S) : ∃ y' : twT k L A l S, io' y = io y' := by
  classical
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  let p := minpoly L y
  let q := p.map (algebraMap L (twT k L A l S))
  have hq : q.Splits := Normal.splits inferInstance y
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral y)
  have hqi0 : q.map io ≠ 0 := Polynomial.map_ne_zero (Polynomial.map_ne_zero hp0)
  have hφ : io.comp (algebraMap L _) = io'.comp (algebraMap L _) :=
    RingHom.ext fun a => (hio a).trans (hio' a).symm
  have hroot : io' y ∈ (q.map io).roots := by
    rw [Polynomial.mem_roots hqi0, Polynomial.IsRoot, Polynomial.map_map, hφ,
      Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval,
      map_zero]
  rw [hq.roots_map_of_injective io.injective, Multiset.mem_map] at hroot
  obtain ⟨y', -, hy'⟩ := hroot
  exact ⟨y', hy'.symm⟩

theorem fixes_adjoin_range_embedding (io io' : twT k L A l S →+* ExtendedTower k L A F AA l S)
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (hio' : ∀ a : L, io' (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (hj : j ∈ EmbeddingFixingSubgroup io)
    (x : ExtendedTower k L A F AA l S) (hx : x ∈ IntermediateField.adjoin F (Set.range io')) :
    j x = x := by
  let Fx : IntermediateField F (ExtendedTower k L A F AA l S) :=
    { toSubalgebra := AlgHom.equalizer (j : ExtendedTower k L A F AA l S →ₐ[F] ExtendedTower k L A F AA l S)
        (AlgHom.id F _)
      inv_mem' := fun x hx => by
        change j x⁻¹ = x⁻¹
        rw [map_inv₀]; exact congrArg (·⁻¹) hx }
  have : IntermediateField.adjoin F (Set.range io') ≤ Fx := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    obtain ⟨y', hy'⟩ := towerEmbeddings_same_image io io' hio hio' y
    change j (io' y) = io' y
    rw [hy']; exact hj y'
  exact this hx

end G
end PadicSections
