import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FixedFieldFixing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FixedFieldGalois
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.Transitivity
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.ChevalleyExtension

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem unramifiedOff_of_fixed_by_stabilizers {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [IsAlgClosed A] [Algebra.IsAlgebraic L A] (S : Set (HPlace k L)) (N : Subgroup (A ≃ₐ[L] A))
    (hstab : ∀ z : HPlace k L, z ∉ S → ∀ O : ValuationSubring A, O.comap (algebraMap L A) = z.1 →
        ∀ si : A ≃ₐ[L] A, (∀ b : A, si b ∈ O ↔ b ∈ O) → si ∈ N)
    (M : IntermediateField L A) [FiniteDimensional L M]
    (hfix : ∀ si ∈ N, ∀ y ∈ M, si y = y) : twUnramOff k L A S M := by
  have : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  have : Normal L A := IsAlgClosure.normal L A
  have : Algebra.IsAlgebraic L M := Algebra.IsAlgebraic.of_finite L M
  have : Algebra.IsAlgebraic M A := Algebra.IsAlgebraic.tower_top (K := L) M
  intro W hW hkW hov
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨fun a => Iff.rfl, fun a _ => by simp⟩, ?_⟩
  rintro g ⟨hg, -⟩
  have hV : W.comap (algebraMap L M) ≠ ⊤ := fun h => hW ((comap_valuationSubring_eq_top_iff W).1 h)
  let z : HPlace k L := ⟨W.comap (algebraMap L M), fun c => hkW c, hV⟩
  have hz : z ∉ S := fun h => hov ⟨z, h, rfl⟩
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_algebraMap_eq (F := M) (M := A) W
  have hOW : ∀ b : M, algebraMap M A b ∈ O ↔ b ∈ W := fun b => by
    rw [← hO]; rfl
  have hOz : O.comap (algebraMap L A) = z.1 := by
    ext x
    change algebraMap L A x ∈ O ↔ algebraMap L M x ∈ W
    rw [IsScalarTower.algebraMap_apply L M A, hOW]
  let si0 : A ≃ₐ[L] A := g.liftNormal A
  have hsi0 : ∀ b : M, si0 (algebraMap M A b) = algebraMap M A (g b) :=
    fun b => AlgEquiv.liftNormal_commutes g A b
  let O2 : ValuationSubring A := O.comap (si0 : A →+* A)
  have hO2 : ∀ x, x ∈ O2 ↔ si0 x ∈ O := fun x => Iff.rfl
  obtain ⟨τ, hτ⟩ := exists_algEquiv_valuationSubring_of_comap_eq (F := M) O O2 (fun a => by
    rw [hO2, hsi0, hOW, hOW, hg])
  let si : A ≃ₐ[L] A := (τ.restrictScalars L).trans si0
  have hsiapp : ∀ x, si x = si0 (τ x) := fun _ => rfl
  have hsiO : ∀ b : A, si b ∈ O ↔ b ∈ O := fun b => by
    rw [hsiapp, ← hO2]; exact hτ b
  have hN : si ∈ N := hstab z hz O hOz si hsiO
  ext y
  have h1 := hfix si hN (y : A) y.2
  have h2 : si (algebraMap M A y) = algebraMap M A (g y) := by
    rw [hsiapp, τ.commutes, hsi0]
  have h3 : algebraMap M A (g y) = algebraMap M A y := h2.symm.trans h1
  exact congrArg Subtype.val ((algebraMap M A).injective h3)

end G
end PadicSections
