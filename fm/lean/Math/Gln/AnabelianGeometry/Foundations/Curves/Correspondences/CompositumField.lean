import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.PullbackByEmbeddings
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.FiniteExtensionFunctionField
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
namespace DivisorOrbit
open PadicSections.B
variable {Ω F K F' : Type} [Field Ω] [Field F] [Field K] [Field F'] [Algebra Ω F] [Algebra F K] [Algebra Ω K]
  [IsScalarTower Ω F K] [Algebra Ω F'] (e : F' →ₐ[Ω] K)
variable (F) in
def CompositumField₃ : IntermediateField F K := IntermediateField.adjoin F (Set.range e)
variable (F) in
def qm : F' →ₐ[Ω] CompositumField₃ F e where
  toFun z := ⟨e z, IntermediateField.subset_adjoin _ _ ⟨z, rfl⟩⟩
  map_one' := Subtype.ext (map_one e)
  map_mul' x y := Subtype.ext (map_mul e x y)
  map_zero' := Subtype.ext (map_zero e)
  map_add' x y := Subtype.ext (map_add e x y)
  commutes' c := Subtype.ext (e.commutes c)
variable (F) in
theorem coe_qm (z : F') : ((qm F e z : CompositumField₃ F e) : K) = e z := rfl
def pm : F →ₐ[Ω] CompositumField₃ F e := IsScalarTower.toAlgHom Ω F (CompositumField₃ F e)
theorem coe_pm_eq_algebraMap (x : F) : ((pm e x : CompositumField₃ F e) : K) = algebraMap F K x := rfl
theorem ext_q {X : Type} [Field X] [Algebra F X] (φ₁ φ₂ : CompositumField₃ F e →ₐ[F] X) (h : ∀ z, φ₁ (qm F e z) = φ₂ (qm F e z)) : φ₁ = φ₂ := by
  apply IntermediateField.adjoin_algHom_ext
  rintro _ ⟨z, rfl⟩
  exact h z
end DivisorOrbit

namespace DivisorOrbit
open PadicSections.B
variable {Ω F K F' : Type} [Field Ω] [Field F] [Field K] [Field F'] [Algebra Ω F] [Algebra F K] [Algebra Ω K]
  [IsScalarTower Ω F K] [Algebra Ω F'] (e : F' →ₐ[Ω] K)
theorem fdM [Algebra.IsAlgebraic F K] (hF' : IsFunField Ω F') : FiniteDimensional F (CompositumField₃ F e) := by
  obtain ⟨s, hs⟩ := hF'.1
  have heq : CompositumField₃ F e = IntermediateField.adjoin F (e '' (s : Set F')) := by
    refine le_antisymm ?_ (IntermediateField.adjoin.mono _ _ _ (Set.image_subset_range _ _))
    rw [CompositumField₃, IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ IntermediateField.adjoin Ω (s : Set F') := by rw [hs]; trivial
    have h1 : e z ∈ (IntermediateField.adjoin Ω (s : Set F')).map e := ⟨z, hz, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have h2 : IntermediateField.adjoin Ω (e '' (s : Set F')) ≤ (IntermediateField.adjoin F (e '' (s : Set F'))).restrictScalars Ω := by
      rw [IntermediateField.adjoin_le_iff]; intro y hy
      exact IntermediateField.subset_adjoin F _ hy
    exact h2 h1
  have : Finite (e '' (s : Set F')) := (s.finite_toSet.image _).to_subtype
  have hfd := IntermediateField.finiteDimensional_adjoin (K := F) (S := e '' (s : Set F'))
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  rw [heq]; exact hfd
theorem isFunField_compositumField [IsAlgClosed Ω] [Algebra.IsAlgebraic F K] (hF : IsFunField Ω F) (hF' : IsFunField Ω F') : IsFunField Ω (CompositumField₃ F e) := by
  have := fdM (F := F) e hF'
  exact PadicSections.G.isFunField_of_finiteDimensional₃ hF
end DivisorOrbit
end PadicSections.G.LocalCurveModels
