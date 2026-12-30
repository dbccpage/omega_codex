import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FunctionField

noncomputable section

namespace PadicSections
namespace G

open B

def GaussRingAndPointRestriction : Prop :=
  ∀ (k₁ F F' : Type) [Field k₁] [Field F] [Field F'] [Algebra k₁ F] [Algebra F F'] [Algebra k₁ F']
    [IsScalarTower k₁ F F'] (p : ℕ) (O : ValuationSubring k₁) (z : F), FiniteDimensional F F' →
    GrdSet (k₁ := k₁) p z → GrdSet (k₁ := k₁) p (algebraMap F F' z) →
    (∀ W', GrdGauss O (algebraMap F F' z) W' → GrdGauss O z (W'.comap (algebraMap F F'))) ∧
    (∀ u' W' : ValuationSubring F', GrdGauss O (algebraMap F F' z) W' → u' < W' →
      u'.comap (algebraMap F F') < W'.comap (algebraMap F F')) ∧
    (∀ u' u'' : ValuationSubring F', samePointClass O (algebraMap F F' z) u' u'' →
      samePointClass O z (u'.comap (algebraMap F F')) (u''.comap (algebraMap F F')))

def GaussRingAndPointExtension : Prop :=
  ∀ (k₁ F F' : Type) [Field k₁] [Field F] [Field F'] [Algebra k₁ F] [Algebra F F'] [Algebra k₁ F']
    [IsScalarTower k₁ F F'] (p : ℕ) (O : ValuationSubring k₁) (z : F), FiniteDimensional F F' →
    GrdSet (k₁ := k₁) p z → GrdSet (k₁ := k₁) p (algebraMap F F' z) →
    (∀ W, GrdGauss O z W → ∃ W', GrdGauss O (algebraMap F F' z) W' ∧ W'.comap (algebraMap F F') = W) ∧
    ∀ u W : ValuationSubring F, GrdGauss O z W → u < W → u.comap (algebraMap k₁ F) = O →
      ∃ u' W' : ValuationSubring F', GrdGauss O (algebraMap F F' z) W' ∧ u' < W' ∧
        u'.comap (algebraMap F F') = u ∧ u'.comap (algebraMap k₁ F') = O

def GaussRingAndPointGaloisInvariance : Prop :=
  ∀ (k₁ F F' : Type) [Field k₁] [Field F] [Field F'] [Algebra k₁ F] [Algebra F F'] [Algebra k₁ F']
    [IsScalarTower k₁ F F'] (p : ℕ) (O : ValuationSubring k₁) (z : F),
    GrdSet (k₁ := k₁) p (algebraMap F F' z) → ∀ σ : F' ≃ₐ[F] F',
    (∀ W', GrdGauss O (algebraMap F F' z) W' →
      GrdGauss O (algebraMap F F' z) (W'.comap σ.toAlgHom.toRingHom)) ∧
    (∀ u' u'' : ValuationSubring F', samePointClass O (algebraMap F F' z) u' u'' →
      samePointClass O (algebraMap F F' z) (u'.comap σ.toAlgHom.toRingHom) (u''.comap σ.toAlgHom.toRingHom))

def SeparatingElementDescent : Prop :=
  ∀ (k₁ F F' : Type) [Field k₁] [Field F] [Field F'] [Algebra k₁ F] [Algebra F F'] [Algebra k₁ F']
    [IsScalarTower k₁ F F'] (p : ℕ) (z' : F'), FiniteDimensional F F' → IsGalois F F' →
    IsFunField k₁ F → GrdSet (k₁ := k₁) p z' → (∀ σ : F' ≃ₐ[F] F', σ z' = z') →
    ∃ z : F, algebraMap F F' z = z' ∧ GrdSet (k₁ := k₁) p z

def FiniteExtensionIsFunField : Prop :=
  ∀ (k₁ F F' : Type) [Field k₁] [IsAlgClosed k₁] [Field F] [Field F'] [Algebra k₁ F] [Algebra F F']
    [Algebra k₁ F'] [IsScalarTower k₁ F F'], FiniteDimensional F F' → IsFunField k₁ F →
    IsFunField k₁ F'

theorem finiteExtensionIsFunField_holds : FiniteExtensionIsFunField := by
  intro k₁ F F' _ _ _ _ _ _ _ _ hfin hF
  exact ConstantExtensionFunctionField.funField (ka := k₁) (E := F) (E₁ := F') (c := k₁) (k := k₁) (L := F') hF
    (AlgHom.id k₁ F') (by
      rw [eq_top_iff]
      intro x _
      exact Algebra.subset_adjoin ⟨x, rfl⟩)

end G
end PadicSections
