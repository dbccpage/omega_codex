import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Statements

noncomputable section

namespace PadicSections
namespace G

open B

def SeparatingElementExists : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime →
  ∀ (k₁ F F' : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field F] [Algebra k₁ F] [Field F']
    [Algebra F F'] [Algebra k₁ F'] [IsScalarTower k₁ F F'],
    (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
    IsFunField k₁ F → FiniteDimensional F F' → IsGalois F F' →
    ∀ O : ValuationSubring k₁,
    (∀ σ : F' ≃ₐ[F] F', σ ≠ 1 → ∀ u : ValuationSubring F',
      valuationLiesOverAlong (algebraMap k₁ F') O u → u.comap σ.toAlgHom.toRingHom ≠ u) →
    ∀ (k : ℕ) (w : Fin k → ValuationSubring F) (gs : Fin k → ℤ),
      (∀ i, grdOneGood (algebraMap k₁ F) O (w i) (gs i)) →
    ∃ z : F, GrdSet (k₁ := k₁) p z ∧ GrdSet (k₁ := k₁) p (algebraMap F F' z) ∧
      (∀ i, GrdGauss O z (w i)) ∧
      ∀ σ : F' ≃ₐ[F] F', σ ≠ 1 → ∀ u ∈ pointsBelowGaussRings O (algebraMap F F' z),
        ¬ samePointClass O (algebraMap F F' z) u (u.comap σ.toAlgHom.toRingHom)

def SeparatingElementBound : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime →
  ∀ (k₁ F F' : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field F] [Algebra k₁ F] [Field F']
    [Algebra F F'] [Algebra k₁ F'] [IsScalarTower k₁ F F'],
    IsFunField k₁ F → FiniteDimensional F F' → IsGalois F F' →
    ∀ O : ValuationSubring k₁, GrdRankOne O →
    (∀ σ : F' ≃ₐ[F] F', σ ≠ 1 → ∀ u : ValuationSubring F',
      valuationLiesOverAlong (algebraMap k₁ F') O u → u.comap σ.toAlgHom.toRingHom ≠ u) →
    ∀ z : F, GrdSet (k₁ := k₁) p z → GrdSet (k₁ := k₁) p (algebraMap F F' z) →
    (∀ σ : F' ≃ₐ[F] F', σ ≠ 1 → ∀ u ∈ pointsBelowGaussRings O (algebraMap F F' z),
        ¬ samePointClass O (algebraMap F F' z) u (u.comap σ.toAlgHom.toRingHom)) →
    ∀ m : ℕ, Nat.card ((F' ≃ₐ[F] F') →* Multiplicative (ZMod l)) = l ^ m →
    ∀ g : ℤ, IsGenus k₁ F g →
    ∀ (k : ℕ) (w : Fin k → ValuationSubring F) (gs : Fin k → ℤ), Function.Injective w →
      (∀ i, 1 ≤ gs i ∧ grdOneGood (algebraMap k₁ F) O (w i) (gs i)) → (∀ i, GrdGauss O z (w i)) →
      (m : ℤ) + ∑ i, gs i ≤ g

theorem freeActionTwoFieldBound_of_separatingElement (hZ : SeparatingElementExists) (hB : SeparatingElementBound) :
    FreeActionTwoFieldBound := by
  intro p l hp hl k₁ F F' _ _ _ _ _ _ _ hfg hF hfin hgal O hO hfree m hm g hg k w gs hw hgs
  let _ : Algebra k₁ F' := ((algebraMap F F').comp (algebraMap k₁ F)).toAlgebra
  have : IsScalarTower k₁ F F' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨z, hzS, hzS', hzW, hcl⟩ :=
    hZ p l hp hl k₁ F F' hfg hF hfin hgal O hfree k w gs (fun i => (hgs i).2)
  exact hB p l hp hl k₁ F F' hF hfin hgal O hO hfree z hzS hzS' hcl m hm g hg k w gs hw hgs hzW

end G
end PadicSections
