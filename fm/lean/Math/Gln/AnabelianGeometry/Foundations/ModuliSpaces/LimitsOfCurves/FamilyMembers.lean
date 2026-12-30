import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.LevelQuotient
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.FamilyOfSequence
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.UltraproductAutomorphism

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
abbrev familySelfIndex {k : Type} [Field k] {p l g n m : ℕ} (X : ℕ → Cu k (n + 1)) (Q : Type) [Group Q]
    (nu : ∀ i, (X i).TowerGroup₂ l →* Q) : ℕ → (curveSequenceFamily p l g n m X Q nu).I := fun i => i
abbrev familyLimitCurve {k : Type} [Field k] {p l g n m : ℕ} {X : ℕ → Cu k (n + 1)} {Q : Type} [Group Q]
    {nu : ∀ i, (X i).TowerGroup₂ l →* Q} {U : Ultrafilter ℕ} (D : FamilyLimitIsomorphism.GeneralUltralimitData (curveSequenceFamily p l g n m X Q nu) U (familySelfIndex X Q nu)) :
    Cu (UltralimitFunctionField.UP U (FamilyLimitIsomorphism.kS (curveSequenceFamily p l g n m X Q nu))) (n + 1) :=
  ⟨D.Sf, D.As, fun c => D.pl (FamilyLimitIsomorphism.GeneralLabelSequence (curveSequenceFamily p l g n m X Q nu) (familySelfIndex X Q nu) (Fin.cast rfl c))⟩
def E6Q : Prop := ∀ (p l g n : ℕ), p.Prime → l.Prime → p ≠ l → ∀ (k : Type) [Field k] [CharP k p], PadicSections.V.IsAlgebraicOverFiniteField k →
  ∀ X : ℕ → Cu k (n + 1), (∀ i, InRigidRange g (X i)) → ∀ (U : Ultrafilter ℕ) (j : ℕ),
    ∃ i₀, ∀ᶠ i in (U : Filter ℕ), Nonempty ((X i).DeJ l j ≃* (X i₀).DeJ l j)
def E6L : Prop := ∀ (p l g n m : ℕ), p.Prime → l.Prime → p ≠ l → ∀ (k : Type) [Field k] [CharP k p] [ExpChar k p]
  [IsAlgClosed k], PadicSections.V.IsAlgebraicOverFiniteField k → ∀ (X : ℕ → Cu k (n + 1)) (Q : Type) [Group Q] (nu : ∀ i, (X i).TowerGroup₂ l →* Q),
  (∀ i, InRigidRange g (X i)) → (∀ i, Function.Surjective (nu i)) → (∀ i, (nu i).ker = FrattiniFrame.frattiniSeries₂ ((X i).TowerGroup₂ l) l m) →
  ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite → ∀ D : FamilyLimitIsomorphism.GeneralUltralimitData (curveSequenceFamily p l g n m X Q nu) U (familySelfIndex X Q nu),
  ∀ (φ : ∀ i, (X i).A ≃+* (X i).A) (d : ℕ → ℕ), (∀ i, (X i).IsFrobeniusOfExponent₂ (p ^ d i) (φ i)) → ∀ Φ : D.As ≃+* D.As,
  (∀ a, D.J (Φ a) = UltraproductAutomorphism.upMap (R := fun i => (X i).A) φ (D.J a)) →
  (familyLimitCurve D).FixesLabelledPlacesOver Φ (UltraproductAutomorphism.upMap fun i => iterateFrobeniusEquiv k p (d i)) →
  ∀ᶠ i in (U : Filter ℕ), MtJ l (familyLimitCurve D) (X i) m Φ (φ i)

end
end LabelledCurveModuli
end G
end PadicSections
