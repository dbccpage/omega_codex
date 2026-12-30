import Gln.AnabelianGeometry.Foundations.ModuliSpaces.FrobeniusMatching.CanonicalElements
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.BoundedOrderGroups

namespace PadicSections
namespace G
namespace FrobeniusMatchingMonomialMatrix
open B HR LabelledCurveModuli FixedPointSeriesCongruence UltraproductAutomorphism
noncomputable section

def xe {k : Type} [Field k] {n ρ : ℕ} (X : Cu k (n + 1)) (E : Fin ρ → HPlace k X.L) : Cu k (n + ρ + 1) :=
  ⟨X.L, X.A, fun c => Sum.elim X.S E (finSumFinEquiv.symm (Fin.cast (by omega) c))⟩

def MatchForAddedMarkedPlaces : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (k : Type) [Field k] [CharP k p], PadicSections.V.IsAlgebraicOverFiniteField k →
  ∀ (τ : TestDatum l (n + 1)) (X : ℕ → Cu k (n + 1)) (φ : ∀ i, (X i).A ≃+* (X i).A) (d : ℕ → ℕ) (x : ∀ i, ℕ → (X i).L)
    (y : ℕ → CanonicalBasisIndex g n → k) (ζ : ℕ → k), (∀ i, InRigidRange g (X i) ∧ (X i).IsFrobeniusOfExponent₂ (p ^ d i) (φ i) ∧ (X i).IsCanonicalBasis g (x i) (y i) ∧
      IsPrimitiveRoot (ζ i) (l ^ τ.b)) → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
  (∀ᶠ i in (U : Filter ℕ), ζ i ^ p ^ d i = ζ i) → ∀ (ρ : ℕ) (E : Fin ρ → ∀ i, HPlace k (X i).L) (π : Equiv.Perm (Fin ρ)),
  (∀ i, Function.Injective (Sum.elim (X i).S fun a => E a i)) →
  (∀ᶠ i in (U : Filter ℕ), ∀ a, (X i).CarriesPlaceTo₂ (φ i) (E a i) (E (π a) i)) →
  ∀ (Q : Type) [Group Q] (nu : ∀ i, (xe (X i) fun a => E a i).TowerGroup₂ l →* Q), (∀ i, Function.Surjective (nu i)) →
  (∀ i, (nu i).ker = FrattiniFrame.frattiniSeries₂ ((xe (X i) fun a => E a i).TowerGroup₂ l) l (Nat.card τ.Γ)) →
  ∃ (Y : Cu (UltralimitFunctionField.UP U fun _ => k) (n + 1)) (xs : ℕ → Y.L) (z : (UltralimitFunctionField.UP U fun _ => k) ≃+* UltralimitFunctionField.UP U fun _ => k) (ψ : Y.A ≃+* Y.A)
    (pl : (∀ i, HPlace k (X i).L) → HPlace (UltralimitFunctionField.UP U fun _ => k) Y.L), InRigidRange g Y ∧ Y.IsCanonicalBasis g xs (fun a => UltralimitFunctionField.mk U fun i => y i a) ∧
    Y.FixesLabelledPlacesOver ψ z ∧ (∀ f : ℕ → k, z (UltralimitFunctionField.mk U f) = UltralimitFunctionField.mk U fun i => f i ^ p ^ d i) ∧ Function.Surjective pl ∧
    (∀ V V', pl V = pl V' ↔ ∀ᶠ i in (U : Filter ℕ), V i = V' i) ∧ (∀ c, pl (fun i => (X i).S c) = Y.S c) ∧
    (∀ V j, valAt (pl V) (xs j) = UltralimitFunctionField.mk U fun i => valAt (V i) (x i j)) ∧ ∀ (𝒜 : Set (Fin τ.r → Fin ρ)) e, ∀ᶠ i in (U : Filter ℕ),
      cw (X i) τ (ζ i) (φ i) (((fun a => E a i) ∘ ·) '' 𝒜) e = cw Y τ (UltralimitFunctionField.mk U ζ) ψ (((fun a => pl (E a)) ∘ ·) '' 𝒜) e

def LevelQuotientKernelLe : Prop := ∀ (k : Type) [Field k] (n l : ℕ) (X : Cu k n), l.Prime → IsAlgClosed X.A →
  Algebra.IsAlgebraic X.L X.A → ∀ rs : X.G →* X.TowerGroup₂ l, Continuous rs → Function.Surjective rs →
  (∀ N : Subgroup X.G, N.Normal → IsOpen (N : Set X.G) → (∃ a, N.index = l ^ a) →
    (rs.ker ≤ N ↔ ∀ V ∉ Set.range X.S, X.Can 1 1 V ⊆ N)) →
  ∀ j, (FrattiniFrame.frattiniSeries₂ (X.TowerGroup₂ l) l j).comap rs ≤ LevelQuotientKernel X l (Set.range X.S) j

def AddedMarkedPlacesReduction : Prop := MatchForAddedMarkedPlaces → B1l

end
end FrobeniusMatchingMonomialMatrix
end G
end PadicSections
