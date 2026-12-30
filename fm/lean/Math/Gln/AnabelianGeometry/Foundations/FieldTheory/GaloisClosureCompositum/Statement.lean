import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Defs

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

def hasGaloisExtRationalPlaces (K3 k3 E : Type) [Field K3] [Field k3] [Field E] [Algebra k3 K3]
    [Algebra K3 E] [Algebra k3 E] [IsScalarTower k3 K3 E] (y : K3) (Fs : Finset k3) : Prop :=
  ∃ Kt : IntermediateField K3 E, FiniteDimensional K3 Kt ∧
    IsGalois (IntermediateField.adjoin k3 {(algebraMap K3 Kt y)}) Kt ∧
    B.IsFunField k3 Kt ∧
    (∃ tht : Kt, IsMonogenicModelData k3 (algebraMap K3 Kt y) Fs tht) ∧
    ∀ v ∈ NonUnitPlacesOfTranslates k3 (algebraMap K3 Kt y) Fs, Nat.card (IsLocalRing.ResidueField v) = Nat.card k3

def GaloisExtTransferToClosure : Prop :=
  ∀ (K3 k3 E : Type) [Field K3] [Field k3] [Field E] [Algebra k3 K3]
    [Algebra K3 E] [Algebra k3 E] [IsScalarTower k3 K3 E], Algebra.IsAlgebraic K3 E →
    ∀ (y : K3) (Fs : Finset k3), hasGaloisExtRationalPlaces K3 k3 E y Fs →
      hasGaloisExtRationalPlaces K3 k3 (AlgebraicClosure K3) y Fs

abbrev closureAlgebra {K' : Type} [Field K'] (K3 : IntermediateField K' (Cl K')) (k3 : Type)
    [Field k3] [Algebra k3 K3] : Algebra k3 (Cl K') :=
  ((algebraMap K3 (Cl K')).comp (algebraMap k3 K3)).toAlgebra

theorem isScalarTower_closureAlgebra {K' : Type} [Field K'] (K3 : IntermediateField K' (Cl K'))
    (k3 : Type) [Field k3] [Algebra k3 K3] :
    @IsScalarTower k3 K3 (Cl K') _ _ (closureAlgebra K3 k3).toSMul :=
  @IsScalarTower.of_algebraMap_eq k3 K3 (Cl K') _ _ _ _ _ (closureAlgebra K3 k3) (fun _ => rfl)

def GaloisExtInsideClosure : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2], Finite k → CharP k p → B.IsFunField k K2 → FiniteDimensional K' K2 →
    ∀ y : K2, Transcendental k y → Algebra.IsSeparable (IntermediateField.adjoin k {y}) K2 →
    ∃ N : Polynomial k, N ≠ 0 ∧ ∀ P : Polynomial k, P ≠ 0 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ∣ n →
    ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
    B.IsFunField k3 (constantExtensionInClosure K2 p n) → ∀ Fs : Finset k3, (0 : k3) ∉ Fs →
    (∀ b ∈ Fs, Polynomial.eval₂ (constantsEmbedding₂ K2 k)
      ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') (P * N) = 0) →
    (∀ a : Cl K', a ≠ 0 → Polynomial.eval₂ (constantsEmbedding₂ K2 k) a N = 0 →
      ∃ b ∈ Fs, ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') = a) →
    @hasGaloisExtRationalPlaces (constantExtensionInClosure K2 p n) k3 (Cl K') _ _ _ _ _
      (closureAlgebra (constantExtensionInClosure K2 p n) k3) (isScalarTower_closureAlgebra _ k3)
      (IntermediateField.inclusion (le_constantExtension K2 p n) y) Fs

theorem existsGaloisClosureRationalPlaces_of_insideClosure (hT : GaloisExtTransferToClosure) (hC : GaloisExtInsideClosure) :
    ExistsGaloisClosureRationalPlaces := by
  intro p hp K' _ K2 k _ _ hk hch hF hfd y hy hsep
  obtain ⟨N, hN, hP⟩ := hC p hp K' K2 k hk hch hF hfd y hy hsep
  refine ⟨N, hN, fun P hP0 => ?_⟩
  obtain ⟨n₀, hn₀, h⟩ := hP P hP0
  refine ⟨n₀, hn₀, fun n hn k3 _ _ hk3 hF3 Fs h0 h1 h2 => ?_⟩
  have hc := h n hn k3 hk3 hF3 Fs h0 h1 h2
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  haveI := isScalarTower_closureAlgebra (constantExtensionInClosure K2 p n) k3
  have halg : Algebra.IsAlgebraic (constantExtensionInClosure K2 p n) (Cl K') :=
    Algebra.IsAlgebraic.tower_top (K := K') _
  exact hT _ k3 (Cl K') halg _ Fs hc

end KummerReductionSourceData
end G
end PadicSections
