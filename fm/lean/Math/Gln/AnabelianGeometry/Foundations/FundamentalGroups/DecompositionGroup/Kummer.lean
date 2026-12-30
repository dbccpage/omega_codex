import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DecompositionGroup.Defs

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR SpecialisationGaussData PlaceDecompositionGroup Polynomial

def ExistsKummerGeneratorIrreducible : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ P : Pre l a u,
      ∀ N : Subgroup (MarkedLineGaloisGroup l a), IsOpen (N : Set (MarkedLineGaloisGroup l a)) → N.Normal → N.index = l →
        ∃ (y : MarkedLineTower l a) (f : RatFunc (HE.Cl K)) (hf : f ∈ P.Ot), (∀ ν ∈ N, ν y = y) ∧
          (∃ σ : MarkedLineGaloisGroup l a, σ y ≠ y) ∧ y ^ l = algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f ∧
          Irreducible (X ^ l - C (IsLocalRing.residue P.Ot ⟨f, hf⟩))

def KummerValuationExtensionUnique : Prop :=
  ∀ (L M : Type) [Field L] [Field M] [Algebra L M] (Ot : ValuationSubring L) (l : ℕ), l.Prime →
    ∀ (y : M) (f : L) (hf : f ∈ Ot), y ^ l = algebraMap L M f →
      Irreducible (X ^ l - C (IsLocalRing.residue Ot ⟨f, hf⟩)) →
      ∀ W1 W2 : ValuationSubring M, W1.comap (algebraMap L M) = Ot → W2.comap (algebraMap L M) = Ot →
        ∀ z ∈ IntermediateField.adjoin L ({y} : Set M), z ∈ W1 ↔ z ∈ W2

def ValuationRingsConjugateOverKummer : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), l.Prime →
    ∀ (y : MarkedLineTower l a) (W1 W2 : ValuationSubring (MarkedLineTower l a)),
      (∀ z ∈ IntermediateField.adjoin (RatFunc (HE.Cl K)) ({y} : Set (MarkedLineTower l a)), z ∈ W1 ↔ z ∈ W2) →
      ∃ ν : MarkedLineGaloisGroup l a, (∀ z ∈ IntermediateField.adjoin (RatFunc (HE.Cl K)) ({y} : Set (MarkedLineTower l a)), ν z = z) ∧
        ∀ x, x ∈ W2 ↔ ν x ∈ W1

theorem kummerDecompositionNotLeIndexPrime_of (hS : ExistsKummerGeneratorIrreducible) (hU : KummerValuationExtensionUnique) (hT : ValuationRingsConjugateOverKummer) : KummerDecompositionNotLeIndexPrime := by
  intro K _ p l n a u hl hn ha hu P N hNo hNn hNi hle
  obtain ⟨y, f, hf, hyN, ⟨σ, hσ⟩, hyf, hirr⟩ := hS K p l n a u hl hn ha hu P N hNo hNn hNi
  let W2 : ValuationSubring (MarkedLineTower l a) := P.w.comap (σ.symm.toAlgHom.toRingHom)
  have hW2 : ∀ x, x ∈ W2 ↔ σ.symm x ∈ P.w := fun x => Iff.rfl
  have hW2o : W2.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) = P.Ot := by
    ext r
    rw [ValuationSubring.mem_comap, hW2, AlgEquiv.commutes, ← P.wOver]
    rfl
  have hag := hU (RatFunc (HE.Cl K)) (MarkedLineTower l a) P.Ot l hl y f hf hyf hirr P.w W2 P.wOver hW2o
  obtain ⟨ν, hνy, hνW⟩ := hT K l n a hl y P.w W2 hag
  have hmem : ν * σ ∈ PlaceStabiliserSubgroup l P := by
    intro z
    have := hνW (σ z)
    rw [hW2, show σ.symm (σ z) = z from σ.symm_apply_apply z] at this
    rw [AlgEquiv.mul_apply]; exact this.symm
  have hN := hle hmem
  have h1 := hyN _ hN
  rw [AlgEquiv.mul_apply] at h1
  have h2 := hνy y (IntermediateField.mem_adjoin_simple_self _ y)
  apply hσ
  have h3 : ν (σ y) = ν y := by rw [h1, h2]
  exact ν.injective h3

end G
end PadicSections
