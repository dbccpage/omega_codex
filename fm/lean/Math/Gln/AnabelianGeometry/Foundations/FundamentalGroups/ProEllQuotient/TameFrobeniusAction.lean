import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.FrobeniusConjugates
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

abbrev NrLCoreI (n : ℕ) : Type := {i : Fin n // i.1 ≠ 2}

def nrLCoreX {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} {π : E →* HE.GK K} (c : Fin n → π.ker) (l : ℕ) (a : Fin n → Option (HE.Cl K))
    (be : π.ker →* HR.MarkedLineGaloisGroup l a) : NrLCoreI n → HR.MarkedLineGaloisGroup l a :=
  fun i => be (c i.1)

def ConjugationDescendsToProL : Prop :=
  ∀ (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] (n : ℕ) (π : E →* HE.GK K), Continuous π →
    ∀ (c : Fin n → π.ker) (l : ℕ) (a : Fin n → Option (HE.Cl K)) (be : π.ker →* HR.MarkedLineGaloisGroup l a),
    IsProLQuotientMatchingInertia π c l a be → ∀ e : E, ∃ ρ : HR.MarkedLineGaloisGroup l a ≃ₜ* HR.MarkedLineGaloisGroup l a, ∀ f : π.ker,
      ρ (be f) = be ⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩

def TameFrobeniusActionOnGenerators : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be →
      ∀ (g : HE.GK K) (d : ℕ), 1 ≤ d → (∀ z ∈ HE.kSet (K := K) p, g z = z ^ (p ^ d)) →
      ∀ gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a gh →
        (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)) →
        ∀ i : NrLCoreI n, ∃ y : HR.MarkedLineGaloisGroup l a,
          twIsConj gh (nrLCoreX c l a be i) (y * nrLCoreX c l a be i ^ (p ^ d) * y⁻¹)

def FiniteInertiaGeneratorsGenerate : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be →
      NrLE.Gen (nrLCoreX c l a be)

def GeneratorCentralizerProcyclic : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be →
      NrLE.Ce (nrLCoreX c l a be)

def InertiaIndependentModCommutator : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be →
      NrLE.AbelianizationIndependence (nrLCoreX c l a be)

def LowerCentralGradedTorsionFree₂ : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be →
      ∀ j : ℕ, 2 ≤ j → ∀ y ∈ NrLE.ClosedLowerCentralTerm (HR.MarkedLineGaloisGroup l a) j, ∀ N : ℕ, N ≠ 0 →
        y ^ N ∈ NrLE.ClosedLowerCentralTerm (HR.MarkedLineGaloisGroup l a) (j + 1) → y ∈ NrLE.ClosedLowerCentralTerm (HR.MarkedLineGaloisGroup l a) (j + 1)

def AbelianizationModInertiaTorsionFree : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be →
      ∀ i0 : NrLCoreI n, ∀ N : ℕ, N ≠ 0 → ∀ v w : NrLCoreI n → HR.MarkedLineGaloisGroup l a,
        (∀ i, w i ∈ NrLE.ZpowersClosure (nrLCoreX c l a be) i) →
        (∀ i, v i ^ N * w i * (w i0)⁻¹ ∈ NrLE.ClosedLowerCentralTerm (HR.MarkedLineGaloisGroup l a) 2) →
        ∃ z : NrLCoreI n → HR.MarkedLineGaloisGroup l a, (∀ i, z i ∈ NrLE.ZpowersClosure (nrLCoreX c l a be) i) ∧
          ∀ i, v i * z i * (z i0)⁻¹ ∈ NrLE.ClosedLowerCentralTerm (HR.MarkedLineGaloisGroup l a) 2

end GenusZeroPrimeToP
end G
end PadicSections
