import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.CompactGroupStatements

noncomputable section
namespace PadicSections
namespace G
namespace Fin0
open B HR GenusZeroSpecialisation
variable {K : Type} [Field K]

def PtQ (l : ℕ) (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring (TM K l)) : Prop :=
  (∃ w, IsGaussExtensionOver l u w ∧ V ≤ w ∧ V ≠ w) ∧ ∀ c ∈ u, cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ V

def Pt1Q (l : ℕ) (W : Subgroup (HE.GK K)) (S : Set (ValuationSubring K)) (s : W →* TripodPairGroup K l) : Prop :=
  ∀ (p : ℕ) (g : W) (u : ValuationSubring (HE.Cl K)), p.Prime → u ≠ ⊤ → HE.below u ∉ S →
    HE.Fr p (g : HE.GK K) u 1 → ∃ V, PtQ l u V ∧ PreservesValuationSubring (s g) V

def IsCuspidalSection (l : ℕ) {W : Subgroup (HE.GK K)} (s : W →* TripodPairGroup K l) : Prop :=
  ∃ V : ValuationSubring (TM K l), (∀ c : HE.Cl K, cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ V) ∧
    (V.valuation (tM l (GenusZeroFrobeniusCriterion.a3 K)) < 1 ∨ V.valuation (tM l (GenusZeroFrobeniusCriterion.a3 K) - 1) < 1 ∨ tM l (GenusZeroFrobeniusCriterion.a3 K) ∉ V) ∧
    ∀ g, PreservesValuationSubring (s g) V

end Fin0
open NrLE

def Fin0P : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ ss : ℕ → ((⊤ : Subgroup (HE.GK K)) →* Fin0.TripodPairGroup K l), (∀ i, Fin0.IsSectionInertiaCommuting l ⊤ S (ss i)) →
    (∀ i, Fin0.Pt1Q l ⊤ S (ss i)) → (∃ i, Fin0.IsCuspidalSection l (ss i)) ∨ ∃ i j, i ≠ j ∧ Fin0.IsConjugateSectionByKernel (ss i) (ss j)

structure OrbitOriginData {D H : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group H]
    [TopologicalSpace H] (al : H →* MulAut D) (Z : Subgroup D) (R : Set (H × D)) : Prop where
  cont : Continuous fun p : H × D => al p.1 p.2
  closed : IsClosed R
  tot : ∀ g, ∃ y, (g, y) ∈ R
  one : ((1 : H), (1 : D)) ∈ R
  mul : ∀ g h y y', (g, y) ∈ R → (h, y') ∈ R → (g * h, al g y' * y) ∈ R
  fib : ∀ g y y', (g, y) ∈ R → ((g, y') ∈ R ↔ y⁻¹ * y' ∈ Z)
  z1 : ∀ z ∈ Z, z ∈ ClosedLowerCentralTerm D 2 → z = 1
  z2 : ∀ y (N : ℕ), N ≠ 0 → (∃ z ∈ Z, y ^ N * z⁻¹ ∈ ClosedLowerCentralTerm D 2) → ∃ z ∈ Z, y * z⁻¹ ∈ ClosedLowerCentralTerm D 2

def CompactGroupCosetActionStatement : Prop :=
  ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    (I : Type) (x : I → D), Gen x → Sep D → Fin0.GradedTorsionFree D →
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (m : ℕ) (al : Fin m → H →* MulAut D) (Z : Fin m → Subgroup D) (R : Fin m → Set (H × D)),
    (∀ k, OrbitOriginData (al k) (Z k) (R k)) →
  ∀ L : Set H, (∀ h ∈ L, (∀ k, ∃ q, Fin0.FgSc x (al k) h q) ∧ ∃ k b, (h, (al k h b)⁻¹ * b) ∈ R k) →
    closure {g : H | ∃ h ∈ L, ∃ τ : H, ∃ n : ℤ, g = τ * h ^ n * τ⁻¹} = Set.univ →
  ∃ k b, ∀ g, (g, (al k g b)⁻¹ * b) ∈ R k

def CompactGroupCosetActionAscent : Prop :=
  ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    (I : Type) (x : I → D), Gen x → Sep D → Fin0.GradedTorsionFree D →
  ∀ (H : Type) [Group H] [TopologicalSpace H] (al : H →* MulAut D) (Z : Subgroup D) (R : Set (H × D)),
    OrbitOriginData al Z R → ∀ N : Subgroup H, N.Normal → ∀ h0 ∈ N, ∀ q, Fin0.FgSc x al h0 q →
    ∀ b, (∀ g ∈ N, (g, (al g b)⁻¹ * b) ∈ R) → ∀ g, (g, (al g b)⁻¹ * b) ∈ R

end G
end PadicSections
