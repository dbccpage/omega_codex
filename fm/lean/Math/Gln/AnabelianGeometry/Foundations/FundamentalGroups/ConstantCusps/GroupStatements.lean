import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

def actsInnerOn {E : Type} [Group E] (F : Subgroup E) (e : E) : Prop :=
  ∃ f ∈ F, ∀ x ∈ F, e * x * e⁻¹ = f * x * f⁻¹

def actsTriviallyModulo {E : Type} [Group E] (F N : Subgroup E) (e : E) : Prop :=
  ∀ x ∈ F, e * x * e⁻¹ * x⁻¹ ∈ N

def isFinGenProL {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (l : ℕ) (F : Subgroup E) : Prop :=
  (∀ j, ∃ a : ℕ, ((frattiniSeries l F j).subgroupOf F).index = l ^ a) ∧ ∀ x ∈ F, (∀ j, x ∈ frattiniSeries l F j) → x = 1

def FrattiniTrivialLiftsOpen : Prop := ∀ (l : ℕ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (π : E →* G), l.Prime → Continuous π → Function.Surjective π →
    isFinGenProL l π.ker →
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ e : E, π e ∈ H → actsTriviallyModulo π.ker (frattiniSeries l π.ker 1) e

def BurnsideFrattiniSeriesPower : Prop := ∀ (l : ℕ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (F : Subgroup E), l.Prime → F.Normal →
    IsClosed (F : Set E) → isFinGenProL l F → ∀ e : E, actsTriviallyModulo F (frattiniSeries l F 1) e →
    ∀ j, ∃ a : ℕ, actsTriviallyModulo F (frattiniSeries l F j) (e ^ (l ^ a))

def InnerOfProLPartInner : Prop := ∀ (l : ℕ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (F : Subgroup E), l.Prime → F.Normal →
    IsClosed (F : Set E) → isFinGenProL l F → ∀ e : E,
    (∀ j, ∃ a : ℕ, actsTriviallyModulo F (frattiniSeries l F j) (e ^ (l ^ a))) →
    (∀ e' ∈ (Subgroup.zpowers e).topologicalClosure,
      (∀ N : Subgroup E, IsOpen (N : Set E) → ∃ a : ℕ, e' ^ (l ^ a) ∈ N) → actsInnerOn F e') →
    actsInnerOn F e

def SemidirectFrobeniusConjugacy : Prop := ∀ (p l : ℕ) (K : Type) [Field K], p.Prime → l.Prime → p ≠ l →
    CharP (HE.Cl K) p → ∀ (H : Subgroup (HE.GK K)) (q f : ℕ), IsClosed (H : Set (HE.GK K)) → 1 ≤ f → q = p ^ f → q % l = 1 →
    (∀ s ∈ H, ∀ x ∈ HE.kSet (K := K) p, x ^ q = x → s x = x) →
    (∃ g ∈ H, ∀ x ∈ HE.kSet (K := K) p, g x = x ^ q) →
    ∀ (ι : Type) [Fintype ι] (Xi : ι → ℕ → HE.GK K → HE.Cl K),
      (∀ j c, ∀ g ∈ HE.barPart (K := K) p H, Xi j c g ^ (l ^ c) = 1) →
      (∀ j c, ∀ g ∈ HE.barPart (K := K) p H, Xi j (c + 1) g ^ l = Xi j c g) →
      (∀ j c, ∀ g ∈ HE.barPart (K := K) p H, ∀ h ∈ HE.barPart (K := K) p H,
        Xi j c (g * h) = Xi j c g * Xi j c h) →
      (∀ j c, ∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧
        ∀ g ∈ HE.barPart (K := K) p H, g ∈ N → Xi j c g = 1) →
      (∀ j c, ∀ s ∈ H, ∀ g ∈ HE.barPart (K := K) p H, Xi j c (s * g * s⁻¹) = s (Xi j c g)) →
    ∃ B : Finset (HE.GK K), (∀ b ∈ B, b ∈ H ∧ ∀ x ∈ HE.kSet (K := K) p, b x = x ^ q) ∧
      ∀ s ∈ H, ∀ d : ℕ, ¬ l ∣ d → (∀ x ∈ HE.kSet (K := K) p, s x = x ^ (q ^ d)) →
        ∃ b ∈ B, ∃ z ∈ H, ∃ k ∈ HE.barPart (K := K) p H, (∀ j c, 1 ≤ c → Xi j c k = 1) ∧
          s = z * b ^ d * z⁻¹ * k

def ExistsFrobeniusDegreePrimeToL : Prop := ∀ (p l : ℕ) (K : Type) [Field K], p.Prime → l.Prime → p ≠ l →
    ∀ (PL : Set (ValuationSubring (HE.Cl K))), IsDensePlaceSet p PL →
    CharP (HE.Cl K) p → ∀ (H : Subgroup (HE.GK K)) (q f : ℕ), IsOpen (H : Set (HE.GK K)) → 1 ≤ f → q = p ^ f →
    (∀ s ∈ H, ∀ x ∈ HE.kSet (K := K) p, x ^ q = x → s x = x) →
    (∃ g ∈ H, ∀ x ∈ HE.kSet (K := K) p, g x = x ^ q) →
    ∀ S : Set (ValuationSubring K), S.Finite → ∃ u ∈ PL, HE.below u ∉ S ∧ ∃ n d : ℕ,
      HE.DegIs p u n ∧ ¬ l ∣ d ∧ ∃ ph ∈ H, HE.Fr p ph u n ∧ ∀ x ∈ HE.kSet (K := K) p, ph x = x ^ (q ^ d)

def FrobeniusPowersConjugateGenusFree : Prop := ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), p.Prime → l.Prime → p ≠ l → B.IsFunField ka K →
    Continuous π → Function.Surjective π → InertiaInnerOutside π S → (∀ u ∈ PL, HE.below u ∉ S) → IsDensePlaceSet p PL →
    isFinGenProL l π.ker → ∀ D : HE.Datum K, D.PL = PL → HE.DensityEvaluationRootConditions p l D → CompatibleCharacterDegree p l D →
    ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) →
      (∀ e : E, π e ∈ H → (∀ y : D.Om, π e • y = y) → actsInnerOn π.ker e) →
    ∃ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∀ S' : Set (ValuationSubring K), S'.Finite →
      ∃ u' ∈ PL, HE.below u' ∉ S' ∧ ∃ d' r r' : ℕ, HE.DegIs p u' d' ∧ 1 ≤ r ∧ 1 ≤ r' ∧
        d * r = d' * r' ∧ ∀ e e' : E, HE.Fr p (π e) u d → HE.Fr p (π e') u' d' →
          ∃ w f : E, f ∈ π.ker ∧ ∀ x ∈ π.ker,
            e ^ r * x * (e ^ r)⁻¹ = (f * (w * e' ^ r' * w⁻¹)) * x * (f * (w * e' ^ r' * w⁻¹))⁻¹

def NormedTupleGroupFinGenProL : Prop := ∀ (l n : ℕ) (k : Type) [Field k] [IsAlgClosed k], l.Prime → (l : k) ≠ 0 →
    3 ≤ n → ∀ (a : Fin n → Option k), PtNorm a → ∀ (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (F : Subgroup E), IsClosed (F : Set E) → Nonempty (MarkedLineGaloisGroup l a ≃ₜ* F) → isFinGenProL l F

end HR
end G
end PadicSections
