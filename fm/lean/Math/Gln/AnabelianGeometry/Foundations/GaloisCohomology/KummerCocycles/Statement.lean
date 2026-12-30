import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.AllPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.CrossedMaps

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

def KlCof (C : ∀ (p l : ℕ) (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (n : ℕ), (Fin n → π.ker) →
    Set (ValuationSubring K) → Prop) : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S : Set (ValuationSubring K)), S.Finite → HR.InertiaInnerOutside π S →
  (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ a : Fin n → Option (HR.kF (K := K) p), HR.PtNorm a ∧
    (∀ i, Option.map (fun x => x ^ (p ^ d)) (a i) = a i) ∧
    ∃ al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker, HR.Mark π.ker c l a al ∧
    ∃ ph : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a ph ∧ HR.ActsAsPowOnConstants l a (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ HR.Rel π.ker l a ph al e) → C p l K E π n c S

def KlDat {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ} (p l : ℕ)
    (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) (d : ℕ)
    (b : Fin n → Option (HR.kF (K := K) p)) (al : HR.MarkedLineGaloisGroup l b ≃ₜ* π.ker) : Prop :=
  HE.DegIs p u d ∧ HR.PtNorm b ∧ (∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) ∧
  HR.Mark π.ker c l b al ∧ ∃ ph : HR.MarkedLineTower l b ≃+* HR.MarkedLineTower l b, HR.FixesLineCoordinate l b ph ∧ HR.ActsAsPowOnConstants l b (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ HR.Rel π.ker l b ph al e

def KlP (l : ℕ) (S : Set (ValuationSubring K)) (n : ℕ)
    (kl : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) : Prop :=
  ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ m : ℕ,
    (∀ g, kl x m g ^ (l ^ m) = 1) ∧
    (∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧ ∀ g, ∀ h ∈ N, kl x m (g * h) = kl x m g) ∧
    (∀ g h, kl x m (g * h) = kl x m g * g (kl x m h)) ∧
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w ∉ S → ∀ g, HE.InertAt g w → kl x m g = 1) ∧
    ∀ g, kl x (m + 1) g ^ l = kl x m g

def KummerDescriptionAt {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ} (p l : ℕ)
    (π : E →* HE.GK K) (c : Fin n → π.ker) (b : Fin n → Option (HR.kF (K := K) p))
    (al : HR.MarkedLineGaloisGroup l b ≃ₜ* π.ker) (σ : HR.kF (K := K) p ≃+* HR.kF (K := K) p)
    (kl : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) : Prop :=
  ∀ m : ℕ, ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ y : HR.MarkedLineTower l b, y ^ (l ^ m) = HR.tM l b - HR.cM l b ((b x.1).getD 0) →
    ∀ g : HE.GK K, ∀ e e' : E, π e = g → π e' = g → GenusZeroPrimeToP.NormalizesCuspSubgroup π c x.2.1 e → GenusZeroPrimeToP.NormalizesCuspSubgroup π c x.2.2 e' →
    ∀ τ : HR.MarkedLineGaloisGroup l b, ((al τ : π.ker) : E) = e * e'⁻¹ → ∀ ζ : HR.kF (K := K) p,
      τ y = HR.cM l b ζ * y → kl x m g = ((σ ζ : HR.kF (K := K) p) : HE.Cl K)

def KummerValueAtFrobenius₂ {n : ℕ} (p l : ℕ) (u : ValuationSubring (HE.Cl K)) (d : ℕ)
    (b : Fin n → Option (HR.kF (K := K) p)) (σ : HR.kF (K := K) p ≃+* HR.kF (K := K) p)
    (kl : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) : Prop :=
  ∀ D : ℕ, 0 < D → d ∣ D → ∀ m : ℕ, l ^ m ∣ p ^ D - 1 → ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ g, HE.Fr p g u D →
    kl x m g = ((σ (GenusZeroPrimeToP.xOf b x) : HR.kF (K := K) p) : HE.Cl K) ^ ((p ^ D - 1) / l ^ m)

def ExistsKummerCocycles : Prop :=
  KlCof fun p l K _ E _ _ _ π n c S =>
    ∀ u0 ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∀ d0 b0 al0, KlDat p l π c u0 d0 b0 al0 →
      ∃ kl, KlP l S n kl ∧ KummerDescriptionAt p l π c b0 al0 (RingEquiv.refl _) kl

def KummerFrobeniusValue : Prop :=
  KlCof fun p l K _ E _ _ _ π n c S =>
    ∀ kl, KlP l S n kl → ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∀ d b al σ, KlDat p l π c u d b al →
      KummerDescriptionAt p l π c b al σ kl → KummerValueAtFrobenius₂ p l u d b σ kl

def RootsOfUnityAlignment {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ} (p l : ℕ)
    (π : E →* HE.GK K) (b0 : Fin n → Option (HR.kF (K := K) p)) (al0 : HR.MarkedLineGaloisGroup l b0 ≃ₜ* π.ker)
    (b : Fin n → Option (HR.kF (K := K) p)) (al : HR.MarkedLineGaloisGroup l b ≃ₜ* π.ker)
    (si : HR.kF (K := K) p ≃+* HR.kF (K := K) p) : Prop :=
  ∀ m : ℕ, ∀ i : Fin n, i.1 ≠ 2 → ∀ (f : π.ker) (y : HR.MarkedLineTower l b) (y0 : HR.MarkedLineTower l b0),
    y ^ (l ^ m) = HR.tM l b - HR.cM l b ((b i).getD 0) →
    y0 ^ (l ^ m) = HR.tM l b0 - HR.cM l b0 ((b0 i).getD 0) →
    ∀ ze ze0 : HR.kF (K := K) p, al.symm f y = HR.cM l b ze * y → al0.symm f y0 = HR.cM l b0 ze0 * y0 →
      ze0 = si ze

def KummerDescriptionTransport : Prop :=
  KlCof fun p l K _ E _ _ _ π n c S =>
    ∀ u0 ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∀ d0 b0 al0, KlDat p l π c u0 d0 b0 al0 →
    ∀ kl, KummerDescriptionAt p l π c b0 al0 (RingEquiv.refl _) kl → ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∀ d b al si,
      KlDat p l π c u d b al → RootsOfUnityAlignment p l π b0 al0 b al si → KummerDescriptionAt p l π c b al si kl

def KummerCocycleProperties₂ : Prop := ExistsKummerCocycles ∧ KummerFrobeniusValue ∧ KummerDescriptionTransport

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
