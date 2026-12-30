import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def finiteCuspTriples (n : ℕ) : Set (Fin n × Fin n × Fin n) :=
  {x | x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.1 ≠ x.2.2 ∧ x.1.1 ≠ 2 ∧ x.2.1.1 ≠ 2 ∧ x.2.2.1 ≠ 2}

def xOf {F : Type} [Field F] {n : ℕ} (b : Fin n → Option F) (x : Fin n × Fin n × Fin n) : F :=
  ((b x.2.1).getD 0 - (b x.1).getD 0) / ((b x.2.2).getD 0 - (b x.1).getD 0)

variable {K : Type} [Field K]

def IsDatumWithMarking {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ} (p : ℕ)
    (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) (d : ℕ)
    (b : Fin n → Option (HR.kF (K := K) p)) (al : PrimeToPTowerGaloisGroup p b ≃ₜ* π.ker) : Prop :=
  HE.DegIs p u d ∧ HR.PtNorm b ∧ (∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) ∧
  MarkP π.ker c p b al ∧ ∃ ph : PrimeToPTowerField p b ≃+* PrimeToPTowerField p b, PrimeToCharFixesCoordinate p b ph ∧ PrimeToCharPowerOnConstants p b (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ IntertwinesConjugationPrimeToP π.ker p b ph al e

theorem datum_iff_isDatumWithMarking {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
    (p : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) (d : ℕ)
    (b : Fin n → Option (HR.kF (K := K) p)) : Dat p π c u d b ↔ ∃ al, IsDatumWithMarking p π c u d b al := by
  constructor
  · rintro ⟨h1, h2, h3, al, h4, h5⟩; exact ⟨al, h1, h2, h3, h4, h5⟩
  · rintro ⟨al, h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, al, h4, h5⟩

def CuspGeneratorClosure {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
    (π : E →* HE.GK K) (c : Fin n → π.ker) (m : Fin n) : Subgroup π.ker :=
  (Subgroup.zpowers (c m)).topologicalClosure

def NormalizesCuspSubgroup {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
    (π : E →* HE.GK K) (c : Fin n → π.ker) (m : Fin n) (e : E) : Prop :=
  ∀ f : π.ker, f ∈ CuspGeneratorClosure π c m ↔
    (⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩ : π.ker) ∈ CuspGeneratorClosure π c m

def FixesConstants₂ (p : ℕ) (g : HE.GK K) : Prop := ∀ z ∈ HE.kSet (K := K) p, g z = z

def FixesConstantsOfDegree (p D : ℕ) (g : HE.GK K) : Prop := ∀ z : HE.Cl K, z ^ (p ^ D) = z → g z = z

def KSk (p : ℕ) (S : Set (ValuationSubring K)) {n : ℕ}
    (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop)
    (u0 : ValuationSubring (HE.Cl K)) (d0 : ℕ) (b0 : Fin n → Option (HR.kF (K := K) p))
    (ka : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) : Prop :=
  (∀ x ∈ finiteCuspTriples n, ∀ D : ℕ, 0 < D → d0 ∣ D →
    (∀ g, ka x D g ^ (p ^ D - 1) = 1) ∧
    (∃ N : Subgroup (HE.GK K), IsOpen (N : Set (HE.GK K)) ∧ ∀ g, ∀ h ∈ N, ka x D (g * h) = ka x D g) ∧
    (∀ g h, ka x D (g * h) = ka x D g * g (ka x D h)) ∧
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w ∉ S → ∀ g, HE.InertAt g w → ka x D g = 1) ∧
    ∀ D' : ℕ, 0 < D' → D ∣ D' → ∀ g, ka x D' g ^ ((p ^ D' - 1) / (p ^ D - 1)) = ka x D g) ∧
  ∀ u ∈ closurePlacesOffSet S, ∀ d b, R u d b → ∀ D : ℕ, 0 < D → d0 ∣ D → d ∣ D → ∃ j : ℕ,
    (u = u0 → d = d0 → b = b0 → j = 0) ∧
    ∀ x ∈ finiteCuspTriples n, ∀ g, HE.Fr p g u D → ka x D g = ((xOf b x : HR.kF (K := K) p) : HE.Cl K) ^ (p ^ j)

def CrossedMapGroupCompatibility {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ} (p : ℕ)
    (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K)) (d0 : ℕ)
    (ka : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) : Prop :=
  ∀ u ∈ closurePlacesOffSet S, ∀ (d : ℕ) (b : Fin n → Option (HR.kF (K := K) p)) (al : PrimeToPTowerGaloisGroup p b ≃ₜ* π.ker),
    IsDatumWithMarking p π c u d b al → ∃ σ : HR.kF (K := K) p ≃+* HR.kF (K := K) p,
    ∀ D : ℕ, 0 < D → d0 ∣ D → d ∣ D → ∀ x ∈ finiteCuspTriples n,
      (∀ g, HE.Fr p g u D → ka x D g = ((σ (xOf b x) : HR.kF (K := K) p) : HE.Cl K)) ∧
      ∀ y : PrimeToPTowerField p b, y ^ (p ^ D - 1) = tP p b - constInPrimeToPTower p b ((b x.1).getD 0) → ∀ g : HE.GK K, FixesConstants₂ p g →
      ∀ e e' : E, π e = g → π e' = g → NormalizesCuspSubgroup π c x.2.1 e → NormalizesCuspSubgroup π c x.2.2 e' → ∀ τ : PrimeToPTowerGaloisGroup p b,
      ((al τ : π.ker) : E) = e * e'⁻¹ → ∀ ζ : HR.kF (K := K) p, τ y = constInPrimeToPTower p b ζ * y →
      ka x D g = ((σ ζ : HR.kF (K := K) p) : HE.Cl K)

def PointsForRelation (p : ℕ) (S : Set (ValuationSubring K)) {n : ℕ}
    (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop)
    (a : Fin n → Option (HE.Cl K)) : Prop :=
  HR.PtNorm a ∧ (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) ∧
    ∃ T : Set (ValuationSubring K), T.Finite ∧ ∀ u ∈ closurePlacesOffSet S, HE.below u ∉ T →
      ∀ (d : ℕ) (b : Fin n → Option (HR.kF (K := K) p)), R u d b →
        ∃ σ : HR.kF (K := K) p ≃+* HR.kF (K := K) p, ∀ i, RedEq p u (a i) ((b i).map σ)

theorem pts_iff_pointsForRelation {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
    (p : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (a : Fin n → Option (HE.Cl K)) : Pts p π c (closurePlacesOffSet S) a ↔ PointsForRelation p S (Dat p π c) a := Iff.rfl

def CrossedMapKummerForm (p d0 : ℕ) {n : ℕ} (ka : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K)
    (a : Fin n → Option (HE.Cl K)) : Prop :=
  ∃ be : ℕ → ℕ, (∀ D D', 0 < D → 0 < D' → d0 ∣ D → D ∣ D' → be D' % D = be D % D) ∧
    ∀ x ∈ finiteCuspTriples n, ∀ D : ℕ, 0 < D → d0 ∣ D → ∀ g, FixesConstantsOfDegree p D g → ∀ w : HE.Cl K,
      w ^ (p ^ D - 1) = xOf a x → ka x D g = (g w / w) ^ (p ^ be D)

def ExistsDatumAndCrossedMaps : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∃ u0 ∈ closurePlacesOffSet S, ∃ d0 b0, Dat p π c u0 d0 b0 ∧ ∃ ka, KSk p S (Dat p π c) u0 d0 b0 ka ∧
      CrossedMapGroupCompatibility p π c S d0 ka

def PointsOfCrossedMaps : Prop :=
  ∀ (p n : ℕ), p.Prime → 3 ≤ n →
  ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K], B.IsFunField ka' K →
  ∀ (S : Set (ValuationSubring K)), S.Finite →
  ∀ (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop),
    (∀ u d b, R u d b → HE.DegIs p u d ∧ HR.PtNorm b ∧
      ∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) →
    (∀ u ∈ closurePlacesOffSet S, ∃ d b, R u d b) →
  ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, R u0 d0 b0 → ∀ ka, KSk p S R u0 d0 b0 ka →
    ∃ a, PointsForRelation p S R a ∧ CrossedMapKummerForm p d0 ka a

def ProLPartOfCrossedMaps : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p → ProEllQuotientConclusion π c l a

theorem genusZeroTameCofinitePoints_of_crossedMaps (h1 : ExistsDatumAndCrossedMaps) (h2 : PointsOfCrossedMaps) : GenusZeroPrimeToPCofinitePoints := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn hu
  obtain ⟨u0, hu0, d0, b0, hD, ka, hk, -⟩ := h1 p n hp hn ka' K hK E π hπ hπs c S hS hInn hu
  obtain ⟨a, ha, -⟩ := h2 p n hp hn ka' K hK S hS (Dat p π c)
    (fun u d b h => ⟨h.1, h.2.1, h.2.2.1⟩) hu u0 hu0 d0 b0 hD ka hk
  exact ⟨a, ha⟩

theorem genusZeroTameCofinite_of_crossedMaps (h1 : ExistsDatumAndCrossedMaps) (h2 : PointsOfCrossedMaps) (hL : ProLPartOfCrossedMaps) : GenusZeroPrimeToPCofinite := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn hu
  obtain ⟨u0, hu0, d0, b0, hD, ka, hk, hg⟩ := h1 p n hp hn ka' K hK E π hπ hπs c S hS hInn hu
  obtain ⟨a, ha, hx⟩ := h2 p n hp hn ka' K hK S hS (Dat p π c)
    (fun u d b h => ⟨h.1, h.2.1, h.2.2.1⟩) hu u0 hu0 d0 b0 hD ka hk
  exact ⟨a, ha, hL p n hp hn ka' K hK E π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD ka hk hg a ha hx⟩

end GenusZeroPrimeToP
end G
end PadicSections
