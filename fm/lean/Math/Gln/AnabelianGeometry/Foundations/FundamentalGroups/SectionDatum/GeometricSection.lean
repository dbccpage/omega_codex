import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.LimitOfPlaces
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory
open PadicSections.G.HR
section D
variable {l : ℕ} [Fact l.Prime] (ι : Qb →+* ℂ_[l]) (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l)
def Geo : Prop := ∃ s₀, Sec ι k s₀ ∧ IsPt ι k s₀ ∧ ∃ f : MarkedLineGaloisGroup l a3, ∀ σ, IsIsometryFixingField k σ → ∃ c ∈ Fpp l, ∀ z, f (s σ z) = c (s₀ σ (f z))
def One : Prop := ∀ (k' : FinitePadicSubfield l) (N : ℕ) (P : Fin N → Pc ι) (γ : _) (c : _), k.1 ≤ k'.1 →
  Module.finrank ℚ_[l] k'.1 ∣ 2 * Module.finrank ℚ_[l] k.1 → IsPointOrCuspSectionFamily ι k' s P γ → Mean k' s γ c → ∃ r, c = Pi.single r 1
def H2 (U : Fam l 3) : Prop := ∀ x, ¬ Wall x → 1 < sm x → sm x < 2 → ∃ Θ, IsSen (fun σ => U σ x) Θ ∧ Θ * Θ + Θ = 0
end D
def GeometricSectionFirstProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s →
  ∀ c ∈ ClosedCommutatorSubgroup l, ((∀ n : MarkedLineGaloisGroup l a3 → ℂ_[l], IsUnramifiedCharacter₄ (ClosedCommutatorSubgroup l) n → n c = 0) → c ∈ Fpp l) ∧
    ((∀ σ, IsIsometryFixingField k σ → ∀ c', twIsConj (s σ) c c' → c' * c⁻¹ ∈ Fpp l) → c ∈ Fpp l)
def GeometricSectionSecondProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → One ι k s →
  ∀ (k' : FinitePadicSubfield l) (N : ℕ) (P : Fin N → Pc ι) (γ : _) (c : _), k.1 ≤ k'.1 →
    Module.finrank ℚ_[l] k'.1 ∣ 2 * Module.finrank ℚ_[l] k.1 → IsPointOrCuspSectionFamily ι k' s P γ → Mean k' s γ c → Geo ι k s
def H1a : Prop := BlochKatoFermatCurves → ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb), (∀ y, ι (e y) = E.1 y) →
  ∀ (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsRelativeHomologyAction E e X U → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → H0 (fun σ => U (s σ)) →
  Geo ι k s ∨ ∃ P P', IsSectionFixedPlace ι s P ∧ IsSectionFixedPlace ι s P' ∧ ¬ ∃ f ∈ ClosedCommutatorSubgroup l, Kq P P' f.toRingEquiv 1
def H1b : Prop := ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb), (∀ y, ι (e y) = E.1 y) →
  ∀ (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsRelativeHomologyAction E e X U → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → H0 (fun σ => U (s σ)) →
  Geo ι k s → ∃ s₀, Sec ι k s₀ ∧ IsPt ι k s₀ ∧ ∀ x, ∃ Y : Matrix (Fin 2) (Fin 2) ℂ_[l], IsUnit Y ∧
    (∀ i j, IsAlgebraic ℚ_[l] (Y i j)) ∧ ∀ σ, IsIsometryFixingField k σ → Y * U (s σ) x = U (s₀ σ) x * Y.map σ
def OneY : Prop := ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → ∀ (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb), (∀ y, ι (e y) = E.1 y) →
  ∀ (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsRelativeHomologyAction E e X U → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), k.1 = ⊥ → Sec ι k s →
  H0 (fun σ => U (s σ)) → H2 (fun σ => U (s σ)) → One ι k s
def H1T : Prop := BlochKatoFermatCurves → ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → ∀ (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb), (∀ y, ι (e y) = E.1 y) →
  ∀ (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsRelativeHomologyAction E e X U → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), k.1 = ⊥ → Sec ι k s →
  H0 (fun σ => U (s σ)) → H2 (fun σ => U (s σ)) → Geo ι k s
def PointCuspSectionProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (X : F4 E e) U, IsRelativeHomologyAction E e X U → l ≠ 2 → ∀ k s, Sec ι k s → IsPt ι k s → H2 fun σ => U (s σ)
end PadicSections.G.SectionDatumSenTheory
