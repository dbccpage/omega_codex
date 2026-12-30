import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.LiftWithoutPlace
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.MarkedLineGroup
import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.WordCoefficients
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs
import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.Defs

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B HR AffineCurveCorrespondences PuncturedLineSections Sa Classical

noncomputable section

def MarkedLineCompactGroupExists : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : CompactSpace H) (_ : T2Space H) (_ : TotallyDisconnectedSpace H)
    (ρ : H →* RingAut L.M) (x : ValuationSubring A.T → H), CgProL 2 H ∧ Function.Injective ρ ∧ Set.range ρ = L.P ∧ (∀ f, IsOpen {h | ρ h f = f}) ∧
  (∀ h P P', A.IsPlaceOverConstants₃ P → A.IsPlaceOverConstants₃ P' → (∀ f : L.M, ((ρ h f : L.M) : A.T) ∈ P' ↔ (f : A.T) ∈ P) → x P' = h * x P * h⁻¹) ∧
  (∀ h P, A.IsPlaceOverConstants₃ P → (h ∈ Subgroup.zpowers (x P) ↔ ∀ f : L.M, ((ρ h f : L.M) : A.T) ∈ P ↔ (f : A.T) ∈ P)) ∧ ∀ (L' : MarkedLine₂ A) (Q : Fin L'.n → ValuationSubring A.T), L'.B → L.Cov L' →
    (∀ r, A.IsPlaceOverConstants₃ (Q r) ∧ A.HasValueAtPlace₇ (Q r) L'.y (L'.a r)) → ∃ (D : OrbifoldLevel H) (e : Fin D.m ≃ Fin L'.n), PgF 2 D ∧ (∀ h, h ∈ D.U ↔ ∀ f : L.M, (f : A.T) = L'.y → ρ h f = f) ∧
      ∀ r, D.o r = L'.o (e r) ∧ (D.x r : H) = x (Q (e r)) ^ (orderOf (x (Q (e r))) / D.o r)
def PgZ : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => l = 2 → ∀ D : OrbifoldLevel H, PgF l D → (∀ (θ : D.U) (χ : D.U →* Multiplicative (ZMod 2)) (N : Subgroup H), 5 ≤ D.m → IsOpen (χ.ker : Set D.U) → χ θ ≠ 1 →
    IsOpen (N : Set H) → ∃ v ∈ N ⊓ D.U, (θ : H) * v ≠ v * θ) ∧ ∀ (s t : Fin D.m) (e : ℕ), s ≠ t → D.o s = 2 ^ e → D.o t = 2 ^ e →
  ∃ ψ : D.U →* Multiplicative (ZMod (2 ^ e)), ψ (D.x s) = Multiplicative.ofAdd 1 ∧ ∀ r, r ≠ s → r ≠ t → ψ (D.x r) = 1
def W5 : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ P m, A.IsPlaceOverConstants₃ P → L.HasMarkedOrderAt P m → 2 ≤ m → ∃ L' : MarkedLine₂ A, L'.B ∧ L.Cov L' ∧ 5 ≤ L'.n ∧ ∃ m' ≥ 2, L'.HasMarkedOrderAt P m'
def FiveMarkedPointsFirstReduction : Prop := TowerGroupProperties → TowerIndicesAndGaloisNoPlace → W0 → MarkedLineCompactGroupExists
def TypeGOnTowerNoPlaceReduction : Prop := PgG → W0 → MarkedLineCompactGroupExists → TypeGOnTowerNoPlace
def FiveMarkedPointsSecondReduction : Prop := W0 → W1b → W5
def CenterlessOfFivePointsReduction : Prop := PgG → PgZ → W0 → W1b → W5 → MarkedLineCompactGroupExists → CenterlessTorsionFixesPlaceNoPlace

end

end MarkedLineValuations
end G
end PadicSections
