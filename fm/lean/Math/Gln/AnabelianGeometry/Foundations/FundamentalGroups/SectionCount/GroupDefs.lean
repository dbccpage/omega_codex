import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

def boundedIndexCore (D : SdDatum l) (k : ℕ) : Subgroup D.E :=
  ⨅ (N : Subgroup D.E) (_ : N.Normal ∧ IsOpen (N : Set D.E) ∧ N.index ≤ l ^ k), N

def isSectionModGammaTwo (D : SdDatum l) (rho0 : DatumQuotientGroup D → (D.E ≃ₜ* D.E)) (U : Subgroup D.E)
    (th : DatumQuotientGroup D → DatumQuotientGroup D) (A : DatumQuotientGroup D → (D.E ≃* D.E)) : Prop :=
  (∀ g : DatumQuotientGroup D, ∃ e : D.E, sdPi D e * g = th g ∧
      ∀ x : D.E, A g x * (e * rho0 g x * e⁻¹)⁻¹ ∈ closedCommutatorFiltration D 2) ∧
    ∃ N : Subgroup (DatumQuotientGroup D), IsOpen (N : Set (DatumQuotientGroup D)) ∧
      ∀ (g : DatumQuotientGroup D), ∀ m ∈ N, ∀ x : D.E, A (g * m) x * (A g x)⁻¹ ∈ U ⊔ closedCommutatorFiltration D 2

def cntDefect (D : SdDatum l) (A : DatumQuotientGroup D → (D.E ≃* D.E)) (w : DatumQuotientGroup D → DatumQuotientGroup D → D.E) : Prop :=
  ∀ g g' : DatumQuotientGroup D, w g g' ∈ sdJ D ∧
    ∀ x : D.E, A g (A g' x) * (w g g' * A (g * g') x * (w g g')⁻¹)⁻¹ ∈ closedCommutatorFiltration D 2

def defectCochain (D : SdDatum l) {n : ℕ} (ep : D.E → ZMod n) (w : DatumQuotientGroup D → DatumQuotientGroup D → D.E) :
    DatumQuotientGroup D → DatumQuotientGroup D → ZMod n :=
  fun g g' => ep (w 1 1) - ep (w g g')

def cntSplits (D : SdDatum l) (rho0 : DatumQuotientGroup D → (D.E ≃ₜ* D.E)) (U : Subgroup D.E) {n : ℕ}
    (ep : D.E → ZMod n) (th th' : DatumQuotientGroup D → DatumQuotientGroup D) (r : ℕ) : Prop :=
  ∃ (A A' : DatumQuotientGroup D → (D.E ≃* D.E)) (w w' : DatumQuotientGroup D → DatumQuotientGroup D → D.E),
    isSectionModGammaTwo D rho0 U th A ∧ isSectionModGammaTwo D rho0 U th' A' ∧ cntDefect D A w ∧ cntDefect D A' w' ∧
      ∀ g g', ep (w g g') = (r : ZMod n) * ep (w' g g')

def isInvariantDegreeFunction (D : SdDatum l) {n : ℕ} (ep : D.E → ZMod n) : Prop :=
  IsLocallyConstant ep ∧ (∀ j ∈ sdJ D, ∀ j' ∈ sdJ D, ep (j * j') = ep j + ep j') ∧
    (∀ w : D.E, ∀ j ∈ sdJ D, ep (w * j * w⁻¹) = ep j) ∧ ep D.de = 1

def cntAx (D : SdDatum l) : Prop :=
  D.r = 0 ∧ freeRankFormulaByCharacters D ∧ sdRes D ∧ sdNm D ∧ characterLiftRankFormula D

def invariantDegreeFunctionExists : Prop :=
  ∀ l : ℕ, l.Prime → ∀ D : SdDatum l, cntAx D →
    (∀ c : ℕ, ∃ ep : D.E → ZMod (l ^ c), isInvariantDegreeFunction D ep) ∧
    ∀ k : ℕ, (boundedIndexCore D k).Normal ∧ IsOpen (boundedIndexCore D k : Set D.E)

def defectCoboundarySplitting : Prop :=
  ∀ l : ℕ, l.Prime → ∀ (D : SdDatum l), cntAx D → ∀ rho0 : DatumQuotientGroup D → (D.E ≃ₜ* D.E),
    sdPush0 D rho0 → ∀ (c : ℕ) (ep : D.E → ZMod (l ^ c)), isInvariantDegreeFunction D ep → ∃ k0 : ℕ, ∀ k : ℕ,
    k0 ≤ k →
    ∀ (th th' : DatumQuotientGroup D → DatumQuotientGroup D) (A A' : DatumQuotientGroup D → (D.E ≃* D.E)) (w w' : DatumQuotientGroup D → DatumQuotientGroup D → D.E),
      isSectionModGammaTwo D rho0 (boundedIndexCore D k) th A → isSectionModGammaTwo D rho0 (boundedIndexCore D k) th' A' →
      cntDefect D A w → cntDefect D A' w' →
      ∀ r : ℕ, (∃ β : DatumQuotientGroup D → ZMod (l ^ c), IsLocallyConstant β ∧ ∀ g g',
          defectCochain D ep w g g' - (r : ZMod (l ^ c)) * defectCochain D ep w' g g' =
            β g + β g' - β (g * g')) ↔ cntSplits D rho0 (boundedIndexCore D k) ep th th' r

def degreeFunctionTransport : Prop :=
  ∀ l : ℕ, l.Prime → cuspFreeIsoLift l → ∀ (D D' : SdDatum l), cntAx D → cntAx D' →
    ∀ (rho0 : DatumQuotientGroup D → (D.E ≃ₜ* D.E)) (rho0' : DatumQuotientGroup D' → (D'.E ≃ₜ* D'.E)),
      sdPush0 D rho0 → sdPush0 D' rho0' → ∀ al : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D',
      ∀ (c : ℕ) (ep : D.E → ZMod (l ^ c)), isInvariantDegreeFunction D ep →
        ∃ ep' : D'.E → ZMod (l ^ c), isInvariantDegreeFunction D' ep' ∧
          ∀ (k : ℕ) (th th' : DatumQuotientGroup D →* DatumQuotientGroup D), Continuous th → Continuous th' → ∀ r : ℕ,
            (cntSplits D rho0 (boundedIndexCore D k) ep th th' r ↔
              cntSplits D' rho0' (boundedIndexCore D' k) ep' (fun g => al (th (al.symm g)))
                (fun g => al (th' (al.symm g))) r)

end G
end PadicSections

end
