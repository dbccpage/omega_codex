import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.DatumAxioms
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroReduction

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

def commutatorPowClosure (D : SdDatum l) (b : ℕ) : Subgroup D.E :=
  (⁅sdJ D, (⊤ : Subgroup D.E)⁆ ⊔ Subgroup.closure {y | ∃ a ∈ sdJ D, y = a ^ (l ^ b)}).topologicalClosure

def IsPrimeDatumWithZeroParameter (D : SdDatum l) : Prop := l.Prime ∧ D.r = 0 ∧ LfSdAx D

def CommutatorPowClosureNormal : Prop := ∀ (l : ℕ) (D : SdDatum l), IsPrimeDatumWithZeroParameter D → ∀ b, 1 ≤ b →
  (commutatorPowClosure D b).Normal ∧ commutatorPowClosure D b ≤ sdJ D ∧ (∀ b', b ≤ b' → commutatorPowClosure D b' ≤ commutatorPowClosure D b) ∧
  closedCommutatorFiltration D 2 ≤ commutatorPowClosure D b ∧ (Subgroup.zpowers (D.de ^ (l ^ b))).topologicalClosure ≤ commutatorPowClosure D b ∧
  (∀ (g a : D.E), a ∈ sdJ D → g * a * g⁻¹ * a⁻¹ ∈ commutatorPowClosure D b) ∧
  ∀ a ∈ sdJ D, ∃ u : ℤ, a * (D.de ^ u)⁻¹ ∈ commutatorPowClosure D b

def IsSeparatingOpenNormal (D : SdDatum l) (b : ℕ) (U : Subgroup D.E) : Prop :=
  U.Normal ∧ IsOpen (U : Set D.E) ∧ commutatorPowClosure D b ≤ U ∧ ∀ u : ℤ, D.de ^ u ∈ U → ((l ^ b : ℕ) : ℤ) ∣ u

def SeparatingOpenNormalExists : Prop := ∀ (l : ℕ) (D : SdDatum l), IsPrimeDatumWithZeroParameter D → Infinite (DatumQuotientGroup D) → ∀ b, 1 ≤ b →
  ∃ U : Subgroup D.E, IsSeparatingOpenNormal D b U

def SeparatingQuotientUniqueness : Prop := ∀ (l : ℕ) (D D' : SdDatum l), IsPrimeDatumWithZeroParameter D → IsPrimeDatumWithZeroParameter D' → Infinite (DatumQuotientGroup D) → ∀ b, 1 ≤ b →
  ∀ (U' : Subgroup D'.E) (hU' : IsSeparatingOpenNormal D' b U'),
  letI := hU'.1
  ∀ f₁ f₂ : D.E →* D'.E ⧸ U', IsOpen (f₁.ker : Set D.E) → IsOpen (f₂.ker : Set D.E) →
    (∀ g, f₁ g * (f₂ g)⁻¹ ∈ Subgroup.zpowers (QuotientGroup.mk D'.de : D'.E ⧸ U')) → f₁ D.de = f₂ D.de

def QuotientIsoLifts : Prop := ∀ (l : ℕ) (D D' : SdDatum l), IsPrimeDatumWithZeroParameter D → IsPrimeDatumWithZeroParameter D' → ∀ al : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D',
  ∃ alp : D.E ≃ₜ* D'.E, ∀ x : D.E, (QuotientGroup.mk (alp x) : DatumQuotientGroup D') = al (QuotientGroup.mk x)

def LiftedIsoCompatibility : Prop := ∀ (l : ℕ) (D D' : SdDatum l), IsPrimeDatumWithZeroParameter D → IsPrimeDatumWithZeroParameter D' → Infinite (DatumQuotientGroup D) → ∀ b, 1 ≤ b →
  ∀ (al : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D') (alp : D.E ≃ₜ* D'.E),
  (∀ x : D.E, (QuotientGroup.mk (alp x) : DatumQuotientGroup D') = al (QuotientGroup.mk x)) →
  (sdJ D).map alp.toMulEquiv.toMonoidHom = sdJ D' ∧
  (commutatorPowClosure D b).map alp.toMulEquiv.toMonoidHom = commutatorPowClosure D' b ∧
  ∃ u : ℤ, ¬ (l : ℤ) ∣ u ∧ alp D.de * (D'.de ^ u)⁻¹ ∈ commutatorPowClosure D' b

def OpenNormalLevelExists : Prop := ∀ (l : ℕ) (D : SdDatum l), IsPrimeDatumWithZeroParameter D → ∀ U : Subgroup D.E, U.Normal → IsOpen (U : Set D.E) →
  ∃ m : ℕ, ∀ g : D.E, (QuotientGroup.mk g : DatumQuotientGroup D) ∈ HR.frattiniSeries (l := l) (⊤ : Subgroup (DatumQuotientGroup D)) m → g ∈ sdJ D ⊔ U

end G
end PadicSections
