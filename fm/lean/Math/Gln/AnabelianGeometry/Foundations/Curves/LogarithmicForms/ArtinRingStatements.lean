import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzero

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O TensorProduct

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def IsRegularFormBasis {g : ℕ} (ω : Fin g → KaehlerDifferential k F) : Prop :=
  LinearIndependent k ω ∧ (∀ i, FormIn (0 : HDiv k F) (ω i)) ∧
    ∀ η, FormIn (0 : HDiv k F) η → η ∈ Submodule.span k (Set.range ω)

def HLogId {S : Type} [CommRing S] [Algebra k S] {ι : Type} [Fintype ι] {g : ℕ}
    (σ : ι → S) (gb : ι → F) (c : Fin g → S) (ω : Fin g → KaehlerDifferential k F) : Prop :=
  -(∑ r, σ r ⊗ₜ[k] dd (k := k) (gb r)) =
    (∑ i, c i ⊗ₜ[k] ω i) - ∑ r, ∑ i, (σ r * c i) ⊗ₜ[k] (gb r • ω i)

def RegularFormBasisCard : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (g : ℕ),
    IsFunField k F → IsGenus k F (g : ℤ) → ∃ ω : Fin g → KaehlerDifferential k F, IsRegularFormBasis ω

def LogDerivRegularity : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ t : F, dd (k := k) t ≠ 0 →
    ∀ b c gb a, NonspecialDivisorLocalData p g B t b c gb a →
    ∀ ω : Fin g → KaehlerDifferential k F, IsRegularFormBasis ω →
    ∀ I : Ideal (MvPowerSeries (Fin g) k), VariablesIdeal₂ k g ^ (p ^ g + 1) ≤ I → I ≠ ⊤ →
    ∀ σ : Fin g × Fin (p - 1) → MvPowerSeries (Fin g) k,
      (∀ r, MvPowerSeries.constantCoeff (σ r) = 0) →
      (∀ js : Fin g × Fin p, CoordinateSeriesVector js - ∑ r, σ r * HPsEnt p js.1 js.2 (a r js.1) ∈ I) →
      (∀ r, IsNilpotent (Ideal.Quotient.mk I (σ r))) ∧
      ∃ cc : Fin g → MvPowerSeries (Fin g) k ⧸ I,
        (∀ i, cc i ∈ (VariablesIdeal₂ k g).map (Ideal.Quotient.mk I)) ∧
        HLogId (fun r => Ideal.Quotient.mk I (σ r)) gb cc ω

def FrobeniusJacobsonCartierSpan : Prop :=
  JacobsonLogDerivFormula →
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) →
    ∀ ω : Fin g → KaehlerDifferential k F, IsRegularFormBasis ω →
    ∀ (S : Type) [CommRing S] [Algebra k S] (ι : Type) [Fintype ι] (σ : ι → S) (gb : ι → F)
      (cc : Fin g → S), (∀ r, IsNilpotent (σ r)) → HLogId σ gb cc ω →
      ∀ j, cc j ^ p ∈ Submodule.span k (Set.range cc)

def NilpotentMemCoeffIdeal : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ t : F, dd (k := k) t ≠ 0 →
    ∀ b c gb a, NonspecialDivisorLocalData p g B t b c gb a →
    ∀ ω : Fin g → KaehlerDifferential k F, IsRegularFormBasis ω →
    ∀ (S : Type) [CommRing S] [Algebra k S] (σ : Fin g × Fin (p - 1) → S) (cc : Fin g → S),
      HLogId σ gb cc ω → ∀ r, σ r ∈ Ideal.span (Set.range cc)

def ArtinRingConclusion : Prop :=
  NilpotentIdealPowerVanishes →
  ∀ (k : Type) [Field k] (p g : ℕ), 2 ≤ p →
  ∀ P : Fin g × Fin (p - 1) → Fin g × Fin p → MvPowerSeries (Fin g) k,
  ∀ I : Ideal (MvPowerSeries (Fin g) k), VariablesIdeal₂ k g ^ (p ^ g + 1) ≤ I →
  ∀ σ : Fin g × Fin (p - 1) → MvPowerSeries (Fin g) k,
    (∀ js : Fin g × Fin p, CoordinateSeriesVector js - ∑ r, σ r * P r js ∈ I) →
  ∀ cc : Fin g → MvPowerSeries (Fin g) k ⧸ I,
    (∀ i, cc i ∈ (VariablesIdeal₂ k g).map (Ideal.Quotient.mk I)) →
    (∀ j, cc j ^ p ∈ Submodule.span k (Set.range cc)) →
    (∀ r, Ideal.Quotient.mk I (σ r) ∈ Ideal.span (Set.range cc)) →
    VariablesIdeal₂ k g ^ (p ^ g) ≤ I

theorem artinRingVanishing_of_artinRingConclusion (hom : RegularFormBasisCard) (hreg : LogDerivRegularity) (hfr : FrobeniusJacobsonCartierSpan) (hmc : NilpotentMemCoeffIdeal)
    (hfin : ArtinRingConclusion) : ArtinRingVanishing := by
  intro hJ hN k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB t htd b c gb a hD I hI ⟨σ, hσ0, hσ⟩
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hT : I = ⊤
  · subst hT; exact le_top
  obtain ⟨ω, hω⟩ := hom k F g hF hg
  obtain ⟨hnil, cc, hcc, hid⟩ := hreg k F p hp2 g hF hg hg1 B hB t htd b c gb a hD ω hω I hI hT σ hσ0 hσ
  exact hfin hN k p g hp (fun r js => HPsEnt p js.1 js.2 (a r js.1)) I hI σ hσ cc hcc
    (hfr hJ k F p hp2 g hF hg ω hω _ _ _ _ cc hnil hid)
    (hmc k F p hp2 g hF hg hg1 B hB t htd b c gb a hD ω hω _ _ cc hid)

end G
end PadicSections

end
