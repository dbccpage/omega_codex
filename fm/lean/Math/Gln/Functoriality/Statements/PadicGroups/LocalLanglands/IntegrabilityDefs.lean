import Gln.Functoriality.Statements.Statements.LocalLanglands.Tempered
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
noncomputable section
namespace LocalCorrespondence
def LpR {K : Type} [Field K] [NumberField K] {v : RamanujanSelberg.Pl K} {n : ℕ} (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)) (S : Set ℝ) : Prop :=
  ∃ B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ, RamanujanSelberg.IsInvariantInnerProduct₂ ρ B ∧
    ∀ ν : Measure (GeneralLinearGroup.det : AutomorphicComparison.GLv (Fin n) v →* (v.adicCompletion K)ˣ).ker, ν.IsHaarMeasure → ∀ p ∈ S, ∀ a b,
      MemLp (fun h => B (ρ.π h.1 a) b) (ENNReal.ofReal p) ν
theorem lp_iff {x : LF} {n : ℕ} (σ : Irr x n) (S : Set ℝ) : σ.HasMatrixCoefficientsInLp S ↔ LpR σ.rp S :=
  ⟨fun ⟨B, a, b, c, d⟩ => ⟨B, ⟨a, b, c⟩, d⟩, fun ⟨B, ⟨a, b, c⟩, d⟩ => ⟨B, a, b, c, d⟩⟩
def LpT : Prop := ∀ x (M : LocalFieldModel x) n (σ : Irr x n) S, σ.HasMatrixCoefficientsInLp S ↔ LpR (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) S
def LpD : Prop := ∀ (pt : WeilDeligneTheory.Pt) n (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) pt.v)), ρ.Good →
  (LpR ρ {2} ↔ ∃ δ : SymplecticTransfer.SqInt pt.v (Fin n), AutomorphicRepresentationsGL.IsIsomorphicRep ρ (AutomorphicComparison.squareIntegrableRep δ))
def LpA : Prop := AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → ∀ (pt : WeilDeligneTheory.Pt) n (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) pt.v)), ρ.Good →
  (∀ a ∈ AutomorphicRepresentationsGL.rec' pt _ ρ, a.2 = 0) → (∃ B, RamanujanSelberg.IsInvariantInnerProduct₂ ρ B) ∧ RamanujanSelberg.CasselmanExponentBound₂ ρ
def LpB : Prop := AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → ∀ (pt : WeilDeligneTheory.Pt) n (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) pt.v)) B, ρ.Good → RamanujanSelberg.IsInvariantInnerProduct₂ ρ B → RamanujanSelberg.CasselmanExponentBound₂ ρ →
  ∀ a ∈ AutomorphicRepresentationsGL.rec' pt _ ρ, a.2 = 0
end LocalCorrespondence
end
