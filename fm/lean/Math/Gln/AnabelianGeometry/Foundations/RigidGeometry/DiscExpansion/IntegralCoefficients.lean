import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.PartsStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem residueSeriesEmbedding_int {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (k' : FinitePadicSubfield l) {u : ℂ_[l]}
    (hu : u ∈ k'.1) (h1 : ‖u‖ ≤ 1) : ∃ c : b.O, b.j c = u := by
  have := k'.2
  have hint : IsIntegral ℚ_[l] (⟨u, hu⟩ : k'.1) := Algebra.IsIntegral.isIntegral _
  have halg : IsAlgebraic ℚ_[l] u := (IntermediateField.isIntegral_iff.1 hint).isAlgebraic
  obtain ⟨c, rfl⟩ := (b.ok.2.2.2 u).2 halg
  exact ⟨⟨c, (b.ok.2.2.1 c).2 h1⟩, rfl⟩

theorem coefficients_from_residue_field_holds : CoefficientsFromResidueField := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X rd h1 j x hx n
  obtain ⟨k', hk'⟩ := (X.xp.2.2 x).2.1
  have hb : ‖S.C.co (X.ex x) j n‖ ≤ 1 := ((X.xp.2.2 x).2.2.2 j).1.1 hx.1 n
  obtain ⟨c, hc⟩ := residueSeriesEmbedding_int b k' (hk' j n) hb
  exact ⟨b.r c, by rw [← hc, h1]⟩
end PadicSections.G.LocalCurveModels
