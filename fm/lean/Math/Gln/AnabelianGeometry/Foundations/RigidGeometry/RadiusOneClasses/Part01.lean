import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.Statement
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.FiniteExtensionForm
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem isCompleteUltrametricRing_padicComplex (l : ℕ) [Fact l.Prime] : IsCompleteUltrametricRing ℂ_[l] := ⟨inferInstance, inferInstance, by simp⟩

theorem goodChartDiscExpansion_holds (hA0 : A0) (hD1 : D1) (hL0 : L0) (hL2 : L2) : GoodChartDiscExpansion := by
  intro l _ Ω κ F _ _ _ _ b M hg
  obtain ⟨k, τ, hac⟩ := hA0 l Ω κ F b M.ff.1
  obtain ⟨k₀, hk⟩ := hD1 l Ω κ F b M k τ hac hg
  obtain ⟨r, D, hD⟩ := hk k₀ le_rfl
  obtain ⟨K, iK, ⟨L⟩⟩ := hL0 r ℂ_[l] (isCompleteUltrametricRing_padicComplex l)
  obtain ⟨C, -, hCι⟩ := hL2 r (IntegerSubring₃ k₀) ℂ_[l] K D L (IntegerSubring₃ k₀).subtype (fun c => le_rfl)
  obtain ⟨X⟩ := hD K C hCι
  exact ⟨k₀, r, D, K, iK, τ, C, ⟨X⟩⟩

end PadicSections.G.LocalCurveModels
