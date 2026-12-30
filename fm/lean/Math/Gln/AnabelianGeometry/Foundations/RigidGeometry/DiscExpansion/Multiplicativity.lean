import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Defs
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem hasSum_expansion_mul (h0 : L0) {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
    {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ} (hU : IsCompleteUltrametricRing ℂ_[l]) (X : DiscExpansionDatum M k τ r) (a a' : F) (j : Fin (r + 1)) (n : ℤ) :
    HasSum (fun i => X.e a j i * X.e a' j (n - i)) (X.e (a * a') j n) := by
  obtain ⟨K, _, ⟨L⟩⟩ := h0 r ℂ_[l] hU
  obtain ⟨ex, hex⟩ := X.rg K L
  have h := L.mu (ex a) (ex a') j n
  rw [hex, hex, ← map_mul, hex] at h
  exact h
end PadicSections.G.LocalCurveModels
