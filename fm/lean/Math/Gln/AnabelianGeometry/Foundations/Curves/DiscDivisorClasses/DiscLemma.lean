import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.DiscPart
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.AnalyticSide
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.AlgebraicallyClosedConstants
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels.Q.DeL
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem discPartDegreeAndClass_holds (hN1 : N1) : DiscPartDegreeAndClass := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' g E hE hU
  have hT : ∀ Q ∈ (E.filter (IsDiscPlace X')).support, ∃ j z, ‖b.j z‖ < 1 ∧ Q = X'.Q j z := fun Q hQ => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hQ; exact hQ.2
  choose! jf zf hzf using hT
  have hTm : ∀ j z, ‖b.j z‖ < 1 → E (X'.Q j z) ≠ 0 → X'.Q j z ∈ (E.filter (IsDiscPlace X')).support := fun j z hz h0 => by
    rw [Finsupp.support_filter, Finset.mem_filter, Finsupp.mem_support_iff]; exact ⟨h0, j, z, hz, rfl⟩
  obtain ⟨hM, hcl⟩ := class_expansion_eq_sum_class_pointFactor hN1 X' g E hE.1 hE.2 hU _ jf zf hzf hTm
  have : IsAlgClosed Ω := b.ok.1.1
  obtain ⟨hdeg, h, hio⟩ := discPart_deg_zero_and_image_eq_sum_class X' E (IsDiscPlace X') jf zf hzf hM (fun Q => PadicSections.V.CPDeg1_main Ω F' M'.ff.1 Q)
  exact ⟨hdeg, h, hio.trans hcl.symm⟩
end PadicSections.G.LocalCurveModels.Q
