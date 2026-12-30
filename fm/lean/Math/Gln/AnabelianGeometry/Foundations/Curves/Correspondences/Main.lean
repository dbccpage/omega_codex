import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.BaseDivisorFamily
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ExistenceMain
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PropertiesMain
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem correspondenceStatementB_holds : CorrespondenceStatementB := by
  intro Ω F F' _ _ _ _ _ _ _ n m c g hF hF'
  obtain ⟨L, _, _, _, hL, hE, hc⟩ := X0g_holds Ω F' (AlgebraicClosure F) ‹_› inferInstance hF'
  obtain ⟨⟨φ1, -, hX1'⟩, hX2, hX3⟩ := X1g_holds Ω F' (AlgebraicClosure F) L ‹_› inferInstance hF' hL hE hc
  have hX1 : ∀ W : HPlace Ω F', (∃! W' : HPlace (AlgebraicClosure F) L, W'.1.comap (algebraMap F' L) = W.1) ∧
      ∀ W' : HPlace (AlgebraicClosure F) L, W'.1.comap (algebraMap F' L) = W.1 → ∀ t, IsUnif W t → IsUnif W' (algebraMap F' L t) :=
    fun W => ⟨(hX1' W).1, fun W' h t ht => ((hX1' W).2 W' h).1 t ht⟩
  by_cases h0 : ∀ i, (∑ q, algebraMap F (AlgebraicClosure F) (c i q) • algebraMap F' L (g q)) ≠ 0
  · exact BaseDivisorFamily.base_divisor_family hF hF' hL hE hc hX1 hX2 hX3 c g h0
  · push Not at h0
    obtain ⟨i0, hi0⟩ := h0
    refine ⟨0, 0, ?_, Filter.Eventually.of_forall fun Q E hB => ?_⟩
    · have := isCorrespondence_sum_push_comp_pull hF hF' 0 (fun _ => F') (fun _ => hF') (fun i => i.elim0) (fun i => i.elim0) (fun _ => 0)
      simpa using this
    · obtain ⟨v, D, hvD, -⟩ := hB
      exact ((hvD i0).2.1 (SpecialisationOfRelations.spec_zero hE hc Q (c i0) (v i0) g (hvD i0).1 hi0)).elim
end PadicSections.G.LocalCurveModels
