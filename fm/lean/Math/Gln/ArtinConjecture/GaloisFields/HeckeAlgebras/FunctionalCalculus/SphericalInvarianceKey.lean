import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.HeckeAdjointKey
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.JointSpectralRepresentation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus

def HeckeFunctionsDense : Prop := SpecThm → SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u) (ν : Measure (Dat k)) (d : Dat k → ℂ),
    Z.IsMixedSpectralMeasure Sg u u ν d → ∀ G, IsBoundedMeasurable₃ G → ∀ ε > (0 : ℝ), ∃ G', IsBoundedMeasurable₃ G' ∧
      ‖∫ x, star (G x - G' x) * (G x - G' x) * d x ∂ν‖ ≤ ε ∧
      ∃ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Kx.SphericalClosedSpan Z Sg, (∀ (u' : RamanujanSelberg.G k r → ℂ) (hu' : Z.L2 Sg u') ν' d', Z.IsMixedSpectralMeasure Sg u u' ν' d' →
        ∫ x, G' x * d' x ∂ν' = inner ℂ (hu'.2.2.2.toLp u') w) ∧
        ∫ x, star (G' x) * G' x * d x ∂ν = ((‖w‖ ^ 2 : ℝ) : ℂ)

end ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements

namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus

variable {k : Type} [Field k] [NumberField k]

theorem boundedMeasurable_star_data {G : Dat k → ℂ} (h : IsBoundedMeasurable₃ G) : IsBoundedMeasurable₃ (star G) :=
  ⟨continuous_star.measurable.comp h.1, h.2.elim fun B hB => ⟨B, fun x => by rw [Pi.star_apply, norm_star]; exact hB x⟩⟩

theorem boundedMeasurable_mul_data {G G' : Dat k → ℂ} (h : IsBoundedMeasurable₃ G) (h' : IsBoundedMeasurable₃ G') : IsBoundedMeasurable₃ (G * G') :=
  ⟨h.1.mul h'.1, h.2.elim fun B hB => h'.2.elim fun B' hB' => ⟨B * B', fun x => by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hB x) (hB' x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))⟩⟩

theorem integrable_boundedMeasurable_mul {ν : Measure (Dat k)} [IsFiniteMeasure ν] {F d : Dat k → ℂ} (hF : IsBoundedMeasurable₃ F) (hd : Measurable d)
    (hd1 : ∀ x, ‖d x‖ ≤ 1) : Integrable (fun x => F x * d x) ν := by
  obtain ⟨B, hB⟩ := hF.2
  refine Integrable.of_bound (hF.1.mul hd).aestronglyMeasurable B (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  calc ‖F x‖ * ‖d x‖ ≤ B * 1 := mul_le_mul (hB x) (hd1 x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))
    _ = B := mul_one B

theorem calculusPreservesSphericalClosure_of (hD : ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements.HeckeFunctionsDense) : ArtinGalois.AutomorphicHeckeAnalysis.Kx.CalculusPreservesSphericalClosure := by
  intro hS hSat hSp hK hA hU k _ _ _ r Z hr Sg Φ Rop hC G hG f hf
  obtain ⟨c1, c2, c3, c4, c5⟩ := hC
  let S' : Set (FundamentalDomainL2 Z) := {f | ∃ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), f = hu.2.2.2.toLp u}
  have key : ∀ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), Φ G (hu.2.2.2.toLp u) ∈ ArtinGalois.AutomorphicHeckeAnalysis.Kx.SphericalClosedSpan Z Sg := by
    intro u hu
    obtain ⟨⟨ν, d, hsp, -⟩, -⟩ := hSp k r Z hr Sg u u hu hu
    have := hsp.1
    have hip : ∀ A B, IsBoundedMeasurable₃ A → IsBoundedMeasurable₃ B → inner ℂ (Φ A (hu.2.2.2.toLp u)) (Φ B (hu.2.2.2.toLp u)) =
        ∫ x, star (A x) * B x * d x ∂ν := by
      intro A B hA' hB'
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← c2 A hA',
        ← ContinuousLinearMap.mul_apply, ← c1 _ _ (boundedMeasurable_star_data hA') hB', ← c5 u u ν d _ hu hu hsp (boundedMeasurable_mul_data (boundedMeasurable_star_data hA') hB')]
      rfl
    have hint : ∀ A B : Dat k → ℂ, IsBoundedMeasurable₃ A → IsBoundedMeasurable₃ B → Integrable (fun x => star (A x) * B x * d x) ν :=
      fun A B hA' hB' => integrable_boundedMeasurable_mul (boundedMeasurable_mul_data (boundedMeasurable_star_data hA') hB') hsp.2.1 hsp.2.2.1
    have hW : IsClosed (ArtinGalois.AutomorphicHeckeAnalysis.Kx.SphericalClosedSpan Z Sg : Set (FundamentalDomainL2 Z)) := Submodule.isClosed_topologicalClosure _
    show _ ∈ (ArtinGalois.AutomorphicHeckeAnalysis.Kx.SphericalClosedSpan Z Sg : Set (FundamentalDomainL2 Z))
    rw [← hW.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨G', hG', hclose, w, hwW, hw1, hw2⟩ :=
      hD hS hSat hSp hK hA hU k r Z hr Sg u hu ν d hsp G hG ((ε / 2) ^ 2) (by positivity)
    have hEq : Φ G' (hu.2.2.2.toLp u) = w := by
      set a := Φ G' (hu.2.2.2.toLp u)
      have ho : a - w ∈ (ClosedSpan₂ S')ᗮ := orth_of S' _ (by
        rintro s ⟨u', hu', rfl⟩
        obtain ⟨⟨ν', d', hsp', -⟩, -⟩ := hSp k r Z hr Sg u u' hu hu'
        rw [inner_sub_right, ← c5 u u' ν' d' G' hu hu' hsp' hG', hw1 u' hu' ν' d' hsp', sub_self])
      have hn : ‖a‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [@norm_sq_eq_re_inner ℂ, hip G' G' hG' hG', hw2]
        exact Complex.ofReal_re _
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w (a - w)
        (Submodule.inner_right_of_mem_orthogonal hwW ho)
      rw [add_sub_cancel] at hpy
      have h0 : ‖a - w‖ * ‖a - w‖ = 0 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖w‖]
      have := mul_self_eq_zero.mp h0
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    refine ⟨w, hwW, ?_⟩
    rw [dist_eq_norm, ← hEq]
    set a1 := Φ G (hu.2.2.2.toLp u)
    set a2 := Φ G' (hu.2.2.2.toLp u)
    have hJ : inner ℂ (a1 - a2) (a1 - a2) = ∫ x, star (G x - G' x) * (G x - G' x) * d x ∂ν := by
      have e : (fun x => star (G x - G' x) * (G x - G' x) * d x) = fun x =>
          (star (G x) * G x * d x - star (G x) * G' x * d x) - (star (G' x) * G x * d x - star (G' x) * G' x * d x) := by
        funext x; rw [star_sub]; ring
      have i12 : Integrable (fun x => star (G x) * G x * d x - star (G x) * G' x * d x) ν :=
        (hint G G hG hG).sub (hint G G' hG hG')
      have i34 : Integrable (fun x => star (G' x) * G x * d x - star (G' x) * G' x * d x) ν :=
        (hint G' G hG' hG).sub (hint G' G' hG' hG')
      rw [e, integral_sub i12 i34,
        integral_sub (hint G G hG hG) (hint G G' hG hG'), integral_sub (hint G' G hG' hG) (hint G' G' hG' hG'),
        ← hip G G hG hG, ← hip G G' hG hG', ← hip G' G hG' hG, ← hip G' G' hG' hG', inner_sub_left, inner_sub_right,
        inner_sub_right]
    have hsq : ‖a1 - a2‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [@norm_sq_eq_re_inner ℂ, hJ]
      exact (Complex.re_le_norm _).trans hclose
    have : ‖a1 - a2‖ ≤ ε / 2 := by
      nlinarith [norm_nonneg (a1 - a2), sq_nonneg (‖a1 - a2‖ - ε / 2)]
    linarith
  exact mapsTo_closedSpan S' (Φ G) (by rintro s ⟨u, hu, rfl⟩; exact key u hu) f hf

end ArtinGaloisProofs.ClosedSpanOperatorsKey
