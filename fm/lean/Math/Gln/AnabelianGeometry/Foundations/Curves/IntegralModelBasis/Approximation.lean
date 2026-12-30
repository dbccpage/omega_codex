import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.IntegralityCriterion
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.FundamentalInequality
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.FiniteOverTranscendental
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open scoped IntermediateField.algebraAdjoinAdjoin

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem gaussModel_red_mul₃ (M : GaussModel b F) (i : Fin M.n) {u v : F} (hu : u ∈ M.V i) (hv : v ∈ M.V i) :
    M.red i (u * v) = M.red i u * M.red i v := by
  rw [reduction_eq_residueMap M i hu, reduction_eq_residueMap M i hv, reduction_eq_residueMap M i ((M.V i).mul_mem _ _ hu hv),
    ← map_mul]
  rfl

theorem exists_integral_red_eq_and_red_eq_zero (h0 : M0) (M : GaussModel b F) (i : Fin M.n) (y : M.Fb i) :
    ∃ a ∈ IntegralOverChart b M.t, ∃ h : Polynomial b.O, h.map b.r ≠ 0 ∧
      M.red i a = aeval (M.red i M.t) (h.map b.r) * y ∧ ∀ j, j ≠ i → M.red j a = 0 := by
  have hc : CharP κ l := ((h0 l Ω F).2 κ b).1
  obtain ⟨w, hwV, hwi, hwj⟩ := exists_lift_red_eq_single M hc (Pi.single i y) i
  rw [Pi.single_eq_same] at hwi
  haveI : FiniteDimensional Ω⟮M.t⟯ F := by
    obtain ⟨hfg, ⟨x0, hx0, halg⟩, -⟩ := M.ff.1
    exact finiteDimensional_adjoin_of_transcendental₂ hfg x0 hx0 halg M.t M.ff.2.1
  haveI : Algebra.IsAlgebraic (Algebra.adjoin Ω {M.t}) F := Algebra.IsAlgebraic.trans _ Ω⟮M.t⟯ F
  obtain ⟨y0, hy0, hyi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin Ω {M.t}) w).exists_integral_multiple
  have hy0m : (y0 : F) ∈ (aeval (R := Ω) M.t).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact y0.2
  obtain ⟨D, hD⟩ := hy0m
  have hD0 : D ≠ 0 := by
    rintro rfl
    apply hy0; ext; rw [← hD]; simp
  obtain ⟨c, hc0, h, hh, hDh⟩ := exists_eq_C_mul_map_reduction_ne_zero₂ b D hD0
  refine ⟨aeval M.t (h.map b.O.subtype) * w, ?_, h, hh, ?_, fun j hj => ?_⟩
  · refine mem_It_of_Nm_of_forall_place h0 M (fun j => (M.V j).mul_mem _ _ (polynomialEvalValuationRing_coe M j h ▸ (PolynomialEvalValuationRing M j h).2) (hwV j))
      fun P hP => ?_
    have hint : IsIntegral (Algebra.adjoin Ω {M.t}) (aeval M.t (h.map b.O.subtype) * w) := by
      have he : aeval M.t (h.map b.O.subtype) * w =
          algebraMap (Algebra.adjoin Ω {M.t}) F (algebraMap Ω (Algebra.adjoin Ω {M.t}) c⁻¹) * (y0 • w) := by
        rw [Algebra.smul_def]
        change _ = algebraMap Ω F c⁻¹ * ((y0 : F) * w)
        have hcc : algebraMap Ω F c⁻¹ * algebraMap Ω F c = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
        rw [← hD, hDh]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
        linear_combination -(aeval M.t (Polynomial.map b.O.subtype h) * w) * hcc
      rw [he]
      exact (isIntegral_algebraMap).mul hyi
    have hs : IsIntegral (Subring.closure (insert M.t (Set.range (algebraMap Ω F))))
        (aeval M.t (h.map b.O.subtype) * w) := by
      refine isIntegral_of_range_algebraMap_subset ?_ hint
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      refine ⟨⟨x, ?_⟩, rfl⟩
      have hx' : x ∈ (Algebra.adjoin Ω {M.t}).toSubring := hx
      rw [Algebra.adjoin_eq_ring_closure] at hx'
      refine Subring.closure_mono ?_ hx'
      rintro z (hz | hz)
      · exact Set.mem_insert_of_mem _ hz
      · rw [Set.mem_singleton_iff.1 hz]; exact Set.mem_insert _ _
    refine isIntegral_closure_iff_forall_valuationSubring.1 hs P.1 ?_
    rintro z (rfl | ⟨c, rfl⟩)
    · exact hP
    · exact P.2.1 c
  · have hm : aeval M.t (h.map b.O.subtype) ∈ M.V i := polynomialEvalValuationRing_coe M i h ▸ (PolynomialEvalValuationRing M i h).2
    rw [gaussModel_red_mul₃ M i hm (hwV i), hwi, reduction_eq_residueMap M i hm]
    congr 1
    rw [← residueMap_polynomialEvalValuationRing M i h]
    congr 1
    exact Subtype.ext (polynomialEvalValuationRing_coe M i h).symm
  · have hm : aeval M.t (h.map b.O.subtype) ∈ M.V j := polynomialEvalValuationRing_coe M j h ▸ (PolynomialEvalValuationRing M j h).2
    rw [gaussModel_red_mul₃ M j hm (hwV j), hwj j hj, mul_zero]

end
end PadicSections.G.LocalCurveModels
