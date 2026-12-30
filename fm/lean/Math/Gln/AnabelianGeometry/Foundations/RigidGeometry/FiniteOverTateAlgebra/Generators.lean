import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.Division
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity M τ C)

theorem exists_eq_sum_tateSeriesEval_mul_of_regular (hD : IntegralAfterDenominator) {N : ℕ} {e : Fin N → F}
    (hrep : ∀ a ∈ IntegralOverChart b M.t, ∃ (p : Fin N → Polynomial b.O) (d : Polynomial b.O), d.map b.r = 1 ∧
      d.eval₂ (ArtinSchreierPicard.up b.O) M.t * a = ∑ s, (p s).eval₂ (ArtinSchreierPicard.up b.O) M.t * e s)
    {y : K} (hy : y ∈ C.A) :
    ∃ g : Fin N → ℕ → ℂ_[l], (∀ s, Tendsto (g s) atTop (nhds 0)) ∧
      y = ∑ s, TateSeriesEval C.toLr (X.ex M.t) (g s) * X.ex (e s) := by
  haveI : IsUltrametricDist K := C.um.1
  haveI : CompleteSpace K := C.um.2.1
  have h1K : ‖(1 : K)‖ ≤ 1 := C.um.2.2.1
  have hz := norm_ex_t_le_one X
  have hfn : ∀ p : PolarIndex r, ∃ h : Fin N → PowerSeries ℂ_[l], (∀ s n, ‖PowerSeries.coeff n (h s)‖ ≤ 1) ∧
      (∀ s, Tendsto (fun n => PowerSeries.coeff n (h s)) atTop (nhds 0)) ∧
      X.ex (X.fn p) = ∑ s, TateSeriesEval C.toLr (X.ex M.t) (fun n => PowerSeries.coeff n (h s)) * X.ex (e s) := by
    intro p
    obtain ⟨d, hd, hdI⟩ := hD l Ω κ F b M k r D K τ C X (X.fn p) (ex_fn_mem_A X p) (norm_coeff_ex_fn_le_one X p)
    exact eq_sum_tateSeriesEval_of_denominator X hrep hd hdI
  choose H hHb hHt hHe using hfn
  have h1 : (1 : F) ∈ IntegralOverChart b M.t := isIntegral_one
  obtain ⟨H1, -, -, -, hH1t, hH1e⟩ := integral_eq_sum_tateSeriesEval_mul X hrep h1
  rw [map_one] at hH1e
  obtain ⟨hs, hdec⟩ := eq_const_add_tsum_polar X hy
  set y0 := C.co y 0 0 with hy0
  set G : Fin N → PolarIndex r → ℕ → ℂ_[l] := fun s p n => po (C.co y) p * PowerSeries.coeff n (H p s) with hG
  have hw := (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_polar_coeff_zero C.toLr y))
  have hGb : ∀ s p n, ‖G s p n‖ ≤ ‖po (C.co y) p‖ := fun s p n => by
    rw [hG, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hHb p s n)
  have hGt : ∀ s p, Tendsto (G s p) atTop (nhds 0) := fun s p => by
    have := (hHt p s).const_mul (po (C.co y) p); rwa [mul_zero] at this
  have hsw := fun s => tsum_tateSeriesEval C.toLr h1K hz hw (hGb s) (hGt s)
  have hA1 : ∀ s, Tendsto (fun n => y0 * PowerSeries.coeff n (H1 s)) atTop (nhds 0) := fun s => by
    have := (hH1t s).const_mul y0; rwa [mul_zero] at this
  refine ⟨fun s => (fun n => y0 * PowerSeries.coeff n (H1 s)) + (fun n => ∑' p, G s p n), fun s => ?_, ?_⟩
  · have := (hA1 s).add (hsw s).2.1; rwa [add_zero] at this
  have polarization_condition : ∀ p, C.c (po (C.co y) p) * X.ex (X.fn p) =
      ∑ s, TateSeriesEval C.toLr (X.ex M.t) (G s p) * X.ex (e s) := fun p => by
    rw [hHe p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← tateSeriesEval_const_mul C.toLr h1K hz (hHt p s)]
  have hsum2 : ∑' p, C.c (po (C.co y) p) * X.ex (X.fn p) =
      ∑ s, TateSeriesEval C.toLr (X.ex M.t) (fun n => ∑' p, G s p n) * X.ex (e s) := by
    simp_rw [polarization_condition]
    rw [Summable.tsum_finsetSum (fun s _ => ((hsw s).1.mul_right (X.ex (e s))))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [((hsw s).1).tsum_mul_right, (hsw s).2.2]
  have hcon : C.c y0 = ∑ s, TateSeriesEval C.toLr (X.ex M.t) (fun n => y0 * PowerSeries.coeff n (H1 s)) * X.ex (e s) := by
    rw [← mul_one (C.c y0), hH1e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← tateSeriesEval_const_mul C.toLr h1K hz (hH1t s)]
  conv_lhs => rw [hdec, hsum2, hcon, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← add_mul, tateSeriesEval_add C.toLr h1K hz (hA1 s) (hsw s).2.1]
end
end PadicSections.G.LocalCurveModels
