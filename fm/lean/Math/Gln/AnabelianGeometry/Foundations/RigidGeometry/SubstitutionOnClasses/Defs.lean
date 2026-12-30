import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.Regularity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.ParameterImage
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ChartFixed
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section O6eG
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

def IsSubstitutionDatum (ζ : K →+* K) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ) : Prop :=
  (∀ j i, i < 0 → C.co (U : K) j i = 0) ∧ (∀ j, ‖C.co (U : K) j 0‖ < 1 ∧ ‖C.co (U : K) j 1‖ = 1) ∧
    (∀ j i, ‖C.co (U : K) j i‖ ≤ 1) ∧
    ∀ x j m, HasSum (fun n : ℤ => C.co x (π j) n * C.co ((U ^ n : Kˣ) : K) j m) (C.co (ζ x) j m)

theorem substitutionPerm_pi (s : ConstantPreservingAut₃ Ω F) (hs : OnK s 1) (ht : s.σ M.t = M.t) (ζ : K →+* K)
    (hex : ∀ x, X.ex (s.σ x) = ζ (X.ex x)) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ) (hU : IsSubstitutionDatum (C := C) ζ π U)
    (j : Fin (r + 1)) : π (ImageDisc X (preservesIntegralConstants_of_OnK_one hs ht) j) = j := by
  have he := preservesIntegralConstants_of_OnK_one hs ht
  obtain ⟨hs', ht'⟩ := OnK_inv_one_and_fixes_t hs ht
  have he' := preservesIntegralConstants_of_OnK_one hs' ht'
  have hsm : M.SameChartValues (X.w (π (ImageDisc X he j))) (X.w j) := by
    intro a ha
    have hIt : ∀ e, a ∈ IntegralOverChart b (M.ch (X.w e)) := fun e => by
      rw [chart_discCentre_eq_inv X e]; rw [chart_discCentre_eq_inv X] at ha; exact ha
    obtain ⟨c, -, hc⟩ := centrePlace_over_disc X (π (ImageDisc X he j)) a ha
    refine ⟨b.r c, hc, ?_⟩
    have hV : ∀ e, a ∈ M.V (X.w e).1 := fun e => mem_V_of_mem_integralOverChart M (X.w e) _ a (hIt e)
    have hreg : ∀ e, ∀ n, n < (0 : ℤ) → C.co (X.ex a) e n = 0 := fun e =>
      ((X.xp.2.2 a).2.2.2 e).2.1.1 (fun P hP => mem_place_of_mem_integralOverChart hP (hIt e))
    have hbd : ∀ e n, ‖C.co (X.ex a) e n‖ ≤ 1 := fun e => ((X.xp.2.2 a).2.2.2 e).1.1 (hV e)
    have hvd := ((((X.xp.2.2 a).2.2.2 (π (ImageDisc X he j))).2.2 (hV _) c).1 hc).1
    have hVs : s.σ a ∈ M.V (X.w (ImageDisc X he j)).1 := map_mem_valuationRing_imageDisc X he j a (hV j)
    obtain ⟨hA1, hA2⟩ := coeff_substitution_neg_eq_zero_and_constCoeff_le C.toLr ζ π U hU.2.2.2 (hU.1 _) (hU.2.1 _).1 (hreg _) (hbd _)
    have hvs : Val (X.w (ImageDisc X he j)).2 (M.red _ (s.σ a)) (b.r c) := by
      refine ((((X.xp.2.2 (s.σ a)).2.2.2 (ImageDisc X he j)).2.2 hVs c).2 ⟨?_, fun n hn => ?_⟩)
      · rw [hex]
        have e1 : C.co (ζ (X.ex a)) (ImageDisc X he j) 0 - b.j c =
            (C.co (ζ (X.ex a)) (ImageDisc X he j) 0 - C.co (X.ex a) (π (ImageDisc X he j)) 0) +
              (C.co (X.ex a) (π (ImageDisc X he j)) 0 - b.j c) := by ring
        rw [e1]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
          (max_lt (lt_of_le_of_lt hA2 (hU.2.1 _).1) hvd)
      · rw [hex, hA1 n hn, norm_zero]; exact one_pos
    have h2 := placeValue_reduction_imageDisc X s.inv hs' he' (ImageDisc X he j) (s.σ a) c hvs
    rw [imageDisc_inv_imageDisc X s he he' j] at h2
    have h3 : s.inv.σ (s.σ a) = a := s.σ.symm_apply_apply a
    rw [h3] at h2
    exact h2
  have := ((X.pl.2.2.2.2 (π (ImageDisc X he j))).1).1 (X.w j) hsm
  exact (X.pl.2.2.1 this).symm

end O6eG
end PadicSections.G.LocalCurveModels
