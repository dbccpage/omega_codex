import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnTerms.TransportedTerm
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section O6fF
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem transportedTerm_component_eq (T : Tm E S S') (W : DoubleSeries S S') (ζ : S.K ≃+* S.K) (h : ∀ t, ‖ζ t‖ ≤ ‖t‖) (h' : ∀ t, ‖ζ.symm t‖ ≤ ‖t‖)
    (hc : ∀ c, ζ (S.C.c c) = S.C.c c) (hA : ∀ x ∈ S.C.A, ζ.symm x ∈ S.C.A) (hB : ∀ x ∈ S.C.B, ζ.symm x ∈ S.C.B)
    (hRk : ∀ x, S.CoverSeriesCondition x → S.CoverSeriesCondition (ζ.symm x)) (i : Fin 3) :
    (TransportedTerm T ζ h' hc hA hB hRk).g W i = CoeffwiseEquivSymm W ζ h h' (T.g W i) := by
  unfold Tm.g
  rw [map_mul, ringEquiv_map_ringInverse, map_add, map_sub, coeffwiseEquivSymm_baseChange W ζ h h' hc, coeffwiseEquivSymm_baseChange W ζ h h' hc, coeffwiseEquivSymm_const, coeffwiseEquivSymm_const]
  rfl

theorem Al_transportedTerm (T : Tm E S S') (W : DoubleSeries S S') (ζ : S.K ≃+* S.K) (h : ∀ t, ‖ζ t‖ ≤ ‖t‖) (h' : ∀ t, ‖ζ.symm t‖ ≤ ‖t‖)
    (hc : ∀ c, ζ (S.C.c c) = S.C.c c) (hA : ∀ x ∈ S.C.A, ζ.symm x ∈ S.C.A) (hB : ∀ x ∈ S.C.B, ζ.symm x ∈ S.C.B)
    (hRk : ∀ x, S.CoverSeriesCondition x → S.CoverSeriesCondition (ζ.symm x)) {α w : W.K} (hAl : T.ComparesIdealsNearOne W α w) :
    (TransportedTerm T ζ h' hc hA hB hRk).ComparesIdealsNearOne W (CoeffwiseEquivSymm W ζ h h' α) (CoeffwiseEquivSymm W ζ h h' w) := by
  obtain ⟨h1, h2, ⟨β, hβB, hβU, hβn, hα⟩, h4⟩ := hAl
  refine ⟨?_, fun j n => ?_, ⟨CoeffwiseEquivSymm W ζ h h' β, coeffwiseEquivSymm_mem_powerSeriesSubring W ζ h h' hβB, ?_, ?_, ?_⟩, ?_⟩
  · rw [show CoeffwiseEquivSymm W ζ h h' w - 1 = CoeffwiseEquivSymm W ζ h h' (w - 1) by rw [map_sub, map_one], norm_coeffwiseEquivSymm]
    exact h1
  · rw [coeff_coeffwiseEquivSymm, coeff_coeffwiseEquivSymm]
    exact ⟨hRk _ (h2 j n).1, hRk _ (h2 j n).2⟩
  · obtain ⟨y, hy, hβy, hyn⟩ := hβU
    exact ⟨CoeffwiseEquivSymm W ζ h h' y, coeffwiseEquivSymm_mem_powerSeriesSubring W ζ h h' hy, by rw [← map_mul, hβy, map_one],
      (norm_coeffwiseEquivSymm W ζ h h' y).le.trans hyn⟩
  · rw [norm_coeffwiseEquivSymm]; exact hβn
  · rw [hα, map_mul, map_mul, coeffwiseEquivSymm_monomial]
    rfl
  · have := span_image_eq_of_span_eq W.C.A (CoeffwiseEquivSymm W ζ h h') (fun x hx => coeffwiseEquivSymm_mem_regularSubring W ζ h h' hc hx) h4
    simp only [Set.image_insert_eq, Set.image_singleton, map_mul, map_one] at this
    simp only [transportedTerm_component_eq T W ζ h h' hc hA hB hRk]
    exact this

end O6fF
end PadicSections.G.LocalCurveModels
