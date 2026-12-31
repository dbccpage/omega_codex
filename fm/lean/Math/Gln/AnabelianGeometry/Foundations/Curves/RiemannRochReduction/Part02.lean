import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochReduction.SpanningReductions
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochReduction.CommonDenominator
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.DimensionSemicontinuity
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.RiemannRochLargeDegree

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem reductionSpansRiemannRochSpace_holds : PadicSections.G.RiemannRochReductionParts.ReductionSpansRiemannRochSpace := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s u rd rp hs hR E D hO hdeg
  have hF := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hfin : ∀ D : C.Dv, FiniteDimensional Ω (B.LSp D) := fun D => (hC.2.1.1 D).1
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base Ω C.F hF
  have := hfin D
  obtain ⟨n, f, hfEL, hfi, hfs⟩ := exists_rational_basis C E (B.LSp D) hO
  obtain ⟨M, hM0, hMu, hMi, hrep⟩ :=
    exists_common_denominator_unit hp hU C hC s u rd rp hR E f (fun j => (hfEL j).1)
  obtain ⟨m, e, A, heb, hei, hAE, hgA⟩ := exists_common_coordinates_linearIndependent C hC E (fun j => f j * M) hrep
  have hgA' : ∀ i, f i * M = ∑ α, A i α • e α := hgA
  have hAi : LinearIndependent Ω A := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcoef : ∀ α, ∑ i, g i * A i α = 0 := fun α => by
      have := congrFun hg α
      simpa [Finset.sum_apply] using this
    have h1 : (∑ i, g i • f i) * M = 0 := by
      rw [Finset.sum_mul]
      simp_rw [smul_mul_assoc, hgA', Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, hcoef, zero_smul, Finset.sum_const_zero]
    have h2 : ∑ i, g i • f i = 0 := (mul_eq_zero.1 h1).resolve_right hM0
    exact (Fintype.linearIndependent_iff.1 hfi) g h2
  obtain ⟨Bm, hBc, hBw, hBi⟩ :=
    PadicSections.G.ReductionEchelonBasis.exists_integral_echelon_form_linearIndependent s.w s.ρ E.toSubfield n m A (fun i α => hAE i α) hAi
  choose c hcE hcB using hBc
  set H : Fin n → C.F := fun i => ∑ j, c i j • f j with hH
  have hHnum : ∀ i, H i * M = ∑ α, Bm i α • e α := by
    intro i
    simp only [hH, Finset.sum_mul, smul_mul_assoc, hgA', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_smul, hcB i, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  have he_u : ∀ α, ∃ h : e α ∈ u, rd ⟨e α, h⟩ = e α := fun α =>
    hR.2.2.2.1 (e α) (FL_monotone_of_le C bot_le (heb α))
  have hB_u : ∀ i α, ∃ h' : algebraMap Ω C.F (Bm i α) ∈ u,
      rd ⟨_, h'⟩ = algebraMap Ω C.F (s.ρ ⟨Bm i α, hBw i α⟩) := fun i α => hR.2.2.1 _ (hBw i α)
  choose heu herd using he_u
  choose hbu hbrd using hB_u
  let num : Fin n → u := fun i => ∑ α, (⟨algebraMap Ω C.F (Bm i α), hbu i α⟩ : u) * ⟨e α, heu α⟩
  have hnum : ∀ i, (num i : C.F) = H i * M := by
    intro i
    rw [hHnum i]
    simp only [num, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Algebra.smul_def]
  let Mi : u := ⟨M⁻¹, hMi⟩
  let h : Fin n → u := fun i => num i * Mi
  have hhH : ∀ i, (h i : C.F) = H i := by
    intro i
    simp only [h, Mi, MulMemClass.coe_mul, hnum i]
    field_simp
  have hMiu : IsUnit Mi := by
    refine isUnit_iff_exists_inv.2 ⟨⟨M, hMu⟩, ?_⟩
    apply Subtype.ext
    simp only [Mi, MulMemClass.coe_mul, OneMemClass.coe_one]
    exact inv_mul_cancel₀ hM0
  have hr0 : rd Mi ≠ 0 := (hMiu.map rd).ne_zero
  have hrdh : ∀ i, rd (h i) =
      (∑ α, algebraMap Ω C.F (PadicSections.G.ReductionEchelonBasis.red s.w s.ρ (Bm i α)) * e α) * rd Mi := by
    intro i
    simp only [h, num, map_mul, map_sum, herd, hbrd, PadicSections.G.ReductionEchelonBasis.red_of s.w s.ρ (hBw _ _)]
  have hHL : ∀ i, H i ∈ B.LSp D := fun i =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hfEL j).2
  have hHE : ∀ i, H i ∈ C.FunctionSubfieldOver E := by
    intro i
    refine Subfield.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (Or.inr ⟨c i j, hcE i j, rfl⟩)) (hfEL j).1
  have hmem : ∀ i, rd (h i) ∈ B.LSp (Finsupp.mapDomain rp D) := fun i =>
    C.reduction_mem_riemannRochSpace_mapDomain hdiv hunif hR (h i) (by rw [hhH i]; exact hHL i)
  have hind : LinearIndependent Ω (fun i => rd (h i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : ∑ i, g i • rd (h i) = (∑ α, (∑ i, g i * PadicSections.G.ReductionEchelonBasis.red s.w s.ρ (Bm i α)) • e α) *
        rd Mi := by
      simp only [hrdh, Finset.sum_mul, Algebra.smul_def, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum] at hg
    have h1 := (mul_eq_zero.1 hg).resolve_right hr0
    have h2 := (Fintype.linearIndependent_iff.1 hei) _ h1
    apply (Fintype.linearIndependent_iff.1 hBi) g
    funext α
    simpa [Finset.sum_apply] using h2 α
  refine ⟨n, h, fun i => ⟨by rw [hhH i]; exact hHE i, by rw [hhH i]; exact hHL i⟩, ?_⟩
  have hdm : B.HDiv.deg (Finsupp.mapDomain rp D) = B.HDiv.deg D := deg_mapDomain_places hF rp D
  have e1 := PadicSections.G.LargeDegreeRiemannRoch.riemann_roch_of_large_degree hU C hC D (by omega)
  have e2 := PadicSections.G.LargeDegreeRiemannRoch.riemann_roch_of_large_degree hU C hC (Finsupp.mapDomain rp D) (by omega)
  have hlD : C.ℓ D = n := by
    unfold Cv.ℓ; rw [← hfs, finrank_span_eq_card hfi, Fintype.card_fin]
  have hlR : Module.finrank Ω (B.LSp (Finsupp.mapDomain rp D)) = n := by
    have : (C.ℓ (Finsupp.mapDomain rp D) : ℤ) = C.ℓ D := by rw [e1, e2, hdm]
    rw [← hlD]; exact_mod_cast this
  have := hfin (Finsupp.mapDomain rp D)
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hmem i)
  · rw [finrank_span_eq_card hind, Fintype.card_fin, hlR]

end PadicSections.G.Mv
