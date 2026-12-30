import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.LinearSystems.BaseDivisorDegree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

theorem cliffordRegularForms_holds : CliffordGenusBound := by
  intro k _ _ _ M _ _ _ _ _ m f hm hf hw hadj hD
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have h1 := succ_le_dim_baseDivisor_of_linearIndependent f hf
  have h2 := deg_linearSystemDivisor (k := k) f
  have h1' : ((r : ℤ) + 1) ≤ (dm k (LL (linearSystemDivisor k f)) : ℤ) := by exact_mod_cast h1
  have hD' : sysDeg k f + 2 ≤ 2 * ((r : ℤ) + 1) := by exact_mod_cast hD
  have h0 : 0 < dm k (WW (linearSystemDivisor k f)) := by
    rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub, dim_riemannRoch_pos_iff]
    refine ⟨1, one_ne_zero, fun V => ?_⟩
    obtain ⟨i, hi⟩ := exists_ord_eq_iInf V f
    have a1 := (hw i).resolve_left (hf.ne_zero i) V
    rw [ordw_eq_ord_add_ordw_one V (hf.ne_zero i), hi] at a1
    rw [Finsupp.sub_apply, form_divisor_apply_eq_formOrder, baseDivisor_apply_eq_neg_iInf_ord, ord_one]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at a1
    omega
  have hC := cliffordInequality_holds₂ k M (linearSystemDivisor k f) (by omega) h0
  have hE := cliffordEqualityCase_holds₂ k M (linearSystemDivisor k f) (by omega) h0 (by omega)
  have hRR := (riemannRochTheorem_holds k M (linearSystemDivisor k f)).2.2.2
  refine ⟨?_, by push_cast; omega⟩
  rcases hE with ⟨u, hu, hV⟩ | ⟨u, hu, hV⟩ | hH
  · have a1 := (hRR u hu).1
    have a2 : deg (-linearSystemDivisor k f) = 0 := by
      rw [deg_eq_finsum, ← a1]
      exact finsum_congr fun V => (hV V).symm
    rw [deg_neg] at a2
    omega
  · have a1 := (hRR u hu).2
    have a2 : deg (linearSystemDivisor k f) = 2 * (gen k M : ℤ) - 2 := by
      rw [deg_eq_finsum, ← a1]
      exact finsum_congr fun V => (hV V).symm
    omega
  · have a0 := finiteDimensional_WS (0 : Dv k M)
    have hm' : ∀ i, f i ∈ FormSubspaceOfDivisor (0 : Dv k M) := fun i => (mem_formSubspaceOfDivisor_iff _ _).mpr (hw i)
    have a1 : LinearIndependent k fun i => (⟨f i, hm' i⟩ : FormSubspaceOfDivisor (0 : Dv k M)) :=
      LinearIndependent.of_comp (FormSubspaceOfDivisor (0 : Dv k M)).subtype hf
    have a2 : r + 1 ≤ gen k M := by simpa [gen, dm_WW_eq_finrank_WS] using a1.fintype_card_le_finrank
    refine absurd hH ((canonicalMapDegree_holds k M (by omega)).2.mp (top_le_iff.mp ?_))
    rw [← hadj]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro z ⟨i, j, rfl⟩
    exact ⟨_, hw i, _, hw j, rfl⟩

end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
