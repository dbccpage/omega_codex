import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.RootsInFixedField
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F]
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [IsGalois M Ω]
  {π : (Ω ≃ₐ[M] Ω) →* F} {D : Finset (Qb p)} {S : Finset (Place (Qb p) M)} {ε : ℕ → Qb p}

theorem not_liesOverInfty_of_valuation_lt_one (V : Place (Qb p) M) {a : Qb p} (h : V.1.valuation (linearParameter M a) < 1) : ¬ LiesOverInfty V := by
  have h1 : linearParameter M a ∈ V.1 := (V.1.valuation_le_one_iff _).1 h.le
  have h2 : algebraMap (RatFunc (Qb p)) M RatFunc.X = linearParameter M a + algebraMap (Qb p) M a := by
    unfold linearParameter
    rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M, RatFunc.algebraMap_eq_C, ← map_add,
      sub_add_cancel]
  unfold LiesOverInfty
  rw [not_lt, V.1.valuation_le_one_iff, h2]
  exact V.1.add_mem _ _ h1 (V.2.1 a)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_cusp_isConj_stabilising_place {n : ℕ} {b : Fin n → Place (Qb p) M} {x : Fin n → F} {a : Qb p} (hL : CurveSurfaceGroup.IsBranchLocusOverLine D S)
    (hG : CurveSurfaceGroup.Grp p S π) (hε : CurveSurfaceGroup.Eps p ε) (hC : CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b x) (ha : a ∈ D)
    (hU : ∀ V : Place (Qb p) M, LiesOver V (X - C a) → IsUnif V (linearParameter M a)) (O : Place (Qb p) (kernelFixedField π))
    (hO : O.1.valuation (algebraMap M (kernelFixedField π) (linearParameter M a)) < 1) :
    ∃ c : Fin n, (b c).1 = O.1.comap (algebraMap M (kernelFixedField π)) ∧ (b c).1.valuation (linearParameter M a) < 1 ∧
      ∃ γ : Ω ≃ₐ[M] Ω, IsConj (π γ) (x c) ∧ π γ ≠ 1 ∧
        ∀ z : kernelFixedField π, z ∈ O.1 ↔ (⟨γ z, algEquiv_apply_mem_kernelFixedField π γ z.2⟩ : kernelFixedField π) ∈ O.1 := by
  have hp : p.Prime := Fact.out
  have : Algebra.IsIntegral M (kernelFixedField π) := isIntegral_kernelFixedField
  have hv : (placeBelowIntegralExtension algebraMap_kernelFixedField_apply O).1.valuation (linearParameter M a) < 1 := (valuation_map_lt_one_iff_comap_valuation_lt_one _ O.1 _).1 hO
  have hl : LiesOver (placeBelowIntegralExtension algebraMap_kernelFixedField_apply O) (X - C a) := (liesOver_X_sub_C_iff_valuation_linearParameter_lt_one _ a).2 hv
  obtain ⟨c, hc⟩ := (hC.2.1 _).1 ((hL.2.1 _).2 (Or.inr ⟨a, ha, hl⟩))
  obtain ⟨γ, ⟨O', hO', hν⟩, hγ⟩ := hC.2.2 c
  rw [← hc] at hv hl
  have hb : (b c).1 = O.1.comap (algebraMap M (kernelFixedField π)) := by rw [hc]; rfl
  obtain ⟨Ot, hOt⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := Ω) O.1
  obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := M) Ot O' fun m => by
    have h1 : m ∈ O'.comap (algebraMap M Ω) ↔ m ∈ O.1.comap (algebraMap M (kernelFixedField π)) := by rw [hO'.1, hb]
    exact ((kernelFixedField_mem_valuationSubring_iff_coe_mem O.1 Ot hOt (algebraMap M (kernelFixedField π) m)).symm.trans h1.symm :)
  refine ⟨c, hb, hv, δ⁻¹ * γ * δ, ?_, fun h1 => ?_, fun z => ?_⟩
  · refine IsConj.trans (isConj_iff.2 ⟨π δ, ?_⟩) hγ
    simp only [map_mul, map_inv]
    group
  · have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed M
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω (linearParameter M a)) (pow_pos hp.pos 1)
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_pow (pow_pos hp.pos 1).ne'] at hr
      exact (_root_.map_ne_zero _).2 (linearParameter_ne a) hr.symm
    have h2 : γ r = r := by
      refine (IntermediateField.mem_fixedField_iff _ _).1 (root_linearParameter_mem_kernelFixedField hL hG hε ha hr) γ ?_
      rw [MonoidHom.mem_ker]
      simp only [map_mul, map_inv] at h1
      calc π γ = π δ * ((π δ)⁻¹ * π γ * π δ) * (π δ)⁻¹ := by group
        _ = 1 := by rw [h1]; group
    rw [hν _ 1 r (hU _ hl) hr] at h2
    have h3 : algebraMap M Ω (algebraMap (Qb p) M (ε 1)) = 1 := mul_right_cancel₀ hr0 (h2.trans (one_mul r).symm)
    have h4 : ε 1 = 1 := (algebraMap (Qb p) M).injective ((algebraMap M Ω).injective (by
      rw [h3, map_one, map_one]))
    exact (hε 1).1.ne_one (by rw [pow_one]; exact hp.one_lt) h4
  · rw [kernelFixedField_mem_valuationSubring_iff_coe_mem O.1 Ot hOt, kernelFixedField_mem_valuationSubring_iff_coe_mem O.1 Ot hOt, hδ, hO'.2, hδ]
    show γ (δ z) ∈ O' ↔ δ (δ.symm (γ (δ z))) ∈ O'
    rw [AlgEquiv.apply_symm_apply]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
