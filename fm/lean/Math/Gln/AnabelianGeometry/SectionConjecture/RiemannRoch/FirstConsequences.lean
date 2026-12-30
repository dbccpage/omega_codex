import Gln.AnabelianGeometry.SectionConjecture.RiemannRoch.Hypotheses
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.CanonicalDivisorUniformizer
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Differentials.CanonicalDivisor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Differentials.UniformizerGenerates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RationalFunctionField.CurveInstance
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.FinitelyGeneratedOfTranscendental
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.OfResidueTheorem
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRochSpace.FiniteDimensional
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRochSpace.NegativeDegreeVanishing

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.RiemannRochCurve
open scoped IntermediateField Classical
open AlgebraicCurve

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

section
variable [Algebra.EssFiniteType k F] [IsCurveOver k F]

scoped instance hasCanonicalDivisor : HasCanonicalDivisor (K := k) (F := F) := hasCanonicalDivisor_of_isCurveOver
scoped instance dCoordGenerates (v : AlgebraicCurve.Place k F) : v.DCoordGenerates := dCoordGenerates_of_isCurveOver v

theorem riemannRoch_and_constantsAreBase (h : RiemannRochHypotheses) : FunctionFieldRiemannRoch k F ∧ ConstantsAreBase k F := by
  obtain ⟨t, ht, hfin, hsep⟩ := IsCurveOver.exists_separating_transcendental (K := k) (F := F)
  let e : RatFunc k ≃ₐ[k] k⟮t⟯ := RatFunc.algEquivOfTranscendental t ht
  let _ : Algebra (RatFunc k) F := ((algebraMap k⟮t⟯ F).comp e.toRingEquiv.toRingHom).toAlgebra
  have hc : (algebraMap (RatFunc k) F).comp e.symm.toRingEquiv.toRingHom =
      (RingEquiv.refl F).toRingHom.comp (algebraMap k⟮t⟯ F) := by
    ext x
    change algebraMap k⟮t⟯ F (e (e.symm x)) = algebraMap k⟮t⟯ F x
    rw [e.apply_symm_apply]
  have : IsScalarTower k (RatFunc k) F := .of_algebraMap_eq fun a => by
    change _ = algebraMap k⟮t⟯ F (e (algebraMap k (RatFunc k) a))
    rw [e.commutes, ← IsScalarTower.algebraMap_apply]
  have : Module.Finite (RatFunc k) F := Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hc
  have : Algebra.IsSeparable (RatFunc k) F := Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hc
  have : IsCurveOver k (RatFunc k) := instIsCurveOverRatFunc k
  have : Algebra.EssFiniteType k (RatFunc k) := by
    have : Algebra.EssFiniteType (Polynomial k) (RatFunc k) := .of_isLocalization _ (nonZeroDivisors (Polynomial k))
    exact .comp k (Polynomial k) (RatFunc k)
  refine ⟨h.riemannRoch, ?_⟩
  obtain ⟨v⟩ := FermatProofs.S_AlgebraicCurve_functionFieldRiemannRoch_of_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField.nonempty_place_of_ratFunc_tower k F
  exact FermatProofs.S_AlgebraicCurve_functionFieldRiemannRoch_of_residueTheoremK_of_isAlgClosed.AlgebraicCurve.constantsAreBase_of_deg_eq_one v
    (IsCurveOver.deg_eq_one_of_isAlgClosed v)

theorem finite_lSpace (h : RiemannRochHypotheses) (D : Divisor k F) : FiniteDimensional k (AlgebraicCurve.LSpace D) := by
  have : FiniteDimensional k (AlgebraicCurve.LSpace (0 : Divisor k F)) := by
    rw [show AlgebraicCurve.LSpace (0 : Divisor k F) = _ from (riemannRoch_and_constantsAreBase h).2]
    exact LinearMap.finiteDimensional_range _
  exact finiteDimensional_lSpace D

theorem ell_canonical (h : RiemannRochHypotheses) {ω : Ω[F⁄k]} (hω : ω ≠ 0) : ell (canonicalDivisorOf hω) = AlgebraicCurve.genus k F := by
  have h1 := (riemannRoch_and_constantsAreBase (k := k) (F := F) h).1 hω 0
  rw [ell_zero_eq_one_of_constantsAreBase (riemannRoch_and_constantsAreBase h).2, sub_zero, map_zero] at h1
  omega

theorem degree_canonical (h : RiemannRochHypotheses) {ω : Ω[F⁄k]} (hω : ω ≠ 0) :
    Divisor.degree (canonicalDivisorOf hω) = 2 * (AlgebraicCurve.genus k F : ℤ) - 2 := by
  have h1 := (riemannRoch_and_constantsAreBase (k := k) (F := F) h).1 hω (canonicalDivisorOf hω)
  rw [sub_self, ell_zero_eq_one_of_constantsAreBase (riemannRoch_and_constantsAreBase h).2, ell_canonical h] at h1
  omega

theorem ell_large (h : RiemannRochHypotheses) (D : Divisor k F) (hD : 2 * (AlgebraicCurve.genus k F : ℤ) - 1 ≤ Divisor.degree D) :
    (ell D : ℤ) = Divisor.degree D + 1 - AlgebraicCurve.genus k F := by
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[F⁄k])
  have h1 := (riemannRoch_and_constantsAreBase (k := k) (F := F) h).1 hω D
  rw [ell_eq_zero_of_degree_neg (D := canonicalDivisorOf hω - D) (by rw [map_sub, degree_canonical h]; omega)] at h1
  simpa using h1

theorem degree_eq_sum (D : Divisor k F) : Divisor.degree D = D.sum fun _ n => n := by
  simp [Divisor.degree, IsCurveOver.deg_eq_one_of_isAlgClosed]

theorem exists_D_eq (v : AlgebraicCurve.Place k F) {x : F} (hx : x ∈ v.toValuationSubring) :
    ∃ c ∈ v.toValuationSubring, KaehlerDifferential.D k F x = c • v.dCoord :=
  FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.exists_mem_D_eq_smul_D_of_isCurveOver v
    v.ord_uniformizer hx

theorem D_ne_zero (v : AlgebraicCurve.Place k F) {f : F} (hf : v.ord f = 1) : KaehlerDifferential.D k F f ≠ 0 := by
  obtain ⟨u, -, hu⟩ := FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.exists_ord_eq_zero_D_eq_smul_D_of_isCurveOver
    v f v.uniformizer hf v.ord_uniformizer
  intro h0
  apply v.dCoord_ne_zero
  rw [v.dCoord_eq, hu, h0, smul_zero]
end

omit [IsAlgClosed k] in
theorem mem_iff_ord (v : AlgebraicCurve.Place k F) {f : F} : f ∈ v.toValuationSubring ↔ f = 0 ∨ 0 ≤ v.ord f := by
  refine ⟨fun hf => v.adicValuation_le_one_iff.1 (v.adicValuation_le_one_of_mem hf), fun hf => ?_⟩
  rcases eq_or_ne f 0 with rfl | h0
  · exact zero_mem _
  have h := hf.resolve_left h0
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow h0 hπ
  rw [hu, show v.ord f = (((v.ord f).toNat : ℕ) : ℤ) from (Int.toNat_of_nonneg h).symm, zpow_natCast]
  exact mul_mem (u : v.toValuationSubring).2 (pow_mem (π : v.toValuationSubring).2 _)

variable [Algebra.EssFiniteType k F] [IsCurveOver k F]

theorem ordDifferential_pos (v : AlgebraicCurve.Place k F) {f : F} (hf : KaehlerDifferential.D k F f ≠ 0) (c : k)
    (hc : 2 ≤ v.ord (f - algebraMap k F c)) : 0 < v.ordDifferential (KaehlerDifferential.D k F f) := by
  have hπ0 := v.uniformizer_ne_zero
  have hπ := v.ord_uniformizer
  set π := v.uniformizer with hπd
  have hg0 : f - algebraMap k F c ≠ 0 := fun h => by simp [h] at hc
  set y := (f - algebraMap k F c) * π⁻¹ * π⁻¹ with hy
  have hym : y ∈ v.toValuationSubring := (mem_iff_ord v).2 (Or.inr (by
    rw [hy, v.ord_mul (mul_ne_zero hg0 (inv_ne_zero hπ0)) (inv_ne_zero hπ0), v.ord_mul hg0 (inv_ne_zero hπ0), v.ord_inv]
    omega))
  have hπm : π ∈ v.toValuationSubring := (mem_iff_ord v).2 (Or.inr (by omega))
  obtain ⟨a, ha, hay⟩ := exists_D_eq v hym
  have hfe : f = π * (π * y) + algebraMap k F c := by rw [hy]; field_simp; ring
  have hD : KaehlerDifferential.D k F f = (π * (π * a + 2 * y)) • v.dCoord := by
    rw [hfe, map_add, Derivation.map_algebraMap, add_zero, Derivation.leibniz, Derivation.leibniz, hay, v.dCoord_eq, ← hπd]
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  have hb0 : π * a + 2 * y ≠ 0 := fun h => hf (by rw [hD, h, mul_zero, zero_smul])
  have hb : π * a + 2 * y ∈ v.toValuationSubring := by
    rw [two_mul]
    exact add_mem (mul_mem hπm ha) (add_mem hym hym)
  have := ((mem_iff_ord v).1 hb).resolve_left hb0
  rw [Place.ordDifferential, v.differentialCoeff_unique hD, v.ord_mul hπ0 hb0]
  omega

end SectionsAndComplements.FunctionField₂.RiemannRochCurve
