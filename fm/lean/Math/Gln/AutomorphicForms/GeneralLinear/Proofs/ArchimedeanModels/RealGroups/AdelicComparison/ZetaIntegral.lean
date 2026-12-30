import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.ProductExtensionByZero
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal NNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicComparisonZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.GeneralLinearHaarMeasure₂ (nu)
open GeneralLinearForms.Proofs₂.AdelicIteratedConvolution (EnumeratedPlaceProduct placeProjection_enumeratedPlaceProduct eq_of_placeProjection_eq cont_Th EnumeratedPlaceEquiv)
open GeneralLinearForms.Proofs₂.AdelicGroupComponents (cont_map)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def sg (ι : Type) [Fintype ι] : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm

def PlaceDecompositionEquiv (A : UniformInfinitePlaces k 𝕜 ι) : GL (Fin n) (EE k) ≃* (ι → GL (Fin n) 𝕜) where
  toFun x i := A.gI i x
  invFun o := EnumeratedPlaceProduct A (sg ι) fun a => o (sg ι a)
  left_inv x := eq_of_placeProjection_eq A fun i => by
    obtain ⟨a, rfl⟩ := (sg ι).surjective i
    exact placeProjection_enumeratedPlaceProduct A (sg ι) _ a
  right_inv o := funext fun i => by
    obtain ⟨a, rfl⟩ := (sg ι).surjective i
    exact placeProjection_enumeratedPlaceProduct A (sg ι) _ a
  map_mul' x y := funext fun i => map_mul _ x y

theorem continuous_placeDecompositionEquiv (A : UniformInfinitePlaces k 𝕜 ι) : Continuous (PlaceDecompositionEquiv (n := n) A) :=
  continuous_pi fun i => cont_map _ ((continuous_apply i).comp A.cont)

theorem cont_Qs' (A : UniformInfinitePlaces k 𝕜 ι) : Continuous (PlaceDecompositionEquiv (n := n) A).symm := by
  have h : Continuous (EnumeratedPlaceProduct (n := n) A (sg ι)) := cont_Th A (sg ι)
  exact h.comp (continuous_pi fun a => continuous_apply (sg ι a))

theorem setOf_near_finitePart_eq (C : AdelicAnalysis.AdelicGLComponentProperties k n) (M : (Ad k)ˣ) : {y : G k n | Near Set.univ 0 M ((jE (glInfiniteComponent y))⁻¹ * y)} = LocalZetaFunction.AdelicPrincipalCongruenceSet n M := by
  ext y
  have h1 : glInfiniteComponent ((jE (glInfiniteComponent y))⁻¹ * y) = 1 := by rw [map_mul, map_inv, (C.jE _).1, inv_mul_cancel]
  have h2 : ∀ v, gv v ((jE (glInfiniteComponent y))⁻¹ * y) = gv v y := fun v => by rw [map_mul, map_inv, (C.jE _).2 v, inv_one, one_mul]
  constructor
  · rintro ⟨-, -, h⟩ u
    have := h u
    rw [h2] at this
    exact this
  · intro h
    refine ⟨by rw [h1]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
    rw [h2]
    exact h v

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ArchimedeanWhittakerIntegrals.St_hg → HaarMeasureProjectsToInfinity → KernelProductAsIntegralAtInfinity → HaarIntegralOfPartsAtInfinity := by
  intro _ hc hg hA _ k _ _ _ 𝕜 _ _ _ μ ι _ A n M hμ
  obtain ⟨ν, hν, -, -, hI⟩ := hg 𝕜 μ hμ n
  have hn := nu_eq μ ν hI
  obtain ⟨lam, hlam, hmap⟩ := hA k n M
  rw [setOf_near_finitePart_eq (hc k n) M] at hmap
  have hL : (lam.map (PlaceDecompositionEquiv (n := n) A)).IsHaarMeasure := MulEquiv.isHaarMeasure_map lam (PlaceDecompositionEquiv A) (continuous_placeDecompositionEquiv A) (cont_Qs' A)
  have hsf : SigmaFinite ν := inferInstance
  have hPH : (Measure.pi fun _ : ι => ν).IsHaarMeasure := Measure.pi.isHaarMeasure _
  have hpi := Measure.isMulLeftInvariant_eq_smul (lam.map (PlaceDecompositionEquiv (n := n) A)) (Measure.pi fun _ : ι => ν)
  have hpos := Measure.haarScalarFactor_pos_of_isHaarMeasure (lam.map (PlaceDecompositionEquiv (n := n) A)) (Measure.pi fun _ : ι => ν)
  set c := Measure.haarScalarFactor (lam.map (PlaceDecompositionEquiv (n := n) A)) (Measure.pi fun _ : ι => ν) with hcdef
  refine ⟨c, hpos, fun F hF => ?_⟩
  have cg : Continuous (glInfiniteComponent : G k n → GL (Fin n) (EE k)) := (hc k n).cont.1
  have m1 : AEStronglyMeasurable (F ∘ PlaceDecompositionEquiv A) (((Measure.haar : Measure (G k n)).restrict (LocalZetaFunction.AdelicPrincipalCongruenceSet n M)).map glInfiniteComponent) := (hF.comp (continuous_placeDecompositionEquiv A)).aestronglyMeasurable
  have m2 : AEStronglyMeasurable F (lam.map (PlaceDecompositionEquiv (n := n) A)) := hF.aestronglyMeasurable
  have hP := prod_int (ι := ι) (n := n) μ F
  rw [← hn] at hP
  constructor
  · refine Iff.trans ?_ hP.1
    show Integrable ((F ∘ PlaceDecompositionEquiv A) ∘ glInfiniteComponent) ((Measure.haar : Measure (G k n)).restrict (LocalZetaFunction.AdelicPrincipalCongruenceSet n M)) ↔ _
    rw [← integrable_map_measure m1 cg.aemeasurable, hmap, ← integrable_map_measure m2 (continuous_placeDecompositionEquiv A).aemeasurable, hpi]
    exact integrable_smul_measure (c := (c : ℝ≥0∞)) (by exact_mod_cast hpos.ne') ENNReal.coe_ne_top
  · refine Eq.trans ?_ (congrArg (fun z : ℂ => ((c : ℝ) : ℂ) * z) hP.2)
    show ∫ y, (F ∘ PlaceDecompositionEquiv A) (glInfiniteComponent y) ∂((Measure.haar : Measure (G k n)).restrict (LocalZetaFunction.AdelicPrincipalCongruenceSet n M)) = _
    rw [← integral_map cg.aemeasurable m1, hmap]
    show ∫ x, F (PlaceDecompositionEquiv A x) ∂lam = _
    rw [← integral_map (continuous_placeDecompositionEquiv A).aemeasurable m2, hpi, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

end GeneralLinearForms.Proofs₂.AdelicComparisonZetaIntegral
