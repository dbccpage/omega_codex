import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.GenericPointData
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.Algebraicity
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem transcendental_coe_intermediateField₂ {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (E : IntermediateField k Ω)
    (x : E) (hx : Transcendental k x) : Transcendental k (x : Ω) :=
  (transcendental_algebraMap_iff (algebraMap E Ω).injective).2 hx

theorem exists_orbitData (hGv : GenericValuesStatement) (hJG : ZarhinThetaJacobians.JacobianPointsPassToProducts) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModelWithThetaCharacteristic) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k C.g) (Φ : C.Frm) (d : C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F))
    (hJd' : C.IsJacobianData (k0 K k Ω) T Φ d η i) :
    ∃ P τ z E₁, GenericPointData.GenericPointJacobianSetup K k Ω C T Φ d η i P τ z E₁ := by
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨P, hP⟩ := (hGv p K k Ω hp hU C hC.1 (k0 K k Ω)).1 (c0_of p K k Ω hp hU).1.2
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hC.1.1).2.2.2.2.2.1
  have hmem : C.pnt P - C.pnt C.inf ∈ B.DegreeZeroDivisors Ω C.F := by
    show B.degHom Ω C.F (C.pnt P - C.pnt C.inf) = 0
    rw [map_sub]
    show B.HDiv.deg (C.pnt P) - B.HDiv.deg (C.pnt C.inf) = 0
    unfold Cv.pnt B.HDiv.deg
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), hdeg1, hdeg1]
    simp
  set z : T.M := i.symm ⟨_, hmem⟩ with hz
  have hiz : (i z : C.Dv) = C.pnt P - C.pnt C.inf := by rw [hz, AddEquiv.apply_symm_apply]
  have hGc := hJG.1 p K k Ω hp hU C.g T hT C Φ d η i hC hJd' P hP z hiz
  obtain ⟨hGc1, -⟩ := hGc
  obtain ⟨hE₁, hzE₁, -⟩ := hGc1 0
  simp only [Matrix.cons_val_zero] at hE₁ hzE₁
  set E₁ := IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) with hE₁d
  clear_value E₁
  subst hE₁d
  obtain ⟨x, hx, -⟩ := hE₁.2.1
  have hτ : Transcendental k (x : Ω) := transcendental_coe_intermediateField₂ _ x hx
  refine ⟨P, (x : Ω), z, _, hJd', hP, hiz, rfl, hτ, hE₁, x.2,
    fun a ha => hzE₁ ha, fun a ha => ?_⟩
  exact AlgebraicOfIntegral.alg_of_mem _ hE₁ x.2 hτ (hzE₁ ha)

end PadicSections.G.Mv
