import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.DualFamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.EvaluationMap

noncomputable section

open Classical

namespace PadicSections.G.Mv.DualDifferentialBasis

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice PadicSections.G.Mv.DifferentialKernelMembership
  PadicSections.G.Mv.DifferentialEvaluationMap

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {C : Cv K Ω}

theorem bij (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) (hΩ : IsAlgClosed Ω) (Δ : CoordinateDerivation₂ C)
    {E : Fin C.g → C.CurvePlace₂} (hE : Function.Injective E) {v : C.F} (hvu : ∀ i, IsUnif (E i) v)
    (hK0 : C.ℓ (Δ.K₀ - ∑ i, C.pnt (E i)) = 0) :
    Function.Bijective (ev hC.1 hΩ Δ E v hvu) := by
  have hFD : FiniteDimensional Ω (Δ.FormsWithBoundedPoles 0) := (hC.2.1.1 (Δ.K₀ + 0)).1
  have hFD0 : FiniteDimensional Ω (LSp (Δ.K₀ - ∑ i, C.pnt (E i))) :=
    (hC.2.1.1 (Δ.K₀ - ∑ i, C.pnt (E i))).1
  have hinj : Function.Injective (ev hC.1 hΩ Δ E v hvu) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hm := ker_mem hC.1 hΩ Δ hE hvu x.2 (fun j => by
      have := congrFun hx j
      rwa [ev_apply] at this)
    have h0 : LSp (Δ.K₀ - ∑ i, C.pnt (E i)) = ⊥ := Submodule.finrank_eq_zero.1 hK0
    rw [h0, Submodule.mem_bot] at hm
    exact Subtype.ext hm
  have hrk : Module.finrank Ω (Δ.FormsWithBoundedPoles 0) = Module.finrank Ω (Fin C.g → Ω) := by
    rw [Module.finrank_fin_fun, ← ell_K hU hC Δ]
    have e : Δ.FormsWithBoundedPoles 0 = LSp Δ.K₀ := by
      show LSp (Δ.K₀ + 0) = _
      rw [add_zero]
    unfold Cv.ℓ
    rw [e]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk).1 hinj⟩

end

theorem span_top {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    (L0 : IntermediateField K Ω) (hO : C.IsSpannedOverSubfield L0 (Δ.FormsWithBoundedPoles 0)) :
    Submodule.span Ω {x : Δ.FormsWithBoundedPoles 0 | (x : C.F) ∈ C.FunctionSubfieldOver L0} = ⊤ := by
  apply Submodule.map_injective_of_injective (Δ.FormsWithBoundedPoles 0).injective_subtype
  rw [Submodule.map_span, Submodule.map_subtype_top]
  have e : (Δ.FormsWithBoundedPoles 0).subtype '' {x : Δ.FormsWithBoundedPoles 0 | (x : C.F) ∈ C.FunctionSubfieldOver L0} = ↑(Δ.FormsWithBoundedPoles 0) ∩ ↑(C.FunctionSubfieldOver L0) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨y, h1⟩, h2, rfl⟩
  rw [e]; exact hO.symm

theorem dual_of (hAv : PlaceDivisorSixthStatement) (hRa : PlaceDivisorFifthStatement) (hDe2 : DerivationStatementTwo) : DualDifferentialsAtPoints := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJac C hC' hNH S hΔ hπ hOK hOn hFind
  have hC : C.IsCurveModel := hOK.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  set Δ := S.Δ₁ with hΔdef
  set L0 := k0 K k Ω with hL0
  obtain ⟨E, v, hE, hEp, hE1, hK0, hvF, hvD, hvu⟩ := pts hp hU hC Δ hAv hRa
  have hD2 := hDe2 p K k Ω hp hU C hC Δ
  obtain ⟨hGl, hdrF⟩ := hD2.2.2.2 L0
  have hO : C.IsSpannedOverSubfield L0 (Δ.FormsWithBoundedPoles 0) := by
    have h0 := hGl 0
    have e : Δ.K₀ + C.nInf 0 = Δ.K₀ + 0 := by
      unfold Cv.nInf; rw [zero_smul]
    rw [e] at h0; exact h0
  have hdv : Δ.dr v ∈ C.FunctionSubfieldOver L0 := hdrF v hvF
  obtain ⟨α, hαP, hαe, hαs⟩ := PadicSections.G.Mv.DualBasisDescent.desc L0.toSubfield
    {x : Δ.FormsWithBoundedPoles 0 | (x : C.F) ∈ C.FunctionSubfieldOver L0} (C.FunctionSubfieldOver L0).zero_mem
    (fun x hx y hy => (C.FunctionSubfieldOver L0).add_mem hx hy)
    (fun a ha x hx => by
      show ((a • x : Δ.FormsWithBoundedPoles 0) : C.F) ∈ C.FunctionSubfieldOver L0
      rw [Submodule.coe_smul, Algebra.smul_def]
      exact (C.FunctionSubfieldOver L0).mul_mem (algebraMap_mem_functionsOver₂ L0 ha) hx)
    (span_top Δ L0 hO) (ev hC.1 hΩ Δ E v hvu) (bij hU hC hΩ Δ hE hvu hK0)
    (fun x hx j => by
      rw [ev_apply]
      exact PadicSections.G.Mv.PlaceValueBasics.vl_mem_of_pt_of_mem_FL (hEp j).1 ((C.FunctionSubfieldOver L0).div_mem hx hdv)
        (div_mem Δ (hvu j) x.2))
  refine ⟨C.g, E, v, fun i => (α i : C.F), hE, hEp, rfl, hE1, hvF, hvD, hvu,
    fun i => ⟨(α i).2, hαP i⟩, fun i j => ?_, fun f hfO hfL => ?_⟩
  · have := hαe i j; rwa [ev_apply] at this
  · refine ⟨fun i => ev hC.1 hΩ Δ E v hvu ⟨f, hfO⟩ i, fun i => ?_, ?_⟩
    · show C.vl (E i) (f / Δ.dr v) ∈ L0
      exact PadicSections.G.Mv.PlaceValueBasics.vl_mem_of_pt_of_mem_FL (hEp i).1 ((C.FunctionSubfieldOver L0).div_mem hfL hdv)
        (div_mem Δ (hvu i) hfO)
    · have h1 := congrArg Subtype.val (hαs ⟨f, hfO⟩ hfL)
      rw [Submodule.coe_sum] at h1
      simp only [Submodule.coe_smul, Algebra.smul_def] at h1
      exact h1

end PadicSections.G.Mv.DualDifferentialBasis
