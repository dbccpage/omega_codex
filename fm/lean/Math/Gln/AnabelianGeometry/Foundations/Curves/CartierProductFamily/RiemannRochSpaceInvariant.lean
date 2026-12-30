import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.PurelyInseparableField
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.FixedField
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.PushforwardDimension
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Part04
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.FunctionsOfEachOrder
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.GaloisLiftRiemannRochSpace

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem galoisConj_nInf (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (N : ℤ) :
    C.gs σ (C.nInf N) = C.nInf N := by
  have hbot : ∀ c ∈ (⊥ : IntermediateField K Ω), σ c = c := by
    intro c hc
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hc
    exact σ.commutes r
  have hinf : C.gp σ C.inf = C.inf :=
    ((JacobianConstruction.ac p K k Ω hp hU C hC).2.2 σ).2.2 ⊥ C.inf hC.2.2.2.2.2.2.2.1 hbot
  show B.HDiv.push (C.lift σ) (N • Finsupp.single C.inf 1) = N • Finsupp.single C.inf 1
  rw [map_zsmul]
  congr 1
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  exact congrArg (fun V => Finsupp.single V (1 : ℤ)) hinf

theorem lift_mem_functionsOver_map {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (L : IntermediateField K Ω) :
    ∀ f ∈ C.FunctionSubfieldOver L, (C.lift σ).σ f ∈ C.FunctionSubfieldOver (L.map σ.toAlgHom) := by
  have hσ := hC.2.2.2.2.2.2.1 σ
  have hle : C.FunctionSubfieldOver L ≤ (C.FunctionSubfieldOver (L.map σ.toAlgHom)).comap (C.lift σ).σ.toRingHom := by
    rw [Cv.FunctionSubfieldOver, Subfield.closure_le]
    rintro x (hx | ⟨a, ha, rfl⟩)
    · show (C.lift σ).σ x ∈ C.FunctionSubfieldOver _
      rw [hσ.2 x hx]
      exact Subfield.subset_closure (Or.inl hx)
    · show (C.lift σ).σ (algebraMap Ω C.F a) ∈ C.FunctionSubfieldOver _
      rw [hσ.1 a]
      exact Subfield.subset_closure (Or.inr ⟨σ a, ⟨a, ha, rfl⟩, rfl⟩)
  intro f hf
  exact hle hf

theorem riemannRochSpace_galois_add_eq (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω)
    {L : IntermediateField K Ω} (hσ : ∀ c ∈ L, σ c = c) {D : C.Dv} (hD : D ∈ RationallySpannedDivisors C L) (N : ℤ) :
    B.LSp (C.gs σ D + C.nInf N) = B.LSp (D + C.nInf N) := by
  have hpush : C.gs σ (D + C.nInf N) = C.gs σ D + C.nInf N := by
    show B.HDiv.push (C.lift σ) (D + C.nInf N) = _
    rw [map_add]
    exact congrArg (C.gs σ D + ·) (galoisConj_nInf hp hU hC σ N)
  have hle : B.LSp (D + C.nInf N) ≤ B.LSp (C.gs σ D + C.nInf N) := by
    rw [hD N]
    refine Submodule.span_le.mpr ?_
    rintro f ⟨hf, hfL⟩
    have := (DivisorPushAutomorphism.mem_riemannRochSpace_iff_mem_push (C.lift σ) _ f).1 hf
    rw [lift_fixes_rational_functions C hC σ L hσ f hfL] at this
    show f ∈ B.LSp (C.gs σ D + C.nInf N)
    rw [← hpush]; exact this
  have hfin := (hC.2.1.1 (C.gs σ D + C.nInf N)).1
  have hdim : Module.finrank Ω (B.LSp (C.gs σ D + C.nInf N)) = Module.finrank Ω (B.LSp (D + C.nInf N)) := by
    rw [← hpush]
    exact DivisorPushAutomorphism.finrank_push (C.lift σ) σ.toRingEquiv (hC.2.2.2.2.2.2.1 σ).1 _
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim.symm).symm

end PadicSections.G.GaloisLiftRiemannRochSpace
