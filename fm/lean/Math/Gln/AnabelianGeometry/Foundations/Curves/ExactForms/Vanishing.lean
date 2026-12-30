import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part06

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def NoExactFormGenericClass : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i → T.IsThetaVariety p k C.g →
    ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
    ∀ f : C.F, Δ.dr f ∈ Δ.FormsWithBoundedPoles (p • (i a : C.Dv)) → Δ.dr f = 0

theorem raynaudTheta_glue (hCa0 : CartierOperatorStatement) (hEx : NoExactFormGenericClass) : NoExactFormProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC Δ T Φ d η i hJd hOK a hGen
  obtain ⟨-, ⟨hadd, -, -⟩, hker, -⟩ := hCa0 p K k Ω hp hUm C hC Δ
  intro h hh h' hh' he
  have hs : h - h' ∈ Δ.FormsWithBoundedPoles (p • (i a : C.Dv)) := Submodule.sub_mem _ hh hh'
  have h0 : Δ.CartierOperator p (h - h') = 0 := by
    have := hadd (h - h') h'
    rw [sub_add_cancel, he] at this
    have := congrArg (· - Δ.CartierOperator p h') this
    simpa using this.symm
  obtain ⟨f, hf⟩ := (hker _).mp h0
  have := hEx p K k Ω hp hUm C hC Δ T Φ d η i hJd hOK a hGen f (hf ▸ hs)
  rw [← sub_eq_zero, hf, this]

end PadicSections.G
