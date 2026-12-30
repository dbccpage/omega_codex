import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def MapWithGenericValue : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (T₀ : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T₀ Φ d η i →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (P : C.CurvePlace₂) (y : T.M), C.IsGenericPointOver (k0 K k Ω) P → T.fl y ≤ C.ptF (k0 K k Ω) P →
    ∃ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π ∧ π P = ZarhinThetaJacobians.cl T y

def MapInducesJacobianMap : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (T₀ : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T₀ Φ d η i →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π → ∃ u ∈ ZarhinThetaJacobians.Hom k T₀ T,
    ∀ X : T₀.M, u (ZarhinThetaJacobians.cl T₀ X) = (i X : C.Dv).sum fun V n => n • π V

def TrivialSpecialization₂ (Ω : Type) [Field Ω] : Sp Ω where
  w := ⊤
  ρ := (⊤ : ValuationSubring Ω).subtype
  loc := ⟨fun a ha => by
    have h0 : ((a : Ω)) ≠ 0 := ha.ne_zero
    refine ⟨⟨a, ⟨(a : Ω)⁻¹, trivial⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext; simp [mul_inv_cancel₀ h0]
    · apply Subtype.ext; simp [inv_mul_cancel₀ h0]⟩

theorem trivialSpecialization_to_self (Ω : Type) [Field Ω] (a : Ω) : (TrivialSpecialization₂ Ω).SpecializesTo₂ a a := ⟨trivial, rfl⟩

theorem morphism_eq_of_eq_at_genericPoint (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (h0 : C.IsCurveModel) {T : ThetaVarietyData K Ω} {P : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 K k Ω) P)
    {π π' : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) (hπ' : Mor k C T π') (he : π P = π' P) : π = π' := by
  funext V
  obtain ⟨s, hs, hrp⟩ := (hXt p K k Ω hp hU C h0 (k0 K k Ω) P le_rfl hP).1 (TrivialSpecialization₂ Ω) V
    (fun c _ => trivialSpecialization_to_self Ω c)
  have hso : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hs c hc c (trivialSpecialization_to_self Ω c)
  obtain ⟨u, rd, rp, hR⟩ := hJR p K k Ω hp hU C h0 s hso
  have hV := hrp u rd rp hR
  set y := Quotient.out (π P) with hy
  have hy1 : π P = ZarhinThetaJacobians.cl T y := (QuotientAddGroup.out_eq' (π P)).symm
  have hy2 : π' P = ZarhinThetaJacobians.cl T y := he ▸ hy1
  have a1 := (hπ P y hy1).2.2 s u rd rp hso hR
  have a2 := (hπ' P y hy2).2.2 s u rd rp hso hR
  rw [hV] at a1 a2
  rw [a1, a2]

theorem morphism_construction_of_genericValue (hE : MapWithGenericValue) (hH : MapInducesJacobianMap) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) : AlgebraicBaseChangeAuxiliaryB := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C h0 T₀ Φ d η i hJ h T hT
  refine ⟨fun P y hP hy => ?_, hH p K k Ω hp hU C h0 T₀ Φ d η i hJ h T hT⟩
  obtain ⟨π, hπ, hπP⟩ := hE p K k Ω hp hU C h0 T₀ Φ d η i hJ h T hT P y hP hy
  exact ⟨π, ⟨hπ, hπP⟩, fun π' ⟨hπ', hπ'P⟩ =>
    morphism_eq_of_eq_at_genericPoint hXt hJR hp hU h0 hP hπ' hπ (hπ'P.trans hπP.symm)⟩

end PadicSections.G.Mv
