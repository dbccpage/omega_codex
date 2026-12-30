import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismConstruction.GenericPointValue

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def HomMor1 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (T₀ : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T₀ Φ d η i →
  ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' → ∀ u ∈ ZarhinThetaJacobians.Hom k T T',
  ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π → ∀ P : C.CurvePlace₂, C.IsGenericPointOver (k0 K k Ω) P →
    (∀ y : T'.M, u (π P) = ZarhinThetaJacobians.cl T' y → T'.fl y ≤ C.ptF (k0 K k Ω) P) → Mor k C T' (u ∘ π)

private def sp2 (Ω : Type) [Field Ω] : Sp Ω where
  w := ⊤
  ρ := (⊤ : ValuationSubring Ω).toSubring.subtype
  loc := by
    refine ⟨fun a ha => ?_⟩
    have ha0 : (a : Ω) ≠ 0 := ha.ne_zero
    refine ⟨⟨a, ⟨(a : Ω)⁻¹, ValuationSubring.mem_top _⟩, ?_, ?_⟩, rfl⟩
    · exact Subtype.ext (mul_inv_cancel₀ ha0)
    · exact Subtype.ext (inv_mul_cancel₀ ha0)

theorem homMor1_of (hMkE : MapWithGenericValue) (hXt : ThetaVarieties.PlaceDivisorEleventhStatement) (hJR : ThetaVarieties.CurveWithFormFifthStatement) : HomMor1 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T₀ Φ d η i hJd h h' T T' hT hT' u hu π hπ P hP hfl
  simp only [ZarhinThetaJacobians.Hom, Set.mem_ofPred_eq] at hu
  obtain ⟨xP, hxP⟩ := QuotientAddGroup.mk_surjective (π P)
  have hxP' : π P = ZarhinThetaJacobians.cl T xP := hxP.symm
  obtain ⟨yP, hyP⟩ := QuotientAddGroup.mk_surjective (u (π P))
  have hyP' : u (π P) = ZarhinThetaJacobians.cl T' yP := hyP.symm
  obtain ⟨π', hπ'm, hπ'P⟩ := hMkE p K k Ω hp hU C hC T₀ Φ d η i hJd h' T' hT' P yP hP (hfl yP hyP')
  have hH := hu xP yP (by rw [← hxP']; exact hyP')
  have hs₀ : (sp2 Ω).IsSpecializationOver (k0 K k Ω) := fun c _ => ⟨ValuationSubring.mem_top _, rfl⟩
  have heq : ∀ V, π' V = u (π V) := by
    intro V
    obtain ⟨s, hsext, hsrp⟩ :=
      (hXt p K k Ω hp hU C hC (k0 K k Ω) P le_rfl hP).1 (sp2 Ω) V hs₀
    have hs : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsext c hc c (hs₀ c hc)
    obtain ⟨ur, rd, rp, hRj⟩ := hJR p K k Ω hp hU C hC s hs
    have hV : rp P = V := hsrp ur rd rp hRj
    rw [← hV, (hπ'm P yP hπ'P).2.2 s ur rd rp hs hRj, (hπ P xP hxP').2.2 s ur rd rp hs hRj]
    exact (hH.2 s hs).symm
  have e : (u ∘ π) = π' := funext fun V => (heq V).symm
  rw [e]; exact hπ'm

end PadicSections.G.Mv
