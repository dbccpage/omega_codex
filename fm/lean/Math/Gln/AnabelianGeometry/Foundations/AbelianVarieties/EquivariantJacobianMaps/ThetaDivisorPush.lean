import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.MorphismUniqueness

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section P

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem vl_push_eq_vl_symm {C : Cv k Ω} (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (f : C.F) :
    C.vl (B.HPlace.push (ka γ) V) f = C.vl V (γ.symm f) := by
  have e : ∀ a : Ω, (B.HPlace.push (ka γ) V).1.valuation (f - algebraMap Ω C.F a) < 1 ↔
      V.1.valuation (γ.symm f - algebraMap Ω C.F a) < 1 := by
    intro a
    have h2 : (ka γ).σ.symm (f - algebraMap Ω C.F a) = γ.symm f - algebraMap Ω C.F a := by
      show γ.symm (f - algebraMap Ω C.F a) = _
      rw [map_sub, AlgEquiv.commutes]
    have := B.HPlace.push_lt_iff (ka γ) V (f - algebraMap Ω C.F a) 1
    simp only [map_one, h2] at this
    exact this
  have ep : (fun a : Ω => (B.HPlace.push (ka γ) V).1.valuation (f - algebraMap Ω C.F a) < 1) =
      (fun a : Ω => V.1.valuation (γ.symm f - algebraMap Ω C.F a) < 1) := funext fun a => propext (e a)
  unfold Cv.vl
  simp only [ep]

theorem mem_place_push_iff {C : Cv k Ω} (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (f : C.F) :
    f ∈ (B.HPlace.push (ka γ) V).1 ↔ γ.symm f ∈ V.1 := by
  show f ∈ V.1.comap _ ↔ _
  rw [ValuationSubring.mem_comap]
  rfl

theorem pointField_place_push_le {C : Cv k Ω} (γ : C.F ≃ₐ[Ω] C.F) (hγ : γ ∈ RationalAutomorphisms k C) (V : C.CurvePlace₂) :
    C.ptF (k0 k k Ω) (B.HPlace.push (ka γ) V) ≤ C.ptF (k0 k k Ω) V := by
  unfold Cv.ptF
  rw [IntermediateField.adjoin_le_iff]
  rintro a (ha | ⟨f, hf, hfV, rfl⟩)
  · exact IntermediateField.subset_adjoin _ _ (Or.inl ha)
  · apply IntermediateField.subset_adjoin
    refine Or.inr ⟨γ.symm f, ?_, (mem_place_push_iff γ V f).mp hfV, vl_push_eq_vl_symm γ V f⟩
    have := (hγ (γ.symm f)).mpr
    simpa using (hγ (γ.symm f)).mpr (by simpa using hf)

theorem mor_comp_place_push (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω}
    (hC : C.IsCurveModel) (γ : C.F ≃ₐ[Ω] C.F) (hγ : γ ∈ RationalAutomorphisms k C) {T : ThetaVarietyData k Ω} {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hM : Mor k C T π) : Mor k C T (fun V => π (B.HPlace.push (ka γ) V)) := by
  obtain ⟨Δ⟩ := hDe p k k Ω hp hU C hC
  have A := hAu0 p k k Ω hp hU C hC Δ γ hγ
  intro V y hy
  obtain ⟨h1, h2, h3⟩ := hM (B.HPlace.push (ka γ) V) y hy
  refine ⟨h1.trans (pointField_place_push_le γ hγ V), fun σ hσ => ?_, fun s u rd rp hs hR => ?_⟩
  · show π (B.HPlace.push (ka γ) (C.gp σ V)) = _
    rw [← A.2.2.2.2.2.2.2.1 σ hσ V]
    exact h2 σ hσ
  · show π (B.HPlace.push (ka γ) (rp V)) = _
    rw [← A.2.2.2.2.2.2.2.2 s u rd rp hs hR V]
    exact h3 s u rd rp hs hR

theorem valuation_eq_of_isUnif₁₁ {C : Cv k Ω} {W : C.CurvePlace₂} {t u : C.F} (ht : B.IsUnif W t) (hu : B.IsUnif W u) :
    W.1.valuation t = W.1.valuation u :=
  le_antisymm (hu.2 t ht.1) (ht.2 u hu.1)

theorem kc_comp_push (hKth : Kth) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω}
    (hC : C.IsCurveModel) (γ : C.F ≃ₐ[Ω] C.F) {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hM : Mor k C T π) (a : T.M) (D : C.Dv) (hK : HasThetaPullbackDatum C T π a D) :
    HasThetaPullbackDatum C T (fun V => π (B.HPlace.push (ka γ) V)) a (B.HDiv.push (ka γ).inv D) := by
  refine hKth p k k Ω hp hU C hC h T hT π hM C γ.symm.toAlgHom hC
    (RingHom.Finite.of_surjective _ γ.symm.surjective) a D _ _ hK ?_ ?_
  · intro W V t u hWV ht hu
    have hV : V = B.HPlace.push (ka γ) W := by
      apply Subtype.ext; rw [← hWV]; rfl
    subst hV
    have ht' := B.IsUnif.of_push (ka γ) W ht
    have e1 : (B.HDiv.push (ka γ).inv D) W = D (B.HPlace.push (ka γ) W) := by
      conv_lhs => rw [← B.HPlace.inv_push (ka γ) W]
      exact B.HDiv.push_apply _ D _
    rw [e1]
    congr 1
    exact valuation_eq_of_isUnif₁₁ ht' hu
  · intro W V hWV
    have hV : V = B.HPlace.push (ka γ) W := by
      apply Subtype.ext; rw [← hWV]; rfl
    rw [hV]

end P

end PadicSections.G.Mv
