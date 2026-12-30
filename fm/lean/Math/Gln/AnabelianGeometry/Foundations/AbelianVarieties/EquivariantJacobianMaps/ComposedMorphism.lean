import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.ThetaDivisorPush
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.InducedJacobianMap

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section Q

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem fl_le_of_sub_mem_lattice {p h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) (y z : T.M) (hz : y - z ∈ T.Λ) :
    T.fl y ≤ T.fl z := by
  have h1 : T.fl ((y - z) - (-z)) ≤ T.fl (y - z) ⊔ T.fl (-z) := hT.o5d _ _
  have h2 : T.fl (0 - z) ≤ T.fl 0 ⊔ T.fl z := hT.o5d _ _
  rw [sub_neg_eq_add, sub_add_cancel, hT.o5c _ hz, bot_sup_eq] at h1
  rw [zero_sub, hT.o5c 0 T.Λ.zero_mem, bot_sup_eq] at h2
  exact h1.trans h2

theorem place_push_push_inv₂ {C : Cv k Ω} (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) :
    B.HPlace.push (ka γ) (B.HPlace.push (ka γ⁻¹) V) = V := by
  apply Subtype.ext
  ext x
  simp [B.HPlace.push, ka, ValuationSubring.mem_comap, AlgEquiv.aut_inv]

theorem gM_inv {C : Cv k Ω} {T : ThetaVarietyData k Ω} (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (γ : C.F ≃ₐ[Ω] C.F)
    (X : T.M) : DegreeZeroDivisorPushHom i (ka γ) (DegreeZeroDivisorPushHom i (ka γ⁻¹) X) = X := by
  apply i.injective; apply Subtype.ext
  rw [degreeZeroDivisorPushHom_spec, degreeZeroDivisorPushHom_spec]
  have h : B.HPlace.push (ka γ) ∘ B.HPlace.push (ka γ⁻¹) = id := funext fun V => place_push_push_inv₂ γ V
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, h,
    Finsupp.mapDomain_id]

theorem mor_jacobianPushHom_comp (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C C' : Cv k Ω}
    (hC : C.IsCurveModel) {T : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ}
    {i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T Φ d η i) {h : ℕ} (hT : T.IsThetaVariety p k h)
    (γ : C.F ≃ₐ[Ω] C.F) (hγ : γ ∈ RationalAutomorphisms k C) (hHom : JacobianPushHom hJ (ka γ) ∈ ZarhinThetaJacobians.Hom k T T)
    {π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C' T π) : Mor k C' T (JacobianPushHom hJ (ka γ) ∘ π) := by
  obtain ⟨Δ⟩ := hDe p k k Ω hp hU C hC
  have A := hAu0 p k k Ω hp hU C hC Δ γ hγ
  intro V y hy
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (π V)
  obtain ⟨f1, f2, f3⟩ := hM V y₀ hy₀.symm
  have hc : JacobianPushHom hJ (ka γ) (ZarhinThetaJacobians.cl T y₀) = ZarhinThetaJacobians.cl T y := by
    show JacobianPushHom hJ (ka γ) (QuotientAddGroup.mk y₀) = _
    rw [hy₀]; exact hy
  obtain ⟨g1, g2⟩ := hHom y₀ y hc
  refine ⟨?_, fun σ hσ => ?_, fun s u rd rp hs hR => ?_⟩
  · have hrel : y - DegreeZeroDivisorPushHom i (ka γ) y₀ ∈ T.Λ := by
      rw [jacobianPushHom_cl] at hc
      have := (QuotientAddGroup.eq_iff_sub_mem).1 hc
      simpa using T.Λ.neg_mem this
    refine (fl_le_of_sub_mem_lattice hT _ _ hrel).trans ?_
    rw [hJ.2.2.2.2.2.2.1, degreeZeroDivisorPushHom_spec]
    have hk : k0 k k Ω ≤ C'.ptF (k0 k k Ω) V := fun c hc' =>
      IntermediateField.subset_adjoin _ _ (Or.inl hc')
    refine (A.2.2.2.2.2.2.1 _ hk).2.2.2 _ (i y₀).2 ?_
    rw [← hJ.2.2.2.2.2.2.1]; exact f1
  · show JacobianPushHom hJ (ka γ) (π (C'.gp σ V)) = _
    rw [f2 σ hσ]; exact g1 σ hσ
  · show JacobianPushHom hJ (ka γ) (π (rp V)) = _
    rw [f3 s u rd rp hs hR]; exact g2 s hs

end Q

end PadicSections.G.Mv
