import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPointPairs.GaloisSwap

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace FixedFieldOfPoint

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem fixed_iff (τ : Ω ≃ₐ[k] Ω) (x : Ω) :
    x ∈ IntermediateField.fixedField (Subgroup.zpowers τ) ↔ τ x = x := by
  rw [IntermediateField.mem_fixedField_iff]
  constructor
  · intro h; exact h τ (Subgroup.mem_zpowers τ)
  · intro h g hg
    have hle : Subgroup.zpowers τ ≤ MulAction.stabilizer (Ω ≃ₐ[k] Ω) x :=
      Subgroup.zpowers_le.2 (by rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h)
    have := hle hg
    rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this

theorem k0_le {C : Cv k Ω} (V : C.CurvePlace₂) : k0 k k Ω ≤ C.ptF (k0 k k Ω) V :=
  fun a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha)

theorem fix_P (hCf : CurveWithFormSecondClause) (hGn : PlaceDivisorTowerClause) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω}
    (hC : C.IsCurveModel) {P : C.CurvePlace₂} (hPin : ∀ f ∈ C.FunctionSubfieldOver (k0 k k Ω), f ∈ P.1) (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ a ∈ C.ptF (k0 k k Ω) P, τ a = a) : C.gp τ P = P := by
  have hτk : ∀ a ∈ k0 k k Ω, τ a = a := fun a ha => hτ a (k0_le P ha)
  apply (hGn p k k Ω hp hU C hC).2.1
  intro f hf0 hfP
  have hfL : f ∈ C.FunctionSubfieldOver (k0 k k Ω) := Subfield.subset_closure (Or.inl hf0)
  refine ⟨mem_galoisPlace_of_rational hC τ hτk hfL hfP, ?_⟩
  have hfix := lift_fixes_base_functions hC τ hτk f hfL
  have := PlaceValueProductConjugate.vl_gp_lift_eq hC τ P (FunctionFieldAutomorphism.res hCf hGn hp hU hC P hfP)
  rw [hfix] at this
  rw [this]
  exact hτ _ (placeValue_mem_ptF C _ P f hfL hfP)

theorem fix_A' (hCf : CurveWithFormSecondClause) (hGn : PlaceDivisorTowerClause) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω}
    (hC : C.IsCurveModel) {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π)
    (hI : I1 k C T π) {N : ℕ} (hN : N ≠ 0) {c : ZarhinThetaJacobians.ThetaQuotientGroup T} (hc : ∀ V, ∃ V', N • (π V + π V') = c)
    {P V' : C.CurvePlace₂} (hPin : ∀ f ∈ C.FunctionSubfieldOver (k0 k k Ω), f ∈ P.1) (hV' : C.IsGenericPointOver (k0 k k Ω) V')
    (hPV : N • (π P + π V') = c) (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ a ∈ C.ptF (k0 k k Ω) P, τ a = a) :
    ∀ a ∈ C.ptF (k0 k k Ω) V', τ a = a := by
  have hτk : ∀ a ∈ k0 k k Ω, τ a = a := fun a ha => hτ a (k0_le P ha)
  have hP := fix_P hCf hGn hp hU hC hPin τ hτ
  have h1 := GenericPairSwap.pair_map hT hπ hI hN hc τ hτk hPV
  rw [hP] at h1
  obtain ⟨hI1, -⟩ := hI (N : ℤ) (by exact_mod_cast hN)
  have hV : C.gp τ V' = V' := by
    apply hI1 V' _ hV'
    rw [natCast_zsmul, natCast_zsmul]
    have e1 : N • π V' = c - N • π P := by rw [← hPV, smul_add]; abel
    have e2 : N • π (C.gp τ V') = c - N • π P := by rw [← h1, smul_add]; abel
    rw [e1, e2]
  intro a ha
  have hle : C.ptF (k0 k k Ω) V' ≤ IntermediateField.fixedField (Subgroup.zpowers τ) := by
    unfold Cv.ptF
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, hfV, rfl⟩)
    · exact (fixed_iff τ x).2 (hτk x hx)
    · apply (fixed_iff τ _).2
      have hfix := lift_fixes_base_functions hC τ hτk f hf
      have := PlaceValueProductConjugate.vl_gp_lift_eq hC τ V' (FunctionFieldAutomorphism.res hCf hGn hp hU hC V' hfV)
      rw [hfix, hV] at this
      exact this.symm
  exact (fixed_iff τ a).1 (hle ha)

end FixedFieldOfPoint

end PadicSections.G.Mv
