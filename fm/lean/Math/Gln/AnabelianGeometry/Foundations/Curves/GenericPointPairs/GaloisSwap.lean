import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.FunctionFieldAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.GenericCorrespondingPoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismConstruction.Existence
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.InducedJacobianMap.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace GenericPairSwap

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem pair_map {p h : ℕ} {C : Cv k Ω} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hπ : Mor k C T π) (hI : I1 k C T π) {N : ℕ} (hN : N ≠ 0) {c : ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hc : ∀ V, ∃ V', N • (π V + π V') = c) (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ a ∈ k0 k k Ω, σ a = a)
    {X Y : C.CurvePlace₂} (hXY : N • (π X + π Y) = c) : N • (π (C.gp σ X) + π (C.gp σ Y)) = c := by
  obtain ⟨yX, hyX⟩ := QuotientAddGroup.mk_surjective (π X)
  obtain ⟨yY, hyY⟩ := QuotientAddGroup.mk_surjective (π Y)
  rw [(hπ X yX hyX.symm).2.1 σ hσ, (hπ Y yY hyY.symm).2.1 σ hσ]
  have hy : ZarhinThetaJacobians.cl T (N • (yX + yY)) = c := by
    rw [← hXY, ← hyX, ← hyY]; rfl
  have := ConstantFixed.c_fix hT hπ hI hN hc σ hσ _ hy
  rw [← this]
  have es : σ • (N • (yX + yY)) = N • (σ • yX + σ • yY) := by
    rw [← smul_add]; exact map_nsmul (DistribSMul.toAddMonoidHom T.M σ) N (yX + yY)
  rw [es]; rfl

theorem galoisAction_inv_apply₂ (hAc : PlaceDivisorThirdStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel)
    (σ : Ω ≃ₐ[k] Ω) (V : C.CurvePlace₂) : C.gp σ⁻¹ (C.gp σ V) = V := by
  obtain ⟨h1, h2, -⟩ := hAc p k k Ω hp hU C hC
  have hs : ∀ (τ : Ω ≃ₐ[k] Ω) (W : C.CurvePlace₂),
      C.gs τ (Finsupp.single W 1) = Finsupp.single (C.gp τ W) 1 := by
    intro τ W
    simp [Cv.gs, Cv.gp, B.HDiv.push, Finsupp.mapDomain_single]
  have := h2 σ⁻¹ σ (Finsupp.single V 1)
  rw [inv_mul_cancel, h1, hs, hs] at this
  exact (Finsupp.single_left_injective one_ne_zero this).symm

theorem swap {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} {T : ThetaVarietyData k Ω}
    (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) (hI : I1 k C T π) {N : ℕ}
    (hN : N ≠ 0) {c : ZarhinThetaJacobians.ThetaQuotientGroup T} (hc : ∀ V, ∃ V', N • (π V + π V') = c) {P V' : C.CurvePlace₂}
    (hP : C.IsGenericPointOver (k0 k k Ω) P) (hPV : N • (π P + π V') = c) (σ : Ω ≃ₐ[k] Ω)
    (hσ : ∀ a ∈ k0 k k Ω, σ a = a) (hσP : C.gp σ P = V') : C.gp σ V' = P := by
  have h1 := pair_map hT hπ hI hN hc σ hσ hPV
  rw [hσP] at h1
  obtain ⟨hI1, -⟩ := hI (N : ℤ) (by exact_mod_cast hN)
  apply hI1 P _ hP
  rw [natCast_zsmul, natCast_zsmul]
  have e1 : N • π P = c - N • π V' := by rw [← hPV, smul_add]; abel
  have e2 : N • π (C.gp σ V') = c - N • π V' := by rw [← h1, smul_add]; abel
  rw [e1, e2]

end GenericPairSwap

end PadicSections.G.Mv
