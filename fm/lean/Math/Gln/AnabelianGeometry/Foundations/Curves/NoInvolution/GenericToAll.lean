import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.ConstantFixed
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.ConstantMorphism
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismConstruction.GenericPointValue
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.ThetaDivisorPush
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace GenericToAll

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem c_rep (hC0 : C0) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} {T : ThetaVarietyData k Ω}
    (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) (hI : I1 k C T π) {N : ℕ}
    (hN : N ≠ 0) {c : ZarhinThetaJacobians.ThetaQuotientGroup T} (hc : ∀ V, ∃ V', N • (π V + π V') = c) :
    ∃ y₀ : T.M, ZarhinThetaJacobians.cl T y₀ = c ∧ T.IsFixedOverSubfield (k0 k k Ω) y₀ ∧ T.fl y₀ ≤ k0 k k Ω := by
  have hC := hC0 p k k Ω hp hU
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective c
  have hfl : T.fl y ≤ k0 k k Ω := by
    intro a ha
    apply (hC.2.1 (k0 k k Ω) hC.1).2 a
    intro σ hσ
    have h1 := ConstantFixed.c_fix hT hπ hI hN hc σ hσ y hy
    have h2 : σ • y - y ∈ T.Λ := by
      apply (QuotientAddGroup.eq_iff_sub_mem).1
      change ZarhinThetaJacobians.cl T (σ • y) = ZarhinThetaJacobians.cl T y
      rw [h1]; exact hy.symm
    exact hT.o5f y σ h2 a ha
  obtain ⟨l, hl, hFx⟩ := hT.o6b (k0 k k Ω) hC.1 y hfl
  refine ⟨y + l, ?_, hFx, ?_⟩
  · rw [← hy]
    refine (QuotientAddGroup.eq (s := T.Λ)).mpr ?_
    have e : -(y + l) + y = -l := by abel
    rw [e]; exact T.Λ.neg_mem hl
  · have e : y + l = y - (-l) := by abel
    rw [e]
    refine (hT.o5d y (-l)).trans ?_
    rw [hT.o5c _ (T.Λ.neg_mem hl), sup_bot_eq]
    exact hfl

theorem ext_all (hC0 : C0) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) {p h : ℕ} (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel) {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) (hI : I1 k C T π) {N : ℕ} (hN : N ≠ 0) {c : ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hc : ∀ V, ∃ V', N • (π V + π V') = c) {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) {P : C.CurvePlace₂}
    (hP : C.IsGenericPointOver (k0 k k Ω) P) (hPc : N • (π P + π (B.HPlace.push (ka γ) P)) = c) :
    ∀ V, N • (π V + π (B.HPlace.push (ka γ) V)) = c := by
  obtain ⟨y₀, hy₀, hFx, hfl⟩ := c_rep hC0 hp hU hT hπ hI hN hc
  have hCl : IsAlgClosedFiniteTrdeg (k0 k k Ω) := (hC0 p k k Ω hp hU).1
  have hψ := mor_comp_place_push hAu0 hDe hp hU hC γ hγ hπ
  have hs := MorphismAddition.mor_add hT hπ hψ
  have hρ := IntegerMultipleMorphism.morphism_zsmul hT (N : ℤ) hs
  have hcst := mor_const₂ hT hCl C y₀ hFx hfl
  have he : (fun V => (N : ℤ) • (π + fun V => π (B.HPlace.push (ka γ) V)) V) P =
      (fun _ => ZarhinThetaJacobians.cl T y₀) P := by
    simp only [Pi.add_apply]
    rw [natCast_zsmul, hPc, hy₀]
  have := morphism_eq_of_eq_at_genericPoint hXt hJR hp hU hC hP hρ hcst he
  intro V
  have h2 := congrFun this V
  simp only [Pi.add_apply] at h2
  rw [natCast_zsmul] at h2
  rw [h2, hy₀]

end GenericToAll

end PadicSections.G.Mv
