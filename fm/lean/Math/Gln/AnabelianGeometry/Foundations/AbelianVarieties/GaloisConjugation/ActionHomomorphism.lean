import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem class_smul_eq_of_class_eq {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) {X Y : T.M}
    (hXY : ZarhinThetaJacobians.cl T X = ZarhinThetaJacobians.cl T Y) : ZarhinThetaJacobians.cl T (σ • X) = ZarhinThetaJacobians.cl T (σ • Y) := by
  rw [QuotientAddGroup.eq] at hXY ⊢
  have := (hT.o4 σ).1 _ hXY
  simpa [smul_add, smul_neg] using this

theorem act_class₂ {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) (X : T.M) :
    act T σ (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T (σ • X) :=
  class_smul_eq_of_class_eq hT σ (Quotient.out_eq _)

theorem act_add₂ {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    (a b : ZarhinThetaJacobians.ThetaQuotientGroup T) : act T σ (a + b) = act T σ a + act T σ b := by
  obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨Y, rfl⟩ := QuotientAddGroup.mk_surjective b
  have e : (QuotientAddGroup.mk X + QuotientAddGroup.mk Y : ZarhinThetaJacobians.ThetaQuotientGroup T) = ZarhinThetaJacobians.cl T (X + Y) := rfl
  rw [e, act_class₂ hT, act_class₂ hT, act_class₂ hT, smul_add]
  rfl

def GaloisActionAddHom {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) :
    ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T :=
  AddMonoidHom.mk' (act T σ) (act_add₂ hT σ)

theorem galoisActionAddHom_apply {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    (a : ZarhinThetaJacobians.ThetaQuotientGroup T) : GaloisActionAddHom hT σ a = act T σ a := rfl

theorem act_act_inv₄ {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    (a : ZarhinThetaJacobians.ThetaQuotientGroup T) : act T σ (act T σ⁻¹ a) = a := by
  obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective a
  have e : (QuotientAddGroup.mk X : ZarhinThetaJacobians.ThetaQuotientGroup T) = ZarhinThetaJacobians.cl T X := rfl
  rw [e, act_class₂ hT, act_class₂ hT, smul_inv_smul]

theorem mem_baseField_of_isAlgebraic {p : ℕ} (hU : IsUniversalDomain p K k Ω) {a : Ω} (ha : IsAlgebraic K a) :
    a ∈ k0 K k Ω := by
  have : IsAlgClosure K k := hU.2.1
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have hak : IsIntegral k a := (ha.tower_top k).isIntegral
  have : FiniteDimensional k (IntermediateField.adjoin k ({a} : Set Ω)) :=
    IntermediateField.adjoin.finiteDimensional hak
  have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin k ({a} : Set Ω))
  have hmem : a ∈ (⊥ : IntermediateField k Ω) :=
    hb ▸ IntermediateField.mem_adjoin_simple_self k a
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hmem
  exact ⟨y, by simpa using hy⟩

theorem isAlgebraic_of_mem_baseField {p : ℕ} (hU : IsUniversalDomain p K k Ω) {a : Ω} (ha : a ∈ k0 K k Ω) :
    IsAlgebraic K a := by
  have : IsAlgClosure K k := hU.2.1
  obtain ⟨y, rfl⟩ := ha
  exact (Algebra.IsAlgebraic.isAlgebraic y).algHom (IsScalarTower.toAlgHom K k Ω)

theorem algEquiv_apply_mem_baseField {p : ℕ} (hU : IsUniversalDomain p K k Ω) (σ : Ω ≃ₐ[K] Ω) {a : Ω} (ha : a ∈ k0 K k Ω) :
    σ a ∈ k0 K k Ω :=
  mem_baseField_of_isAlgebraic hU ((isAlgebraic_of_mem_baseField hU ha).algHom σ.toAlgHom)

end PadicSections.G.Mv
