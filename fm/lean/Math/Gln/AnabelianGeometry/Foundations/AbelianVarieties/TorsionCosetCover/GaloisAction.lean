import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionCosetCover.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section Act

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem galois_act_add (hA : BoA) {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    (a b : ZarhinThetaJacobians.ThetaQuotientGroup T) : act T σ (a + b) = act T σ a + act T σ b := by
  obtain ⟨X, hX⟩ : ∃ X, ZarhinThetaJacobians.cl T X = a := ⟨Quotient.out a, Quotient.out_eq a⟩
  obtain ⟨Y, hY⟩ : ∃ Y, ZarhinThetaJacobians.cl T Y = b := ⟨Quotient.out b, Quotient.out_eq b⟩
  have e : a + b = ZarhinThetaJacobians.cl T (X + Y) := by rw [← hX, ← hY]; rfl
  rw [e, ← hX, ← hY, hA p K k Ω h T hT σ (X + Y), hA p K k Ω h T hT σ X, hA p K k Ω h T hT σ Y,
    smul_add]
  rfl

def GaloisActionHom (hA : BoA) {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) :
    ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T :=
  AddMonoidHom.mk' (act T σ) (galois_act_add hA hT σ)

theorem galoisActionHom_apply (hA : BoA) {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    (a : ZarhinThetaJacobians.ThetaQuotientGroup T) : GaloisActionHom hA hT σ a = act T σ a := rfl

theorem galois_act_inv_act₂ (hA : BoA) {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    (a : ZarhinThetaJacobians.ThetaQuotientGroup T) : act T σ⁻¹ (act T σ a) = a := by
  obtain ⟨X, hX⟩ : ∃ X, ZarhinThetaJacobians.cl T X = a := ⟨Quotient.out a, Quotient.out_eq a⟩
  rw [← hX, hA p K k Ω h T hT σ X, hA p K k Ω h T hT σ⁻¹ (σ • X), inv_smul_smul]

theorem galois_act_act_inv (hA : BoA) {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    (a : ZarhinThetaJacobians.ThetaQuotientGroup T) : act T σ (act T σ⁻¹ a) = a := by
  obtain ⟨X, hX⟩ : ∃ X, ZarhinThetaJacobians.cl T X = a := ⟨Quotient.out a, Quotient.out_eq a⟩
  rw [← hX, hA p K k Ω h T hT σ⁻¹ X, hA p K k Ω h T hT σ (σ⁻¹ • X), smul_inv_smul]

theorem fix_inv_of_fix {F : IntermediateField K Ω} {σ : Ω ≃ₐ[K] Ω} (hσ : Fix F σ) : Fix F σ⁻¹ := by
  intro a ha
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
  exact (hσ a ha).symm

variable (k) in
def PointTranscendenceDegree (T : ThetaVarietyData K Ω) (x : T.M) : Cardinal :=
  Algebra.trdeg (k0 K k Ω) (IntermediateField.adjoin (k0 K k Ω) (T.fl x : Set Ω))

end Act

end PadicSections.G.Mv
