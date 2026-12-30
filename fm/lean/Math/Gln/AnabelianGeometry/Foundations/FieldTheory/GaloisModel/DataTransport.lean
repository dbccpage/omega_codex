import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.DiscreteValuationQuotient

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

def CastFrobeniusData {A : Type} [CommRing A] {q q' : ℕ} (h : q = q') (D : PsiSemilinearData.Dat A q) :
    PsiSemilinearData.Dat A q' :=
  ⟨D.si, D.y, h ▸ D.dec⟩

theorem psi_castFrobeniusData {A : Type} [CommRing A] {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q')
    (D : PsiSemilinearData.Dat A q) (a : A) : PsiSemilinearData.psi (CastFrobeniusData h D) a = PsiSemilinearData.psi D a := by
  subst h; rfl

theorem castFrobeniusData_psi_iterate {A : Type} [CommRing A] {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q')
    (D : PsiSemilinearData.Dat A q) (n : ℕ) (a : A) :
    (PsiSemilinearData.psi (CastFrobeniusData h D))^[n] a = (PsiSemilinearData.psi D)^[n] a := by
  subst h; rfl

def GaloisEquivOfCarrierEq {E F1 F2 : Type} [Field E] [Field F1] [Field F2] [Algebra F1 E] [Algebra F2 E]
    (L1 : IntermediateField F1 E) (L2 : IntermediateField F2 E) (h : (L1 : Set E) = L2) :
    (E ≃ₐ[L1] E) ≃* (E ≃ₐ[L2] E) where
  toFun σ := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun x => by
    have hx : (x : E) ∈ (L1 : Set E) := h ▸ x.2
    exact σ.commutes ⟨x, hx⟩)
  invFun σ := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun x => by
    have hx : (x : E) ∈ (L2 : Set E) := h.symm ▸ x.2
    exact σ.commutes ⟨x, hx⟩)
  left_inv σ := by ext; rfl
  right_inv σ := by ext; rfl
  map_mul' σ τ := by ext; rfl

theorem galoisEquivOfCarrierEq_apply {E F1 F2 : Type} [Field E] [Field F1] [Field F2] [Algebra F1 E]
    [Algebra F2 E] (L1 : IntermediateField F1 E) (L2 : IntermediateField F2 E)
    (h : (L1 : Set E) = L2) (σ : E ≃ₐ[L1] E) (x : E) : GaloisEquivOfCarrierEq L1 L2 h σ x = σ x := rfl

theorem galoisEquivOfCarrierEq_symm_apply {E F1 F2 : Type} [Field E] [Field F1] [Field F2] [Algebra F1 E]
    [Algebra F2 E] (L1 : IntermediateField F1 E) (L2 : IntermediateField F2 E)
    (h : (L1 : Set E) = L2) (σ : E ≃ₐ[L2] E) (x : E) : (GaloisEquivOfCarrierEq L1 L2 h).symm σ x = σ x := rfl

end Hzk
end G
end PadicSections
