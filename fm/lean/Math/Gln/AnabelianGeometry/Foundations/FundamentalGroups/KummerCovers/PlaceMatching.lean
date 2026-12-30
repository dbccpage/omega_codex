import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.RingMapFamily
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic

namespace PadicSections
namespace G

open PadicSections.B

section GInst

variable {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
  [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] {l : ℕ}

def PlaceBijectionCompatible (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (be : ValuationSubring (M ka₂ K₂ l) ≃ ValuationSubring (M ka₁ K₁ l))
    (H : Subgroup (Gal ka₂ K₂ l))
    (bH : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ≃
      HPlace (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H))) : Prop :=
  ∀ V : ValuationSubring (M ka₂ K₂ l), V ≠ ⊤ → ∃ W : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H),
    (∀ x : FixedFieldInfDelta H, (x : M ka₂ K₂ l) ∈ V ↔ x ∈ W.1) ∧
    ∀ x' : FixedFieldInfDelta (partner al H), (x' : M ka₁ K₁ l) ∈ be V ↔ x' ∈ (bH W).1

end GInst

structure GInstLeaves : Prop where
  char : ∀ (ka₁ ka₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂],
    Nat.card ka₁ = Nat.card ka₂ → ringChar ka₁ = ringChar ka₂
  bij : ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), TLeaves → ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → H.Normal → ∃ bH, PlaceBijectionCompatible al be H bH
  principalDivisors₅ : ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), TLeaves → ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be → KeepsPrincipalDivisors al be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → H.Normal → ∀ bH, PlaceBijectionCompatible al be H bH →
      ∀ D, D ∈ Prin (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ↔
        DivisorPushforward bH D ∈ Prin (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H))
  cov : ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), TLeaves → ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' →
    LevelwisePlaceMatchingProps al z z' be → KeepsPrincipalDivisors al be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → H.Normal → ∀ bH, PlaceBijectionCompatible al be H bH →
      ∀ (h : FixedFieldInfDelta H) (E : HDiv (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)), IsNonconstantFunction (towerFieldConstants (FixedFieldInfDelta H)) h →
        IsDivOf (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) h E → IsReducedDivisor E → E ≠ 0 →
        ∀ h' : FixedFieldInfDelta (partner al H),
          IsDivOf (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)) h' (DivisorPushforward bH E) →
          KummerCoversMatch l bH h h'

theorem gInst_cast_ne (ka k : Type) [Field ka] [Field k] (hc : ringChar k = ringChar ka) (l : ℕ)
    (hl : (l : ka) ≠ 0) : (l : k) ≠ 0 := by
  rw [Ne, ringChar.spec, hc, ← ringChar.spec]
  exact hl

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem gInst_partner_open {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂]
    {l : ℕ} (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (H : Subgroup (Gal ka₂ K₂ l)) (hH : IsOpenSub H) :
    IsOpenSub (partner al H) := by
  unfold IsOpenSub partner
  have := al.toHomeomorph.isOpenMap _ hH
  simpa using this

theorem gInst_main (hT : TLeaves) (Lv : GInstLeaves) (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁]
    [Finite ka₁] [Field ka₂] [Finite ka₂] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be) (hH : ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al)
    (hK : ConjKummerRelationProps al z z') (hA : LevelwisePlaceMatchingProps al z z' be) (hL : KeepsPrincipalDivisors al be)
    (H : Subgroup (Gal ka₂ K₂ l)) (hO : IsOpenSub H) (hN : H.Normal) : GInstAt al be H := by
  obtain ⟨hl, hl₁, hl₂, hq, hF₁, hF₂, -⟩ := id hH
  have hO' := gInst_partner_open al H hO
  have hk := tIsConst_towerFieldConstants hT H
  have hk' := tIsConst_towerFieldConstants hT (partner al H)
  have t1 := hT.kk ka₂ K₂ l H _ hk
  have t2 := hT.kk ka₁ K₁ l (partner al H) _ hk'
  obtain ⟨bH, hc⟩ := Lv.bij l ka₁ ka₂ K₁ K₂ al z z' be hT hH hA H hO hN
  refine ⟨towerFieldConstants (FixedFieldInfDelta H), towerFieldConstants (FixedFieldInfDelta (partner al H)), inferInstance, inferInstance,
    inferInstance, inferInstance, bH, ?_, hc⟩
  have hc₁ : ringChar (towerFieldConstants (FixedFieldInfDelta H)) = ringChar (towerFieldConstants (FixedFieldInfDelta (partner al H))) := by
    rw [t1.2.2.1, t2.2.2.1]; exact (Lv.char ka₁ ka₂ hq).symm
  exact
    { prime := hl
      char_eq := hc₁
      char_ne := gInst_cast_ne ka₂ _ t1.2.2.1 l hl₂
      char_ne' := gInst_cast_ne ka₁ _ t2.2.2.1 l hl₁
      closed := t1.1
      closed' := t2.1
      fun_field := hT.fn ka₂ K₂ l hF₂ H hO _ hk
      fun_field' := hT.fn ka₁ K₁ l hF₁ (partner al H) hO' _ hk'
      memPrincipalIff := Lv.principalDivisors₅ l ka₁ ka₂ K₁ K₂ al z z' be hT hH hA hL
        H hO hN bH hc
      cov := Lv.cov l ka₁ ka₂ K₁ K₂ al z z' be hT hH hK hA hL
        H hO hN bH hc }

end G
end PadicSections
