import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private lemma isOpen_galois_stabilizer₃ (w : RatFuncClosure₂) : IsOpen {a : RatFuncAbsoluteGaloisGroup | a w = w} :=
  stabilizer_isOpen_of_isIntegral (K := RatFunc ℚ) (L := RatFuncClosure₂) w

private lemma isClosed_galois_stabilizer₂ (w : RatFuncClosure₂) : IsClosed {a : RatFuncAbsoluteGaloisGroup | a w = w} :=
  OpenSubgroup.isClosed ⟨MulAction.stabilizer RatFuncAbsoluteGaloisGroup w, isOpen_galois_stabilizer₃ w⟩

private lemma eval_open (w : RatFuncClosure₂) (P : RatFuncClosure₂ → Prop) : IsOpen {a : RatFuncAbsoluteGaloisGroup | P (a w)} := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  refine Filter.mem_of_superset (((isOpen_galois_stabilizer₃ w).leftCoset a).mem_nhds ⟨1, rfl, mul_one a⟩) ?_
  rintro b ⟨s, hs, rfl⟩
  show P ((a * s) w)
  have hs' : s w = w := hs
  rw [AlgEquiv.mul_apply, hs']
  exact ha

private lemma isClosed_setOf_galois_apply (w : RatFuncClosure₂) (P : RatFuncClosure₂ → Prop) : IsClosed {a : RatFuncAbsoluteGaloisGroup | P (a w)} := by
  rw [← isOpen_compl_iff]
  exact eval_open w (fun x => ¬ P x)

theorem transitivityLemmaFirst_holds : TransitivityLemmaFirst := by
  have hc : IsClosed (GeometricGaloisGroup₂ : Set RatFuncAbsoluteGaloisGroup) := by
    have : (GeometricGaloisGroup₂ : Set RatFuncAbsoluteGaloisGroup) = ⋂ c : Qb, {a : RatFuncAbsoluteGaloisGroup | a c = c} := by
      ext a; simp [GeometricGaloisGroup₂]
    rw [this]
    exact isClosed_iInter fun c => isClosed_galois_stabilizer₂ (c : RatFuncClosure₂)
  exact isCompact_iff_compactSpace.mp hc.isCompact

theorem b2_tensorTransferUnipotentType : TransitivityLemmaSecond := by
  intro L
  have : Dec L = ⋂ w ∈ IntegralOverRatPolynomial, (Subtype.val : GeometricGaloisGroup₂ → RatFuncAbsoluteGaloisGroup) ⁻¹' {a : RatFuncAbsoluteGaloisGroup | L (a w) = L w} := by
    ext a; simp [Dec]
  rw [this]
  exact isClosed_biInter fun w _ =>
    (isClosed_setOf_galois_apply w (fun x => L x = L w)).preimage continuous_subtype_val

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
