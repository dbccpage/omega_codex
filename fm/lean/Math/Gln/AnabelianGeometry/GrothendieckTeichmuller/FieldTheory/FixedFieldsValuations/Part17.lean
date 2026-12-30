import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem transitivity_of_parts (a3 : FixedFieldValuationFact3) (t1 : TransitivityLemmaFirst) (t2 : TransitivityLemmaSecond) (t3 : RingHomsConjugateOfAgree) (t4 : TransitivityLemmaFourth) : GaloisAlgebraStatementA := by
  refine ⟨t1, t2, fun j L b N u z H hb hN hu hz => ?_⟩
  obtain ⟨a, ha⟩ := t4 b N u z hN hu hz
  have ht : tt ∈ IntegralOverRatPolynomial := isIntegral_algebraMap (x := (⟨tt, Algebra.self_mem_adjoin_singleton ℚ tt⟩ :
    Algebra.adjoin ℚ {tt}))
  have uN : u ^ N ∈ IntegralOverRatPolynomial := by rw [eq_sub_of_add_eq' hu]; exact IsIntegral.sub ht (fixedFieldValuationFact2_holds b)
  have u1 : u ∈ IntegralOverRatPolynomial := IsIntegral.of_pow hN uN
  have Lp : ∀ n, L (u ^ n) = L u ^ n := fun n => by
    induction n with
    | zero => simpa using H.1 1
    | succ n ih => rw [pow_succ, (H.2 _ (IsIntegral.pow u1 n) _ u1).2, ih, pow_succ]
  have L0 : L u = 0 := by
    rw [← hu, (H.2 _ (fixedFieldValuationFact2_holds b) _ uN).1, H.1, Lp, add_eq_left] at hb
    exact eq_zero_of_pow_eq_zero hb
  obtain ⟨h, h1, h2⟩ := t3 j L (fun w => L (a.1 w)) u H ⟨fun c => (congrArg L (a.2 c)).trans (H.1 c), fun v hv w hw => by
      simp only [map_add, map_mul]; exact H.2 _ (a3 _ _ hv) _ (a3 _ _ hw)⟩ u1
    (hu ▸ add_mem (Subalgebra.algebraMap_mem _ b) (pow_mem (Algebra.self_mem_adjoin_singleton _ _) _))
    ⟨0, by simp [L0]⟩ (by simp only [ha]; rw [(H.2 _ (fixedFieldValuationFact2_holds z) _ u1).2, L0, mul_zero])
  refine ⟨a * h⁻¹, fun w hw => (h2 _ (a3 h.1⁻¹ w hw)).trans (congrArg L (h.1.apply_symm_apply w)), ?_⟩
  change a.1 (h.1.symm u) = _
  rw [(h.1.symm_apply_eq).2 h1.symm, ha]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
