import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.Main
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Statements
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.TeichmullerSubring
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.Main

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem range_idempotent_equiv_wordImage (X : Src K) (om : TeichmullerMapData X.k p) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel) (j : ℕ) (ue : List (SiV X))
    (e : (TargetPolynomialModel X om).L (j + 1) →ₗ[TruncatedWittModel.PowerQuotientRing (W0 X om) (p : W0 X om) (j + 1)] (TargetPolynomialModel X om).L (j + 1))
    (hag : ∀ x : (TargetPolynomialModel X om).L (j + 1), (e x : (TargetPolynomialModel X om).A (j + 1)) = (TargetPolynomialModel X om).ModelWordOperator (j + 1) ue x) :
    ∃ Φ : LinearMap.range e ≃ₗ[BaseWittLevelRing X om (j + 1)] WordImageLattice X om j ue,
      ∀ z, (Φ z : (BaseWittLevelRing X om (j + 1))[X]) = ((z : (TargetPolynomialModel X om).L (j + 1)) : (TargetPolynomialModel X om).A (j + 1)) := by
  let f : LinearMap.range e →ₗ[BaseWittLevelRing X om (j + 1)] WordImageLattice X om j ue :=
    LinearMap.codRestrict _ (((TargetPolynomialModel X om).L (j + 1)).subtype ∘ₗ (LinearMap.range e).subtype) (by
      rintro ⟨z, ⟨x, rfl⟩⟩
      exact ⟨(show (BaseWittLevelRing X om (j + 1))[X] from (x : (TargetPolynomialModel X om).A (j + 1))), x.2, (hag x).symm⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro z z' h
      have h' := congrArg (fun w : WordImageLattice X om j ue => (w : (BaseWittLevelRing X om (j + 1))[X])) h
      exact Subtype.ext (Subtype.ext h')
    · rintro ⟨y, ⟨x, hx, rfl⟩⟩
      refine ⟨⟨e ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      exact hag ⟨x, hx⟩
  exact ⟨LinearEquiv.ofBijective f hf, fun z => rfl⟩

set_option maxHeartbeats 2000000 in
theorem polynomialModelWordCompression_holds : PolynomialModelWordCompression := by
  intro p _ K _ X hX om hom hA e he hidem hrank κ a hdet
  have h3 := polyModelLetter_q3 X hX om
  rcases κ with _ | j
  · haveI : Subsingleton (TruncatedWittModel.PowerQuotientRing (W0 X om) (p : W0 X om) 0) := by
      rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
    haveI := Module.subsingleton (TruncatedWittModel.PowerQuotientRing (W0 X om) (p : W0 X om) 0) ((TargetPolynomialModel X om).L 0)
    exact ⟨e, he, fun x => Subsingleton.elim _ _⟩
  · obtain ⟨ue, hue, hueg, hag⟩ := he (j + 1)
    have hid : ∀ κ' (x : (TargetPolynomialModel X om).L κ'), e κ' (e κ' x) = e κ' x := by
      intro κ' x
      have := congrArg (fun f => f x) (hidem κ')
      simpa using this
    have hEgen : ∀ κ', κ' ≤ j + 1 → ∀ x : (BaseWittLevelRing X om κ')[X], x ∈ (TargetPolynomialModel X om).L κ' →
        PolyWordOperator X om κ' ue (PolyWordOperator X om κ' ue x) = PolyWordOperator X om κ' ue x := by
      intro κ' hκ x hx
      have e1 := hag κ' hκ ⟨x, hx⟩
      have e2 := hag κ' hκ (e κ' ⟨x, hx⟩)
      have key : ((e κ' (e κ' ⟨x, hx⟩) : (TargetPolynomialModel X om).L κ') : (TargetPolynomialModel X om).A κ') = (e κ' ⟨x, hx⟩ : (TargetPolynomialModel X om).A κ') := by
        rw [hid]
      rw [e2, e1] at key
      exact key
    have hEe := hEgen (j + 1) le_rfl
    have hE1 := hEgen 1 (by omega)
    obtain ⟨Φ1, hΦ1⟩ := range_idempotent_equiv_wordImage X om hA 0 ue (e 1) (hag 1 (by omega))
    have hrank' : Module.finrank (BaseWittLevelRing X om 1) (WordImageLattice X om 0 ue) = 2 := by
      rw [← Φ1.finrank_eq]; exact hrank
    obtain ⟨hS1e, hid1e⟩ := HzkTwoKs_holds p K X hX om hA ue hue hueg hE1 hrank'
    obtain ⟨N, hN1, hN, hEB⟩ := exists_idempotent_pow_letterBeta X hX om hA h3 (j + 1)
    obtain ⟨_, _, hnu, hdv⟩ := TgtW_holds p K X hX om hom
    have hloc : IsLocalRing (BaseWittLevelRing X om (j + 1)) := isLocalRing_quotient_pow hnu hdv (j + 1) (by omega)
    obtain ⟨Φ, hΦ⟩ := range_idempotent_equiv_wordImage X om hA j ue (e (j + 1)) (hag (j + 1) le_rfl)
    set ae := (Φ : LinearMap.range (e (j + 1)) →ₗ[BaseWittLevelRing X om (j + 1)] WordImageLattice X om j ue) ∘ₗ a ∘ₗ
      (Φ.symm : WordImageLattice X om j ue →ₗ[BaseWittLevelRing X om (j + 1)] LinearMap.range (e (j + 1))) with hae
    have hdet' : LinearMap.det ae = 1 := by rw [hae, LinearMap.det_conj]; exact hdet
    obtain ⟨W, hW, hWg, hWa⟩ := exists_gapWord_of_det_eq_one X hX om h3 hA j N hN1 hN (fun x hx => hEB x hx) ue hue hueg
      hEe hS1e hid1e hloc ae hdet'
    refine ⟨fun κ' => ((TargetPolynomialModel X om).ModelWordOperator κ' W).restrict (word_apply_mem_level (TargetPolynomialModel X om) hA.2.1 κ' W),
      fun κ₀ => ⟨W, hW, hWg, fun κ' _ x => rfl⟩, fun x => ?_⟩
    apply Subtype.ext
    obtain ⟨y, hy⟩ := x.2
    have hx : e (j + 1) (x : (TargetPolynomialModel X om).L (j + 1)) = x := by rw [← hy, hid]
    rw [hag (j + 1) le_rfl, LinearMap.restrict_apply, hx]
    have h1 := hWa (Φ x)
    rw [hΦ x] at h1
    have h2 : ((ae (Φ x) : WordImageLattice X om j ue) : (BaseWittLevelRing X om (j + 1))[X]) =
        (((a x : LinearMap.range (e (j + 1))) : (TargetPolynomialModel X om).L (j + 1)) : (TargetPolynomialModel X om).A (j + 1)) := by
      rw [hae]
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply]
      exact hΦ (a x)
    exact h1.trans h2

end Hzk
end G
end PadicSections
