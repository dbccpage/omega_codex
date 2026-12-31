import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.InducedMap
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.UniquePointOverDisc
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.LocalDivisor
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section RDA1
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem single_place_apply_of_ne (M : GaussModel b F) {i : Fin M.n} {W : HPlace κ (M.Fb i)} (w : M.SpecialFibrePlace) (h : w ≠ ⟨i, W⟩) :
    (Pi.single w.1 (Finsupp.single w.2 1) : ∀ j, HDiv κ (M.Fb j)) i W = 0 := by
  obtain ⟨j, W'⟩ := w
  by_cases hj : j = i
  · subst hj
    have hW : W' ≠ W := fun e => h (by rw [e])
    rw [Pi.single_eq_same, Finsupp.single_apply, if_neg hW]
  · rw [Pi.single_eq_of_ne (fun e => hj e.symm)]; rfl
theorem placeReduction_apply_eq_zero (M : GaussModel b F) {Q : HPlace Ω F} {i : Fin M.n} {W : HPlace κ (M.Fb i)}
    (h : ∀ w : M.SpecialFibrePlace, M.Gd w → M.PlaceReducesTo₂ Q w → w ≠ ⟨i, W⟩) : PlaceReduction M Q i W = 0 := by
  unfold PlaceReduction
  split_ifs with hex
  · exact single_place_apply_of_ne M _ (h _ hex.choose_spec.1 hex.choose_spec.2)
  · rfl
theorem divisorReductionHom_apply (M : GaussModel b F) (D : HDiv Ω F) (i : Fin M.n) (W : HPlace κ (M.Fb i)) :
    DivisorReductionHom M D i W = D.sum fun Q m => m * PlaceReduction M Q i W := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE =>
    rw [map_add, Pi.add_apply, Finsupp.add_apply, hD, hE,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
  | single Q n =>
    rw [divisorReductionHom_single, Finsupp.sum_single_index (by simp)]
    simp
theorem divisorReductionHom_apply_of_good (h2 : M2) (M : GaussModel b F) (D : HDiv Ω F) {i : Fin M.n} {W : HPlace κ (M.Fb i)}
    (hg : M.Gd ⟨i, W⟩) : DivisorReductionHom M D i W = D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0 := by
  rw [divisorReductionHom_apply]
  refine Finsupp.sum_congr fun Q _ => ?_
  by_cases hQ : M.PlaceReducesTo₂ Q ⟨i, W⟩
  · rw [if_pos hQ, placeReduction_of_good h2 M hg hQ, Pi.single_eq_same, Finsupp.single_eq_same, mul_one]
  · rw [if_neg hQ, placeReduction_apply_eq_zero M (fun w _ hw e => hQ (e ▸ hw)), mul_zero]
theorem divisorReductionHom_apply_of_not_good (M : GaussModel b F) (D : HDiv Ω F) {i : Fin M.n} {W : HPlace κ (M.Fb i)}
    (hb : ¬ M.Gd ⟨i, W⟩) : DivisorReductionHom M D i W = 0 := by
  rw [divisorReductionHom_apply]
  have : ∀ Q : HPlace Ω F, PlaceReduction M Q i W = 0 := fun Q => placeReduction_apply_eq_zero M (fun w hw _ e => hb (e ▸ hw))
  simp [this]
theorem goodDifferenceDivisor_apply_eq_zero_of_over_bad (h2 : M2) (M : GaussModel b F) {D : HDiv Ω F} (hD : D ∈ GoodDifferenceDivisors M) {Q : HPlace Ω F} {w : M.SpecialFibrePlace}
    (hw : ¬ M.Gd w) (hQ : M.PlaceReducesTo₂ Q w) : D Q = 0 := by
  have hb : ∀ w', M.Gd w' → ¬ M.PlaceReducesTo₂ Q w' := fun w' hg hQ' => by
    have hs : M.SameChartValues w' w := (((h2 l Ω κ F b M).2.2 w').2.1 Q w hQ').1 hQ
    apply hw; rw [hg.1 w hs]; exact hg
  have hle : GoodDifferenceDivisors M ≤ (Finsupp.applyAddHom Q : HDiv Ω F →+ ℤ).ker := by
    unfold GoodDifferenceDivisors
    rw [AddSubgroup.closure_le]
    rintro _ ⟨Q1, Q2, w1, w2, g1, g2, o1, o2, -, rfl⟩
    have n1 : Q1 ≠ Q := fun e => hb w1 g1 (e ▸ o1)
    have n2 : Q2 ≠ Q := fun e => hb w2 g2 (e ▸ o2)
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, Finsupp.applyAddHom_apply, Finsupp.sub_apply,
      Finsupp.single_apply, if_neg n1, if_neg n2, sub_zero]
  exact hle hD
theorem deg_divisorReductionHom_eq_zero (h2 : M2) (M : GaussModel b F) (hd : ∀ i (W : HPlace κ (M.Fb i)), W.deg = 1) {D : HDiv Ω F}
    (hD : D ∈ GoodDifferenceDivisors M) (i : Fin M.n) : HDiv.deg (DivisorReductionHom M D i) = 0 := by
  have hle : GoodDifferenceDivisors M ≤ ((degHom κ (M.Fb i)).comp ((Pi.evalAddMonoidHom (fun j => HDiv κ (M.Fb j)) i).comp
      (DivisorReductionHom M))).ker := by
    unfold GoodDifferenceDivisors
    rw [AddSubgroup.closure_le]
    rintro _ ⟨Q1, Q2, ⟨j1, W1⟩, ⟨j2, W2⟩, g1, g2, o1, o2, e, rfl⟩
    simp only at e
    subst e
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply]
    rw [map_sub, divisorReductionHom_single, divisorReductionHom_single, one_smul, one_smul, placeReduction_of_good h2 M g1 o1,
      placeReduction_of_good h2 M g2 o2]
    by_cases hj : j1 = i
    · subst hj
      rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_same]
      change HDiv.deg (Finsupp.single W1 1 - Finsupp.single W2 1) = 0
      rw [divisor_deg_sub₄, divisor_deg_single₃, divisor_deg_single₃, hd, hd]; simp
    · rw [Pi.sub_apply, Pi.single_eq_of_ne (fun e => hj e.symm), Pi.single_eq_of_ne (fun e => hj e.symm), sub_zero]
      exact map_zero _
  exact hle hD
theorem part_uniformizer_divisor_degree_facts (M : GaussModel b F) (i : Fin M.n) :
    (∀ W : HPlace κ (M.Fb i), ∃ t, IsUnif W t) ∧ (∀ g : M.Fb i, g ≠ 0 → ∃ E, IsDivOf κ (M.Fb i) g E) ∧
      (∀ W : HPlace κ (M.Fb i), W.deg = 1) ∧ ∀ E ∈ Prin κ (M.Fb i), HDiv.deg E = 0 := by
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨-, hu, hdiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
  exact ⟨hu, hdiv, hdeg1, fun E hE => PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed κ (M.Fb i) (M.rd i).1 E hE⟩
theorem gaussModel_exists_isUnif (M : GaussModel b F) : (∀ Q : HPlace Ω F, ∃ t, IsUnif Q t) := by
  have : IsAlgClosed Ω := b.ok.1.1
  exact (PadicSections.V.CBaseT_base Ω F M.ff.1).2.1
end RDA1
end PadicSections.G.LocalCurveModels
