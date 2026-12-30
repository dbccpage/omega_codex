import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.Conjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.SupportBound

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_form_support_eq_curve (hin : ChowFormExists p) (hl : ChowFormSupportEq p) {n : ℕ} {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω]
    (y0 : Fin n → Ω) (hy : Algebra.trdeg ℂ_[p] (L0.Rat p y0) = 1) :
    ∃ (δ : ℕ) (Ch : BigradedPolynomial p n), ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [Algebra ℂ_[p] Ω'],
      SplitsOnHyperplanes p Ω' δ Ch ∧ ∀ y' : Fin n → Ω', y' ≠ 0 → (Supp p Ch y' ↔ Spec p y0 y') := by
  obtain ⟨δ, Y, hcrv, ⟨i0⟩, hE⟩ := gaussHyperplaneBound_lemma4 y0 hy
  obtain ⟨-, Ch, ⟨hbi, -, c, Z, hc, hZ, -, hcz⟩, hsw, -, hall⟩ := hin (plC p n) n δ (generalHyperplaneVariable p n) Y
    (fun y => y ≠ 0 ∧ ∃ (i : Fin δ) (la : plC p n), y = la • Y i) hcrv (fun _ => Iff.rfl)
  have hCh : Ch ≠ 0 := by
    rintro rfl
    have h1 : linProd c Z = 0 := by rw [← hcz]; simp [polynomialInSecondVariables]
    unfold linProd at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact hc (C_eq_zero.mp h)
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
      refine (hZ i).1 (funext fun j => ?_)
      have h2 := congrArg (eval (Pi.single j 1)) hi
      simpa [Pi.single_apply] using h2
  refine ⟨δ, Ch, fun Ω' _ _ _ => hl Ω' n δ Ch {y' | Spec p y0 y'} hCh hbi hsw fun t ht => ?_⟩
  obtain ⟨c', Z', h1, h2⟩ := (hall Ω' t).2 ht
  refine ⟨c', Z', h1, fun y' hy' => (h2 y' hy').trans (and_congr_right fun _ => ⟨?_, fun h => ?_⟩)⟩
  · rintro ⟨_, ⟨-, i, la, rfl⟩, h⟩
    exact point_spec_trans (hE i).1 (point_spec_trans (point_spec_smul la _) h)
  · exact ⟨Y i0, ⟨(hcrv.2.1 i0).1, i0, 1, (one_smul _ _).symm⟩, point_spec_trans (hE i0).2.1 h⟩

theorem pencilGaussBound_of_chowFormHyperplanePoints : ChowFormExists p → ChowFormSupportEq p → ChowFormHyperplanePoints p → PencilGaussBound p := by
  intro hin hl hpts Ω _ _ n g y0 G w l C1 hy hbp hG y hs
  obtain ⟨δ, Ch, h⟩ := exists_form_support_eq_curve hin hl y0 hy
  by_cases h0 : y = 0
  · subst h0; simp [ap, ← Pi.zero_def]
  refine gaussHyperplaneBound_of_hyperplanePoints hpts n g δ Ch G w l C1 (h G.CC).1 (fun v hv hw => ?_) (fun v hv hw => ?_) y
    (((h ℂ_[p]).2 y h0).mpr hs)
  · by_contra hv0
    exact hv0 (hbp v (((h ℂ_[p]).2 v hv0).mp hv) hw)
  · by_cases hv0 : v = 0
    · subst hv0; simp [ap, ← Pi.zero_def]
    · exact hG v (((h G.CC).2 v hv0).mp hv) hw

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
