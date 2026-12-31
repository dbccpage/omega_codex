import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.GeneralPoint

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial AbsoluteGrothendieck.L0
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem trdeg_eq_one_and_specialisation_of_fibre (hSP : PointsSpecialisationsForms.CurveSpecialisationProperties p) {CC : Type} [Field CC] [IsAlgClosed CC] [Algebra ℂ_[p] CC] {n δ : ℕ}
    (θ : Fin n → CC) (hθ : AlgebraicIndependent ℂ_[p] θ) (Y : Fin δ → Fin n → CC)
    (hYi : ∀ i, Y i ≠ 0 ∧ ∑ j, θ j * Y i j = 0 ∧ Algebra.trdeg ℂ_[p] (L0.Rat p (Y i)) = 1)
    (V : (Fin n → CC) → Prop) (hV : ∀ y, V y ↔ y ≠ 0 ∧ ∃ (i : Fin δ) (la : CC), y = la • Y i)
    (Ch : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) (c : CC) (hc : c ≠ 0)
    (hCh : substFirstVars Ch θ = C c * ∏ i, pointLinearForm (Y i)) :
    ∀ y, V y → Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧
      ∀ y' : Fin n → CC, y' ≠ 0 → Spec p y y' → ∑ j, θ j * y' j = 0 → V y' ∧ Spec p y' y := by
  intro y hyV
  obtain ⟨hy0, i, la, rfl⟩ := (hV y).mp hyV
  have hla : la ≠ 0 := by rintro rfl; rw [zero_smul] at hy0; exact hy0 rfl
  have htr : Algebra.trdeg ℂ_[p] (L0.Rat p (la • Y i)) = 1 := by rw [rat_field_smul_eq _ _ hla]; exact (hYi i).2.2
  refine ⟨htr, fun y' hy' hsp hθy' => ?_⟩
  have hS := (hSP CC n (la • Y i) hy0 htr).1 θ Ch hθ (by rw [sum_mul_smul_apply, (hYi i).2.1, mul_zero])
    (fun w hw => chowForm_vanishes_on_hyperplane θ Y Ch c hCh _ hy0 i la rfl w hw)
  have h1 : ∀ w : Fin n → CC, ∑ j, w j * y' j = 0 → c * ∏ i, ∑ j, w j * Y i j = 0 := fun w hw => by
    rw [← eval_prod_lin, ← hCh, eval_substFirstVars]; exact hS CC y' θ w hy' hsp hθy' hw
  obtain ⟨k, μ, hμ⟩ := prod_lin_hyp c hc Y (fun i => (hYi i).1) y' hy' h1
  have hμ0 : μ ≠ 0 := by rintro rfl; rw [zero_smul] at hμ; exact hy' hμ
  refine ⟨(hV y').mpr ⟨hy', k, μ, hμ⟩, (hSP CC n (la • Y i) hy0 htr).2.1 CC y' hsp ?_⟩
  rw [hμ, rat_field_smul_eq _ _ hμ0]; exact (hYi k).2.2

theorem infinite_padicComplex : Infinite ℂ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℂ_[p]) Nat.cast_injective

theorem aeval_swap_eq_zero_iff {CC Ω : Type} [Field CC] [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ}
    (Ch : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) (c0 : ℂ_[p]) (hc0 : c0 ≠ 0)
    (hsw : rename Sum.swap Ch = C c0 * Ch) (t w : Fin n → Ω) :
    aeval (Sum.elim t w) Ch = 0 ↔ aeval (Sum.elim w t) Ch = 0 := by
  have h := aeval_swap Ch t w
  rw [hsw, map_mul, aeval_C] at h
  rw [← h]
  constructor
  · intro h0; rw [h0, mul_zero]
  · intro h0; exact (mul_eq_zero.mp h0).resolve_left (fun h1 => hc0 ((map_eq_zero_iff _ (algebraMap ℂ_[p] Ω).injective).mp h1))

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
