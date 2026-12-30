import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PointFieldNsmul

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p h : ℕ}

theorem fieldOfDefinition_nsmul_le (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (x : T.M) (m : ℕ) : T.fl (m • x) ≤ T.fl x := by
  have h0 : T.fl 0 = ⊥ := hT.o5c 0 T.Λ.zero_mem
  have hneg : T.fl (-x) ≤ T.fl x := by
    have := hT.o5d 0 x
    rw [zero_sub, h0, bot_sup_eq] at this
    exact this
  induction m with
  | zero => rw [zero_smul, h0]; exact bot_le
  | succ t ih =>
    have := hT.o5d (t • x) (-x)
    rw [sub_neg_eq_add, ← succ_nsmul] at this
    exact this.trans (sup_le ih hneg)

theorem point_over_nsmul (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {τ : Ω} {x : T.M} (hx : ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ x) (m : ℕ) :
    ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ (m • x) := fun a ha => hx a (fieldOfDefinition_nsmul_le T hT x m ha)

theorem ht_nsmul (hHt : ZarhinThetaJacobians.HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    {τ : Ω} (hτ : Transcendental k τ) {x : T.M} (hx : ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ x) (m : ℕ) :
    ZarhinThetaJacobians.ht k T τ (m • x) = (m : ℚ) ^ 2 * ZarhinThetaJacobians.ht k T τ x := by
  have par : ∀ t : ℕ, ZarhinThetaJacobians.ht k T τ ((t + 1) • x + x) + ZarhinThetaJacobians.ht k T τ ((t + 1) • x - x) =
      2 * ZarhinThetaJacobians.ht k T τ ((t + 1) • x) + 2 * ZarhinThetaJacobians.ht k T τ x := fun t =>
    (hHt p K k Ω hp hU h T hT τ hτ _ _ (point_over_nsmul T hT hx (t + 1)) hx).2.2.2.2.1
  have h0 : ZarhinThetaJacobians.ht k T τ (0 : T.M) = 0 := by
    have := (hHt p K k Ω hp hU h T hT τ hτ 0 0 (point_over_nsmul T hT hx 0 |> fun h => by simpa using h)
      (point_over_nsmul T hT hx 0 |> fun h => by simpa using h)).2.2.2.2.1
    simp only [add_zero, sub_zero] at this
    linarith
  have key : ∀ t : ℕ, ZarhinThetaJacobians.ht k T τ (t • x) = (t : ℚ) ^ 2 * ZarhinThetaJacobians.ht k T τ x ∧
      ZarhinThetaJacobians.ht k T τ ((t + 1) • x) = ((t + 1 : ℕ) : ℚ) ^ 2 * ZarhinThetaJacobians.ht k T τ x := by
    intro t
    induction t with
    | zero => refine ⟨by simp [h0], by simp⟩
    | succ t ih =>
      refine ⟨ih.2, ?_⟩
      have e1 : (t + 1) • x + x = (t + 1 + 1) • x := (succ_nsmul x (t + 1)).symm
      have e2 : (t + 1) • x - x = t • x := by rw [succ_nsmul, add_sub_cancel_right]
      have := par t
      rw [e1, e2, ih.1, ih.2] at this
      push_cast at this ⊢
      linarith
  exact (key m).1

end PointFieldNsmul

end PadicSections.G.Mv
