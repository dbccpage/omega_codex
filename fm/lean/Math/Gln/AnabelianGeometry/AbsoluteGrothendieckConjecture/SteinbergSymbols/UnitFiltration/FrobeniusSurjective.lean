import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.UnitFiltration.FiniteResidueField
namespace AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
open AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]

theorem residue_frobenius_surjective_of_isCompact (h2 : p ≠ 2) (hpn : ‖(p : K)‖ < 1) (hc : IsCompact (Metric.closedBall (0 : K) 1)) :
    ∀ x : K, ‖x‖ ≤ 1 → ∃ z : K, ‖z‖ ≤ 1 ∧ ‖x - z ^ p‖ < 1 := by
  let f : Metric.closedBall (0 : K) 1 → Metric.closedBall (0 : K) 1 := fun x => ⟨(x : K) ^ p, by
    rw [mem_closedBall_zero_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2)⟩
  have hb : ∀ x : Metric.closedBall (0 : K) 1, ‖(x : K)‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 x.2
  let F : Quotient (unitBallResidueSetoid K) → Quotient (unitBallResidueSetoid K) :=
    Quotient.lift (fun x => Quotient.mk (unitBallResidueSetoid K) (f x)) (fun a b h => Quotient.sound (by
      show ‖(a : K) ^ p - (b : K) ^ p‖ < 1
      exact (norm_pow_sub_pow_le_norm_sub₃ (hb a) (hb b) p).trans_lt h))
  have := finite_quotient_unitBallResidueSetoid hc
  have hinj : Function.Injective F := by
    intro a b hab
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        apply Quotient.sound
        have h3 : ‖(a : K) ^ p - (b : K) ^ p‖ < 1 := Quotient.exact hab
        exact frobenius_norm_sub_lt_one_of_norm_pow_prime_sub_lt_one h2 hpn (hb a) (hb b) h3
  intro x hx
  obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.1 hinj)
    (Quotient.mk (unitBallResidueSetoid K) ⟨x, mem_closedBall_zero_iff.2 hx⟩)
  induction q using Quotient.inductionOn with
  | h z =>
    have h3 : ‖(z : K) ^ p - x‖ < 1 := Quotient.exact hq
    exact ⟨z, hb z, by rwa [norm_sub_rev]⟩

end
end AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
