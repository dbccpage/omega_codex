import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Components

namespace AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂

noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem cyclotomicTateSenProjection_of_two_le_atEveryPrime (hp3 : 2 ≤ p) : cyclotomicTateSenProjectionAtEveryPrime p := by
  intro l γ hl hγ
  obtain ⟨ζ, hζ, hc⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.exists_compatible_roots_of_unity (p := p)
  have hγle : ‖cyclotomicCharValue p γ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ)) := hγ.le
  obtain ⟨F, hF1, hF2, hF3, hF4, hF5⟩ := exists_additive_projection_cyclotomicLayer hζ hc (one_le_two.trans hl) γ hγle
  have hC := tateSenTraceConstant_ge1 (p := p) l
  have hri := pRpowInvSubOne_ge1 (p := p)
  have hV : ∀ d ∈ cyclotomicTowerUnion hc l, ∃ V ∈ cyclotomicTowerClosure p, d - F d = V - γ • V ∧
      ‖V‖ ≤ (pRpowInvSubOne p * tateSenTraceConstant p l) * ‖d‖ := by
    rintro d ⟨n, hn, hd⟩
    obtain ⟨V, hVK, he, hb⟩ := exists_eq_sub_smul_norm_le_of_components_atEveryPrime hζ hc hp3 hl hn γ hγ (hF5 n hn d hd)
    exact ⟨V, hVK, he, by rw [mul_assoc]; exact hb⟩
  have hdense : ∀ x ∈ cyclotomicTowerClosure p, ∀ ε : ℝ, 0 < ε → ∃ y ∈ cyclotomicTowerUnion hc l, ‖x - y‖ ≤ ε := by
    intro x hx ε hε
    obtain ⟨m, -, z, hz, hxz⟩ := AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.ax_exists_cyclotomic_approx_of_fixed ζ (fun m _ => hζ m) x hx ε hε
    exact ⟨z, ⟨max m l, le_max_right _ _, cyclotomicLevel_mono hc (le_max_left m l) hz⟩, hxz⟩
  have htele := exists_sub_eq_sub_smul_of_telescoping γ F (B := pRpowInvSubOne p * tateSenTraceConstant p l) (C := tateSenTraceConstant p l)
    (mul_nonneg (by linarith) (by linarith)) (cyclotomicTowerUnion hc l) (fun y hy => cyclotomicTowerUnion_le_closure hζ hc l hy)
    hdense hF4 hV
  refine ⟨F, hF1, hF2, hF3, fun x hx => hF4 x hx, fun x hx => ?_⟩
  obtain ⟨V, hVK, he, hb⟩ := htele x hx
  refine ⟨V, hVK, he, hb.trans ?_⟩
  show (pRpowInvSubOne p * tateSenTraceConstant p l) * ‖x‖ ≤
    tateSenTraceConstant p l * (tateSenTraceConstant p l * pRpowInvSubOne p) * ‖x‖
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_comm (pRpowInvSubOne p)]
  exact le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) hC

end

end AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower
