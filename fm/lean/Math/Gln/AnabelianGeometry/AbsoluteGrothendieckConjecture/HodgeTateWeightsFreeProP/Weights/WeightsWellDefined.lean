import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightBasesRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TriangularTransition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem diffQuotientLimitZero_of_ne_two (hp : p ≠ 2) : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  exact AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3)

theorem weightSum_eq_of_hasWeights (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type}
    [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F) (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ)
    {d d' : ℕ} (ks : Fin d → ℤ) (ks' : Fin d' → ℤ) (hW : HasCohomologyWeights p ρ V ψ d ks)
    (hW' : HasCohomologyWeights p ρ V ψ d' ks') : weightQuadraticSum ks = weightQuadraticSum ks' := by
  obtain ⟨H1, hH1o, hH1H0, hK1, x, hxZ, hind, hspan, htw⟩ := hW
  obtain ⟨H2, hH2o, hH2H0, hK2, y, hyZ, hind', hspan', htw'⟩ := hW'
  choose C hC using fun j => hspan (y j) (hyZ j)
  choose D hD using fun i => hspan' (x i) (hxZ i)
  have hDC : (Matrix.of D) * (Matrix.of C) = 1 :=
    transition_mul_eq_one_mod_submodule (coboundarySubmodule p V ψ) x y (Matrix.of C) (Matrix.of D) hind hC hD
  have hCD : (Matrix.of C) * (Matrix.of D) = 1 :=
    transition_mul_eq_one_mod_submodule (coboundarySubmodule p V ψ) y x (Matrix.of D) (Matrix.of C) hind' hD hC
  have hblock : ∀ j l, Matrix.of C j l ≠ 0 → ks l = ks' j := by
    intro j l hne
    by_contra hk
    apply hne
    have hHo : IsOpen ((H1 ⊓ H2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
      rw [Subgroup.coe_inf]; exact hH1o.inter hH2o
    refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul hD0 (H1 ⊓ H2) hHo (ks l - ks' j) (sub_ne_zero.2 hk) (C j l) ?_
    intro σ hσ
    set σ0 : H0 := ⟨σ, hH1H0 hσ.1⟩
    have hkeep := hK1.1 σ0 hσ.1
    have hchar := hK1.2 σ0 hσ.1
    choose cx hcx using fun l' => twisted_difference_eq_mul_smul_char_sub_one ρ V ψ σ0 hkeep hchar (x l') (hxZ l') (ks l')
      (htw σ0 hσ.1 l')
    obtain ⟨c', hc'⟩ := twisted_difference_eq_mul_smul_char_sub_one ρ V ψ σ0 hkeep hchar (y j) (hyZ j) (ks' j)
      (htw' σ0 hσ.2 j)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hC j)
    have rel := weight_basis_coeff_relation ρ V ψ σ0 hkeep hchar x hind ks cx hcx (y j) (ks' j) c' hc' (C j) b
      hb.symm l
    have e := chiPow_add σ (-ks' j) (ks' j)
    rw [neg_add_cancel, chiPow_zero] at e
    rw [sub_eq_add_neg, ← chiPow_add]
    change cyclotomicCharPow p σ (ks l) * C j l = cyclotomicCharPow p σ (ks' j) * (σ • C j l) at rel
    linear_combination (-(cyclotomicCharPow p σ (-ks' j))) * rel - (σ • C j l) * e
  apply Int.cast_injective (α := ℂ_[p])
  simp only [weightQuadraticSum, Int.cast_sum]
  exact sum_weights_eq_of_block_transition (fun m => ((m * (m - 1) : ℤ) : ℂ_[p])) ks ks' (Matrix.of C) (Matrix.of D)
    hDC hCD hblock

theorem weightSum_unique : weightSumUniqueness p := by
  intro H0 F _ _ _ _ _ _ x y ρ _hHyp hp V _hV ψ _hψ d ks d' ks' hW hW'
  exact weightSum_eq_of_hasWeights (diffQuotientLimitZero_of_ne_two hp) ρ V ψ ks ks' hW hW'

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
