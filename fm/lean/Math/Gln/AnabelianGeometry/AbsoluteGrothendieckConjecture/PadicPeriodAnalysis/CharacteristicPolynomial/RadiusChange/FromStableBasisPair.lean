import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.Combination
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

theorem ultrametric_norm_sub_le_of_three_steps {K : Type*} [NormedAddCommGroup K] [IsUltrametricDist K] (x y z w : K)
    {ε : ℝ} (h1 : ‖x - y‖ ≤ ε) (h2 : ‖y - z‖ ≤ ε) (h3 : ‖z - w‖ ≤ ε) : ‖x - w‖ ≤ ε := by
  have e : x - w = (x - y) + ((y - z) + (z - w)) := by abel
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 h3)))

theorem norm_alg_sub {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    (ρ : Fin g → ℝ) [Fact (∀ i, 0 < ρ i)] (x y : polyradiusTateAlgebra C' g ρ) :
    ‖algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) x - algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) y‖ =
      polyradiusGaussNorm ρ ((x : MvPowerSeries (Fin g) C') - (y : MvPowerSeries (Fin g) C')) := by
  rw [← map_sub, norm_algebraMap_tateGaussField_eq_gaussNorm]
  congr 1

theorem charpolyRestrictSmallerRadius_of (H : stableBasisPairRadiusChange) : charpolyRestrictSmallerRadius := by
  intro C' _ _ _ _ _ g r r' hr' hrr hr1 har har' n m _ _ d κ hdb X X' hXD hX'D hε hε0 hε1 hc0 hκ
    he1 he2 Ups hU hU' b A hst b' A' hst' k q hq hq' _ hqA
  obtain ⟨b₁, A₁, hst₁, b₁', A₁', hst₁', hk⟩ :=
    H C' g r r' hr' hrr hr1 har har' n m d κ hdb X X' hXD hX'D hε hε0 hε1 hc0 hκ he1 he2 Ups hU hU'
  obtain ⟨h, hr, hrh', e1, e2⟩ := hk k
  have hb := norm_sub_le_of_indep X hst hst₁ k
  have hqh : ‖algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r))
      ⟨q, hq⟩ - algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r))
      ⟨h, hr⟩‖ ≤ X.ε0 := by
    refine ultrametric_norm_sub_le_of_three_steps _ (A.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r))
      (A₁.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r)) _ hqA hb
      ((norm_sub_rev _ _).trans_le e1)
  have hsub := norm_alg_sub (C' := C') (fun _ : Fin g => r) ⟨q, hq⟩ ⟨h, hr⟩
  have hsub' := norm_alg_sub (C' := C') (fun _ : Fin g => r') ⟨q, hq'⟩ ⟨h, hrh'⟩
  have hmono := (tateRestrictionBound_thm (C' := C') (g := g) (fun _ => r) (fun _ => r') (fun _ => hr')
      (fun _ => hrr)).2 _ (sub_mem hq hr)
  rw [hsub] at hqh
  have hqh' : ‖algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r')) (tateGaussField C' g (fun _ : Fin g => r'))
      ⟨q, hq'⟩ - algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r')) (tateGaussField C' g (fun _ : Fin g => r'))
      ⟨h, hrh'⟩‖ ≤ X'.ε0 := by
    rw [hsub', ← hε]
    exact hmono.trans hqh
  have hb' := norm_sub_le_of_indep X' hst₁' hst' k
  exact ultrametric_norm_sub_le_of_three_steps _ _ (A₁'.charpoly.coeff k : tateGaussField C' g (fun _ : Fin g => r')) _ hqh' e2 hb'

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
