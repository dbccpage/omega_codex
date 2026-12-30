import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.LeftEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.WeightZeroHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.Jet
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.WeightVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.Covector

namespace AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem symmetry_statement_holds : InertiaSubgroupProperty p := by
  intro hP hL H0 F _ _ _ _ _ _ ρ R b μ hBH hμ hW01 hSpd Θ hDer φ φ' ψ hφ hφ'
  obtain ⟨hp2, -, hPro, hPicZeroTorsionFree, -⟩ := hBH
  obtain ⟨H1, B, hH1o, hle1, hB0, -, hD⟩ := hDer
  have hB : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H1 → ∀ (v : F) (w : W0 R 4),
      μ (ρ σ v) w.1 = ∑ w', B σ w w' * μ v w'.1 := by
    intro σ hσ v w
    have := hB0 σ hσ v w
    simpa using this
  obtain ⟨hdense, -⟩ := hP.2 F R b μ hPro hPicZeroTorsionFree hμ
  have hS := magnusCubicFunction_isJetFunctional_and_kills p ρ hμ hdense φ φ' ψ
    (hom_weight_zero_of_senDeriv_eq_zero p hp2 hL ρ hPicZeroTorsionFree hμ hW01 H1 B hH1o hle1 hB Θ hD φ hφ)
    (hom_weight_zero_of_senDeriv_eq_zero p hp2 hL ρ hPicZeroTorsionFree hμ hW01 H1 B hH1o hle1 hB Θ hD φ' hφ')
  obtain ⟨H, hHo, -, hsp⟩ := hSpd
  have hf := hsp _ hS
  refine ⟨magnusCubicCovector p φ φ' ψ, t_s3 p φ φ' ψ, ?_⟩
  have hct : cubicFunctionCoeff p b (magnusCubicFunction p μ φ φ' ψ) = magnusCubicCovector p φ φ' ψ := by
    have h0 := eq_zero_of_sum_mul_magnus_eq_zero p hμ (cubicFunctionCoeff p b (magnusCubicFunction p μ φ φ' ψ) - magnusCubicCovector p φ φ' ψ) (fun v => by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [sum_cubicFunctionCoeff_mul_magnus p hP hPro hPicZeroTorsionFree hμ _ hS.1, sum_magnusCubicCovector_mul, sub_self])
    exact sub_eq_zero.1 h0
  rw [← hct]
  have hle : Submodule.map (cubicFunctionCoeff p b) (Submodule.span ℂ_[p]
      {f' | f' ∈ {f | IsJetFunctional p ⊤ 3 f ∧ KillsWeightOneIdeal p ρ ⊤ f} ∧ ∃ k, HasCyclotomicWeightOn p ρ H k f'}) ≤
      Submodule.span ℂ_[p] {s : W0 R 4 → ℂ_[p] | (∀ w : W0 R 4, w.1.length = 4 → s w = 0) ∧
        ∃ k : ℤ, ∀ y, ∑ w, s w * tt p Θ y w = (k : ℂ_[p]) * ∑ w, s w * y w} := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨g, ⟨hgS, k, hgW⟩, rfl⟩
    exact eigenform_of_weightVector p hp2 hL hP ρ hPro hPicZeroTorsionFree hμ H1 B hH1o hle1 hB Θ hD H hHo g hgS.1 k hgW
  exact hle (Submodule.mem_map_of_mem hf)

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
