import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightDuality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem u0_h2_dualCut_atEveryPrime : weightMultiplicityDualityAtEveryPrime p := by
  intro hH2G H0 F _ _ _ _ _ _ ρ hGal Ph _ _ _ _ _ _ g gen pr ρt e hL N hNn hNo Th hTh
  classical
  have hD0 := diffQuotientLimitZero_holds_atEveryPrime (p := p) hGal.1
  obtain ⟨g', a, b, hS⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hGal.2.2.1 hGal.2.2.2.1 N hNo
  obtain ⟨H, hHo, hHH0, hHK, hrel⟩ := hH2G H0 F ρ hGal Ph g gen pr ρt e hL N hNo g' a b hS
  have : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd_atEveryPrime ρ hGal N hNo
  obtain ⟨H1, κ, _, bs, w, hH1o, hH1H0, hH1K, hw⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_basis ρ hGal.2.2.2.2.2 N hNo
  have hThb : ∀ i, Th (bs i) = ((w i : ℤ) : ℂ_[p]) • bs i := fun i =>
    hTh H1 (w i) (bs i) hH1o hH1H0 hH1K (hw i)
  have hmemb : ∀ i, bs i ∈ Module.End.eigenspace Th ((w i : ℤ) : ℂ_[p]) := fun i =>
    Module.End.mem_eigenspace_iff.2 (hThb i)
  have hcoordsum : ∀ (d : κ → ℂ_[p]) i, bs.coord i (∑ j, d j • bs j) = d i := by
    intro d i
    simp [map_sum, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hrep : ∀ (φ : ContinuousPadicComplexHoms p N) (u : N), (φ : N → ℂ_[p]) u =
      ∑ j, bs.repr φ j * (bs j : N → ℂ_[p]) u := by
    intro φ u
    conv_lhs => rw [← bs.sum_repr φ]
    rw [AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_coe_sum]
  have hcoord : ∀ (k : ℤ) (φ : ContinuousPadicComplexHoms p N), φ ∈ Module.End.eigenspace Th (k : ℂ_[p]) →
      ∀ i, w i ≠ k → bs.repr φ i = 0 := by
    intro k φ hφ i hi
    have h1 : Th φ = (k : ℂ_[p]) • φ := Module.End.mem_eigenspace_iff.1 hφ
    have h2 : Th φ = ∑ j, (bs.repr φ j * (w j : ℂ_[p])) • bs j := by
      conv_lhs => rw [← bs.sum_repr φ]
      simp only [map_sum, map_smul, hThb, smul_smul]
    have h3 := congrArg (bs.coord i) (h2.symm.trans h1)
    rw [hcoordsum, map_smul, Module.Basis.coord_apply, smul_eq_mul] at h3
    have hne : ((w i : ℤ) : ℂ_[p]) - (k : ℂ_[p]) ≠ 0 := by
      rw [← Int.cast_sub]; exact Int.cast_ne_zero.2 (sub_ne_zero.2 hi)
    have : bs.repr φ i * (((w i : ℤ) : ℂ_[p]) - (k : ℂ_[p])) = 0 := by
      rw [mul_sub, h3]; ring
    exact (mul_eq_zero.1 this).resolve_right hne
  have hpair : ∀ (k k' : ℤ) (φ ψ : ContinuousPadicComplexHoms p N), φ ∈ Module.End.eigenspace Th (k : ℂ_[p]) →
      ψ ∈ Module.End.eigenspace Th (k' : ℂ_[p]) → k + k' ≠ 1 →
      intersectionFormCp p a b (φ : N → ℂ_[p]) (ψ : N → ℂ_[p]) = 0 := by
    intro k k' φ ψ hφ hψ hkk
    rw [intersectionFormCp_sum_left p a b _ _ _ (fun j => (bs j : N → ℂ_[p])) (hrep φ)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [intersectionFormCp_sum_right p a b _ _ _ (fun j => (bs j : N → ℂ_[p])) (hrep ψ)]
    by_cases hi : w i = k
    · rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : w j = k'
      · rw [u0_h2_eigOrth p hD0 ρ hNo hS hHo hHH0 hHK hrel hH1o (hw i) (hw j) (by omega),
          mul_zero, mul_zero]
      · rw [hcoord k' ψ hψ j hj, zero_mul, mul_zero]
    · rw [hcoord k φ hφ i hi, zero_mul]
  have hle : ∀ k : ℤ, mult p N Th k ≤ mult p N Th (1 - k) := by
    intro k
    set E := Module.End.eigenspace Th (k : ℂ_[p])
    set E' := Module.End.eigenspace Th (((1 - k : ℤ)) : ℂ_[p])
    let L : E →ₗ[ℂ_[p]] Module.Dual ℂ_[p] E' := (intersectionBilinCp p a b).domRestrict₁₂ E E'
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro φ hφ
      rw [LinearMap.mem_ker] at hφ
      rw [Submodule.mem_bot]
      have h0 : ∀ ψ : ContinuousPadicComplexHoms p N, intersectionFormCp p a b ((φ : ContinuousPadicComplexHoms p N) : N → ℂ_[p]) (ψ : N → ℂ_[p]) = 0 := by
        intro ψ
        rw [intersectionFormCp_sum_right p a b _ _ _ (fun j => (bs j : N → ℂ_[p])) (hrep ψ)]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : w j = 1 - k
        · have hmem : bs j ∈ E' := by have h := hmemb j; rw [hj] at h; exact h
          have := LinearMap.congr_fun hφ ⟨bs j, hmem⟩
          rw [LinearMap.domRestrict₁₂_apply, intersectionBilinCp_apply, LinearMap.zero_apply] at this
          rw [this, mul_zero]
        · rw [hpair k (w j) φ (bs j) φ.2 (hmemb j) (by omega), mul_zero]
      have := u0_h2_nondeg p hNo hS (φ : ContinuousPadicComplexHoms p N) h0
      exact Subtype.ext this
    haveI hE'fd : FiniteDimensional ℂ_[p] E' := FiniteDimensional.finiteDimensional_submodule E'
    haveI : Module.Finite ℂ_[p] (Module.Dual ℂ_[p] E') :=
      Module.Finite.of_basis (Module.finBasis ℂ_[p] E').dualBasis
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_eq_card_basis (Module.finBasis ℂ_[p] E').dualBasis, Fintype.card_fin] at this
  intro k
  refine le_antisymm (hle k) ?_
  have := hle (1 - k)
  rwa [sub_sub_cancel] at this

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
