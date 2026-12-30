import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightFrames.GaloisStability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem frame_gal_of (hFr : FrameExists p) : GaloisActionStep p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC V hVn hV
  obtain ⟨H, R, x, w, hHo, hH0, hK, hx, -, -, hQ⟩ := hFr H0 F ρ hC V hVn hV
  refine ⟨H, hHo, hH0, fun D σ hσ f hf => ?_⟩
  set σ0 : H0 := ⟨σ, hH0 hσ⟩
  have hac : ∀ y, ac p ρ σ y = ρ σ0 y := fun y => by simp [ac, σ0, hH0 hσ]
  have hg : (fun y => σ⁻¹ • f (ac p ρ σ y)) = fun y => σ⁻¹ • f (ρ σ0 y) := funext fun y => by rw [hac]
  rw [hg]
  let τ := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ⁻¹
  have hτ : ∀ z : ℂ_[p], σ⁻¹ • z = τ z := fun z => rfl
  have hρc : Continuous (ρ σ0) :=
    hC.1.2.2.2.2.1.comp (Continuous.prodMk continuous_const continuous_id)
  refine ⟨(continuous_const_smul σ⁻¹).comp (hf.1.comp hρc), ?_, fun y => ?_⟩
  · show σ⁻¹ • f (ρ σ0 1) = 0
    rw [map_one, hf.2.1]; exact smul_zero _
  · have hu : ∀ v : V, ρ σ0 (v : F) ∈ V := fun v => (hK σ0 hσ v).mpr v.2
    obtain ⟨Φ, hΦs, hΦe⟩ := (hQ D _).mp (hf.2.2 (ρ σ0 y))
    set χ : Fin R → ℂ_[p] := fun i => τ (cyclotomicCharPow p σ (w i : ℤ))
    refine (hQ D _).mpr ⟨∑ s ∈ Φ.support, MvPolynomial.monomial s (τ (Φ.coeff s) * ∏ i, χ i ^ s i),
      fun s hs => ?_, fun v => ?_⟩
    · obtain ⟨s', hs', hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)]
      exact hΦs s' hs'
    · have e1 := hΦe ⟨ρ σ0 v, hu v⟩
      have hxi : ∀ i, x i ⟨ρ σ0 v, hu v⟩ = cyclotomicCharPow p σ (w i : ℤ) * (σ • x i v) :=
        fun i => (hx i).2.2 σ0 hσ v (hu v)
      simp only [dy] at e1 ⊢
      rw [map_mul, hτ, hτ, ← map_sub, e1, MvPolynomial.eval_eq', map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul, map_prod,
        mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hxi, map_pow, map_mul, ← hτ (σ • x i v),
        show σ⁻¹ • σ • x i v = x i v from inv_smul_smul σ (x i v), mul_pow]
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
