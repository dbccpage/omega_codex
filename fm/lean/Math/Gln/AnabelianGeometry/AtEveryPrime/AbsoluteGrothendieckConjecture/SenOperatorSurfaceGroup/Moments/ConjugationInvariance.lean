import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Moments.ConjugationInvariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Moments.Distribution

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments
open AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {ρ : H0 →* MulAut F}

theorem mom_conj_atEveryPrime (hTH : SurfaceSenOperatorExistsAtEveryPrime p) (hyp : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (N : Subgroup F) (hn : N.Normal)
    (hN : IsOpen (N : Set F)) (j : ℕ) (g x : F) :
    cosetMoment p ρ j N (g * x * g⁻¹) = cosetMoment p ρ j N x := by
  haveI := finiteDimensional_continuousHoms_of_isOpen₂_atEveryPrime p hTH hyp N hn hN
  have hs := conjOp_spec_of_isOpen_atEveryPrime p hTH hyp N hn hN
  have h1 : ConjOp p N x * ConjOp p N g = ConjOp p N (g * x) :=
    surface_conjPullback_mul_conjPullback p N hn x g _ _ _ (hs x) (hs g) (hs (g * x))
  have h2 : ConjOp p N g⁻¹ * ConjOp p N (g * x) = ConjOp p N (g * x * g⁻¹) :=
    surface_conjPullback_mul_conjPullback p N hn g⁻¹ (g * x) _ _ _ (hs _) (hs _) (hs _)
  have h3 : ConjOp p N g * ConjOp p N g⁻¹ = 1 := by
    rw [surface_conjPullback_mul_conjPullback p N hn g g⁻¹ _ _ _ (hs g) (hs g⁻¹) (hs (g⁻¹ * g))]
    exact surface_conjPullback_eq_one_of_mem p N _ (by rw [inv_mul_cancel]; exact N.one_mem) _ (hs _)
  have hcom : SenOp p ρ N ^ j * ConjOp p N g⁻¹ = ConjOp p N g⁻¹ * SenOp p ρ N ^ j :=
    (commute_senOp_pow_conjOp₂_atEveryPrime p hTH hyp N hn hN j g⁻¹).eq
  unfold cosetMoment
  congr 1
  rw [← h2, ← h1]
  calc LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N)
        (SenOp p ρ N ^ j * (ConjOp p N g⁻¹ * (ConjOp p N x * ConjOp p N g)))
      = LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N)
        (ConjOp p N g⁻¹ * (SenOp p ρ N ^ j * ConjOp p N x * ConjOp p N g)) := by
        rw [← mul_assoc, hcom]
        simp only [mul_assoc]
    _ = LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N)
        (SenOp p ρ N ^ j * ConjOp p N x * ConjOp p N g * ConjOp p N g⁻¹) :=
        LinearMap.trace_mul_comm _ _ _
    _ = LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (SenOp p ρ N ^ j * ConjOp p N x) := by
        rw [mul_assoc, h3, mul_one]

end

theorem inv_main_atEveryPrime (hTH : SurfaceSenOperatorExistsAtEveryPrime p) : SurfaceMomentInvarianceAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hyp j Q hQ g f f' hff'
  classical
  have hff : ∀ x, f' x = f (g * x * g⁻¹) := hff'
  obtain ⟨hNo, hNn, hNf⟩ := constancySubgroup_spec₂ p f
  haveI : Finite (F ⧸ constancySubgroup₃ p f) := Subgroup.quotient_finite_of_isOpen _ hNo
  letI : Fintype (F ⧸ constancySubgroup₃ p f) := Fintype.ofFinite _
  have hcoset : ∀ x, ∀ k ∈ constancySubgroup₃ p f, f (x * k) = f x := fun x k hk =>
    (hNf x (x * k) (by simpa using hk)).symm
  have hf'c : ∀ x, ∀ k ∈ constancySubgroup₃ p f, f' (x * k) = f' x := by
    intro x k hk
    rw [hff, hff]
    have e : g * (x * k) * g⁻¹ = (g * x * g⁻¹) * (g * k * g⁻¹) := by group
    rw [e, hcoset _ _ (hNn.conj_mem k hk g)]
  have hind : ∀ a : F, Q (AbsoluteGrothendieck.SecondMomentModules.TraceDistributionInvariance.openCosetIndicator p (constancySubgroup₃ p f) hNo a) = cosetMoment p ρ j (constancySubgroup₃ p f) a :=
    fun a => hQ _ hNn hNo a _ (AbsoluteGrothendieck.SecondMomentModules.TraceDistributionInvariance.isInd_openCosetIndicator p (constancySubgroup₃ p f) hNo a)
  rw [AbsoluteGrothendieck.SecondMomentModules.TraceDistributionInvariance.distribution_eq_sum_openCosetIndicator p Q _ hNo f' hf'c, AbsoluteGrothendieck.SecondMomentModules.TraceDistributionInvariance.distribution_eq_sum_openCosetIndicator p Q _ hNo f hcoset]
  simp only [hind]
  let e : F ⧸ constancySubgroup₃ p f → F ⧸ constancySubgroup₃ p f := fun q => ((g * Quotient.out q * g⁻¹ : F) : F ⧸ constancySubgroup₃ p f)
  have he : Function.Injective e := by
    intro a b hab
    have h1 := QuotientGroup.eq.1 hab
    have h2 : (Quotient.out a)⁻¹ * Quotient.out b ∈ constancySubgroup₃ p f := by
      have e2 : (Quotient.out a)⁻¹ * Quotient.out b =
          g⁻¹ * ((g * Quotient.out a * g⁻¹)⁻¹ * (g * Quotient.out b * g⁻¹)) * g⁻¹⁻¹ := by group
      rw [e2]
      exact hNn.conj_mem _ h1 g⁻¹
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b]
    exact QuotientGroup.eq.2 h2
  have hbij : Function.Bijective e := Finite.injective_iff_bijective.1 he
  refine Fintype.sum_bijective e hbij _ _ (fun q => ?_)
  have hq : (g * Quotient.out q * g⁻¹)⁻¹ * Quotient.out (e q) ∈ constancySubgroup₃ p f :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (e q)).symm
  rw [hff, hNf _ _ hq, ← mom_eq_of_inv_mul_mem_atEveryPrime p hTH hyp _ hNn hNo j _ _ hq,
    mom_conj_atEveryPrime p hTH hyp _ hNn hNo j g _]

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments
