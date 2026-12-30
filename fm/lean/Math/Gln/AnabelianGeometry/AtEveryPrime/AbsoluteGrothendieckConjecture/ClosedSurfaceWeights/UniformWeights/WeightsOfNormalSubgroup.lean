import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightsOfNormalSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.U1 Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Classical

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {ρ : H0 →* MulAut F}

theorem senOperator_unique_and_aeval_prod_eq_zero_atEveryPrime (hyp : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (L : Subgroup F) (hL : IsOpen (L : Set F)) :
    FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p L) ∧
      (∀ T T', ThSpec p ρ L T → ThSpec p ρ L T' → T = T') ∧
      ∃ S : Finset ℤ, ∀ T, ThSpec p ρ L T → aeval T (∏ k ∈ S, (X - C (k : ℂ_[p]))) = 0 := by
  classical
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p L) := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd_atEveryPrime ρ hyp L hL
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_basis ρ hyp.2.2.2.2.2 L hL
  exact ⟨hfd, fun T T' h1 h2 => AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_unique ρ L bs w H hH hHH0 hK hw T T' h1 h2,
    ⟨Finset.univ.image w, fun T hT => AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_poly ρ L bs w H hH hHH0 hK hw T hT⟩⟩

end

theorem weightMultiplicityIndexMul_holds_atEveryPrime : weightMultiplicityIndexMulAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hyp Ph _ _ _ _ _ _ g gen pr ρt e hL N hNn hNo hZ ThN ThT hThN hThT k hk hk1
  have hTo : IsOpen ((⊤ : Subgroup F) : Set F) := by simp
  obtain ⟨hfdN, huN, SN, hSN⟩ := senOperator_unique_and_aeval_prod_eq_zero_atEveryPrime p hyp N hNo
  obtain ⟨hfdT, huT, ST, hST⟩ := senOperator_unique_and_aeval_prod_eq_zero_atEveryPrime p hyp ⊤ hTo
  obtain ⟨-, -, -, -, hC⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_main_atEveryPrime p H0 F ρ hyp N hNn hNo
  choose c' hc' using fun x => (hC x).1
  have hcom : ∀ x, Commute ThN (c' x) := fun x => (hC x).2.2 ThN (c' x) hThN (hc' x)
  have kN := u1_kill p ThN SN (SN ∪ ST) (by intro x hx; simp [hx]) (hSN ThN hThN)
  have kT := u1_kill p ThT ST (SN ∪ ST) (by intro x hx; simp [hx]) (hST ThT hThT)
  have eT := finsum_trace_cosets_eq_index_mul_mult p hyp.2.2.2.2.2 N ⊤ hNo hNn hTo le_top ThN ThT hThN hThT
    (fun T hT => huT T ThT hT hThT) _ kT k c' hc' hcom
  have eN := finsum_trace_cosets_eq_index_mul_mult p hyp.2.2.2.2.2 N N hNo hNn hNo le_rfl ThN ThN hThN hThN
    (fun T hT => huN T ThN hT hThN) _ kN k c' hc' hcom
  obtain ⟨h1, h2, -⟩ := u1_proj p ThN (SN ∪ ST) k kN
  have hsame : ∑ᶠ q ∈ {q : F ⧸ N | Quotient.out q ∈ (⊤ : Subgroup F)},
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N)
          (aeval ThN (u1_P p (SN ∪ ST) k) * c' (Quotient.out q)) =
      ∑ᶠ q ∈ {q : F ⧸ N | Quotient.out q ∈ N},
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N)
          (aeval ThN (u1_P p (SN ∪ ST) k) * c' (Quotient.out q)) := by
    apply finsum_mem_inter_support_eq'
    intro q hq
    refine ⟨fun _ => ?_, fun _ => Subgroup.mem_top _⟩
    by_contra hqN
    apply hq
    refine AbsoluteGrothendieck.SenOperatorClosedSurface.Top.galois_surfaceWeightTraceVanishing_holds_atEveryPrime p H0 F ρ hyp Ph g gen pr ρt e hL N hNn hNo k (Quotient.out q) ThN
      (c' _) _ hk hk1 hThN (hc' _) h1 h2 ?_
    intro m hm hZm
    apply hqN
    have h3 := hZ _ hZm
    simpa using N.mul_mem h3 (N.inv_mem hm)
  rw [hsame, eN, Subgroup.relIndex_self, Subgroup.relIndex_top_right] at eT
  have e2 : Module.finrank ℂ_[p] (Module.End.eigenspace ThN (k : ℂ_[p])) =
      N.index * Module.finrank ℂ_[p] (Module.End.eigenspace ThT (k : ℂ_[p])) := by
    have := eT
    rw [Nat.cast_one, one_mul] at this
    exact_mod_cast this
  exact e2

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
