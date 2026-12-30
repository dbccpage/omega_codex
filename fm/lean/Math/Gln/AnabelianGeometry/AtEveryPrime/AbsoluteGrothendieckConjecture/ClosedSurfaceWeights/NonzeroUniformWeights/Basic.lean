import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.NonzeroUniformWeights.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.U1
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Classical

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {ρ : H0 →* MulAut F}

theorem u1_th_atEveryPrime (hyp : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) (L : Subgroup F) (hL : IsOpen (L : Set F)) :
    FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p L) ∧
      (∀ T T', ThSpec p ρ L T → ThSpec p ρ L T' → T = T') ∧
      ∃ S : Finset ℤ, ∀ T, ThSpec p ρ L T → aeval T (∏ k ∈ S, (X - C (k : ℂ_[p]))) = 0 := by
  classical
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p L) := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd_atEveryPrime ρ hyp L hL
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_basis ρ hyp.2.2.2.2.2 L hL
  exact ⟨hfd, fun T T' h1 h2 => AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_unique ρ L bs w H hH hHH0 hK hw T T' h1 h2,
    ⟨Finset.univ.image w, fun T hT => AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_poly ρ L bs w H hH hHH0 hK hw T hT⟩⟩

theorem u1_side_atEveryPrime (hyp : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) (M L : Subgroup F) (hMo : IsOpen (M : Set F))
    (hMn : M.Normal) (hLo : IsOpen (L : Set F)) (hML : M ≤ L)
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M)] [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p L)]
    (ThM : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (ThL : Module.End ℂ_[p] (ContinuousPadicComplexHoms p L))
    (hThM : ThSpec p ρ M ThM) (hThL : ThSpec p ρ L ThL)
    (huL : ∀ T, ThSpec p ρ L T → T = ThL)
    (S : Finset ℤ) (hSL : aeval ThL (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0) (k : ℤ)
    (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hc' : ∀ x, CSpecC p M x (c' x))
    (hcom : ∀ x, Commute ThM (c' x)) :
    ∑ᶠ q ∈ {q : F ⧸ M | Quotient.out q ∈ L},
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval ThM (u1_P p S k) * c' (Quotient.out q)) =
      (M.relIndex L : ℂ_[p]) *
        (Module.finrank ℂ_[p] (Module.End.eigenspace ThL (k : ℂ_[p])) : ℂ_[p]) := by
  have hcomm := sen_operator_comp_restriction p ρ hyp.2.2.2.2.2 L M hML hMo ThL ThM hThL huL hThM
  have hpt : ∀ x, ThM (restrictContinuousHoms p hML x) = restrictContinuousHoms p hML (ThL x) := fun x =>
    LinearMap.congr_fun hcomm x
  have hc1 : CSpecC p L 1 1 := by
    intro φ x y hxy
    have : y = x := Subtype.ext (by rw [hxy]; group)
    rw [this]
    rfl
  have h := u1_sum p L M hLo hMo hMn hML 1 (fun z hz => by simpa using hz) 1 hc1 c' hc'
    (aeval ThM (u1_P p S k)) (aeval ThL (u1_P p S k))
    (fun μ => u1_aeval_res p (restrictContinuousHoms p hML) ThM ThL hpt _ μ)
    (fun n => u1_comm_aeval p ThM (c' n) (hcom n) _)
  simp only [inv_one, one_mul, mul_one] at h
  rw [h, (u1_proj p ThL S k hSL).2.2]

end

theorem u1_main_atEveryPrime : UniformNonzeroWeightsAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hyp V N hVo hNo hNV hZ ThV ThN hThV hThN k hk
  have hNc : IsClosed (N : Set F) := N.isClosed_of_isOpen hNo
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hNo
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hMo : IsOpen (N.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (N.normalCore_isClosed hNc)
  have hMn : N.normalCore.Normal := Subgroup.normalCore_normal N
  have hMN : N.normalCore ≤ N := N.normalCore_le
  have hMV : N.normalCore ≤ V := hMN.trans hNV
  obtain ⟨hfdM, ⟨ThM, hThM⟩, -, ⟨SM, hSM⟩, hC⟩ :=
    AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main_atEveryPrime p H0 F ρ hyp N.normalCore hMn hMo
  obtain ⟨hfdV, huV, SV, hSV⟩ := u1_th_atEveryPrime p hyp V hVo
  obtain ⟨hfdN, huN, SN, hSN⟩ := u1_th_atEveryPrime p hyp N hNo
  choose c' hc' using fun x => (hC x).1
  have hcom : ∀ x, Commute ThM (c' x) := fun x => (hC x).2.2 ThM (c' x) hThM (hc' x)
  have kM := u1_kill p ThM SM (SM ∪ SV ∪ SN) (by intro x hx; simp [hx]) (hSM ThM hThM)
  have kV := u1_kill p ThV SV (SM ∪ SV ∪ SN) (by intro x hx; simp [hx]) (hSV ThV hThV)
  have kN := u1_kill p ThN SN (SM ∪ SV ∪ SN) (by intro x hx; simp [hx]) (hSN ThN hThN)
  have eV := u1_side_atEveryPrime p hyp N.normalCore V hMo hMn hVo hMV ThM ThV hThM hThV
    (fun T hT => huV T ThV hT hThV) _ kV k c' hc' hcom
  have eN := u1_side_atEveryPrime p hyp N.normalCore N hMo hMn hNo hMN ThM ThN hThM hThN
    (fun T hT => huN T ThN hT hThN) _ kN k c' hc' hcom
  obtain ⟨h1, h2, -⟩ := u1_proj p ThM (SM ∪ SV ∪ SN) k kM
  have hsame : ∑ᶠ q ∈ {q : F ⧸ N.normalCore | Quotient.out q ∈ V},
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N.normalCore)
          (aeval ThM (u1_P p (SM ∪ SV ∪ SN) k) * c' (Quotient.out q)) =
      ∑ᶠ q ∈ {q : F ⧸ N.normalCore | Quotient.out q ∈ N},
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N.normalCore)
          (aeval ThM (u1_P p (SM ∪ SV ∪ SN) k) * c' (Quotient.out q)) := by
    apply finsum_mem_inter_support_eq'
    intro q hq
    refine ⟨fun hqV => ?_, fun hqN => hNV hqN⟩
    by_contra hqN
    apply hq
    refine AbsoluteGrothendieck.SenOperatorFreeProP.Top.galois_weightSpaceTraceVanishing_holds_atEveryPrime p H0 F ρ hyp N.normalCore hMn hMo k (Quotient.out q) ThM
      (c' _) _ hk hThM (hc' _) h1 h2 ?_
    intro m hm hZm
    apply hqN
    have h3 := hZ _ hZm (V.mul_mem hqV (hMV hm))
    simpa using N.mul_mem h3 (N.inv_mem (hMN hm))
  rw [hsame, eN] at eV
  have hidx := Subgroup.relIndex_mul_relIndex N.normalCore N V hMN hNV
  have hne : N.normalCore.relIndex N ≠ 0 := by
    have : Finite (N ⧸ N.normalCore.subgroupOf N) :=
      AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ N N.normalCore hNo hMo
    exact Subgroup.index_ne_zero_of_finite
  have e2 : N.normalCore.relIndex N * Module.finrank ℂ_[p] (Module.End.eigenspace ThN (k : ℂ_[p])) =
      N.normalCore.relIndex V * Module.finrank ℂ_[p] (Module.End.eigenspace ThV (k : ℂ_[p])) := by
    exact_mod_cast eV
  rw [← hidx, mul_assoc] at e2
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) e2

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.U1
