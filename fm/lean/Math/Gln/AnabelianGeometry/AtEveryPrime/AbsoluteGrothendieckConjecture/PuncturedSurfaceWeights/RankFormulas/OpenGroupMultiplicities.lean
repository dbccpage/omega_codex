import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.OpenGroupMultiplicities
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.NonzeroUniformWeights.Basic


namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

theorem sum_mult_eq_finrank_atEveryPrime (hyp : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) (N : Subgroup F) (hN : IsOpen (N : Set F))
    (T : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hT : ThSpec p ρ N T) :
    ∃ S : Finset ℤ, (∀ k ∉ S, mult p N T k = 0) ∧
      ∑ k ∈ S, mult p N T k = Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p N) := by
  classical
  obtain ⟨hfd, -, S0, hS0⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.U1.u1_th_atEveryPrime p hyp N hN
  let S : Finset ℤ := insert 0 S0
  have kS := AbsoluteGrothendieck.ProcyclicUniformWeights.U1.u1_kill p T S0 S (Finset.subset_insert _ _) (hS0 T hT)
  refine ⟨S, fun k hk => ?_, ?_⟩
  · rw [mult, Submodule.finrank_eq_zero, eq_bot_iff]
    intro φ hφ
    rw [Module.End.mem_eigenspace_iff] at hφ
    have h1 := congrArg (fun A : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N) => A φ) kS
    simp only [LinearMap.zero_apply] at h1
    rw [AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.aeval_apply_eq_eval_smul_of_eigenvector₄ T _ φ hφ] at h1
    rcases smul_eq_zero.1 h1 with h | h
    · exfalso
      rw [Polynomial.eval_prod] at h
      obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 h
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj0
      have : k = j := by exact_mod_cast hj0
      exact hk (this ▸ hj)
    · simp [h]
  · have hne : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
    let s : Finset ℂ_[p] := S.image fun j : ℤ => (j : ℂ_[p])
    have hP : ∀ k ∈ S, AbsoluteGrothendieck.ProcyclicUniformWeights.U1.u1_P p S k = Lagrange.basis s id (k : ℂ_[p]) := by
      intro k hk
      rw [AbsoluteGrothendieck.ProcyclicUniformWeights.U1.u1_P, Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ hk)]
    have hsum : ∑ k ∈ S, AbsoluteGrothendieck.ProcyclicUniformWeights.U1.u1_P p S k = 1 := by
      rw [Finset.sum_congr rfl hP]
      rw [← Finset.sum_image (f := fun c : ℂ_[p] => Lagrange.basis s id c)
        (fun a _ b _ hab => Int.cast_injective hab)]
      exact Lagrange.sum_basis (Set.injOn_id _) (hne.image _)
    have ht := congrArg (fun q => LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (aeval T q)) hsum
    simp only [map_sum, map_one, LinearMap.trace_one] at ht
    rw [Finset.sum_congr rfl (fun k _ => (AbsoluteGrothendieck.ProcyclicUniformWeights.U1.u1_proj p T S k kS).2.2)] at ht
    exact_mod_cast ht

theorem uniformWeightsOpenGroups_of_riemannHurwitzFree_atEveryPrime (hRHF : RiemannHurwitzFree p) (hyp : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) {n : ℕ} (x : Fin n → F)
    (hZ : GaloisEigenclassElements p ρ ⊆ Cusp x) : UniformWeightsOpenGroups p H0 F ρ x := by
  classical
  intro V N hVo hNo hNV hcusp ThV ThN hThV hThN k
  have hZVN : ∀ d ∈ GaloisEigenclassElements p ρ, d ∈ V → d ∈ N := fun d hd hdV => hcusp d (hZ hd) hdV
  have hU := AbsoluteGrothendieck.ProcyclicUniformWeights.U1.u1_main_atEveryPrime p H0 F ρ hyp V N hVo hNo hNV hZVN ThV ThN hThV hThN
  by_cases hk : k = 0
  swap
  · simp only [hk, if_false, add_zero]
    exact hU k hk
  subst hk
  simp only [if_true]
  obtain ⟨SN, hSN0, hSN⟩ := sum_mult_eq_finrank_atEveryPrime p hyp N hNo ThN hThN
  obtain ⟨SV, hSV0, hSV⟩ := sum_mult_eq_finrank_atEveryPrime p hyp V hVo ThV hThV
  let S : Finset ℤ := insert 0 (SN ∪ SV)
  have eN : ∑ k ∈ S, mult p N ThN k = Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p N) := by
    rw [← hSN]; symm
    exact Finset.sum_subset (fun k hk => by simp [S, hk]) (fun k _ hk => hSN0 k hk)
  have eV : ∑ k ∈ S, mult p V ThV k = Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p V) := by
    rw [← hSV]; symm
    exact Finset.sum_subset (fun k hk => by simp [S, hk]) (fun k _ hk => hSV0 k hk)
  have h0S : (0 : ℤ) ∈ S := Finset.mem_insert_self _ _
  rw [← Finset.add_sum_erase S _ h0S] at eN eV
  have hrest : ∑ k ∈ S.erase 0, mult p N ThN k = N.relIndex V * ∑ k ∈ S.erase 0, mult p V ThV k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k hk => hU k (Finset.ne_of_mem_erase hk))
  have hP : ProP p F := hyp.2.2.1
  have hFr : IsFreeProP p (⊤ : Subgroup F) := hyp.2.2.2.1
  have rN := hRHF F hP hFr N hNo
  have rV := hRHF F hP hFr V hVo
  have hidx : N.relIndex V * V.index = N.index := Subgroup.relIndex_mul_index hNV
  rw [← hidx] at rN
  rw [← eN, hrest] at rN
  rw [← eV] at rV
  set r := N.relIndex V
  set i := V.index
  set d := Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F))
  set a := ∑ k ∈ S.erase 0, mult p V ThV k
  zify at rN rV ⊢
  linear_combination rN - (r : ℤ) * rV

end

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas
