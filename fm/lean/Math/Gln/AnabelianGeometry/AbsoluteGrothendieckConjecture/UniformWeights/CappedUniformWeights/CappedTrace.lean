import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedUniformWeights.ConjugationTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedUniformWeights.TraceFactorization
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedUniformWeights.PullbackImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.TwistedUniformWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Multiplicities
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Main

namespace AbsoluteGrothendieck.UniformWeights.CapU
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open AbsoluteGrothendieck.ProcyclicUniformWeights.U1 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {ρ : H0 →* MulAut F} {ρ' : H0 →* MulAut E}
  {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} {π : F →* E}

theorem map_cusp_eq_one₂ (hπ : Continuous π)
    (hker : ∀ z : F, π z = 1 ↔ z ∈ (Subgroup.normalClosure (Set.range x)).topologicalClosure) :
    ∀ z ∈ Cusp x, π z = 1 := by
  rintro z ⟨c0, t, hz⟩
  have hle : Cyc (t * x c0 * t⁻¹) ≤ π.ker := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ?_) ?_
    · rw [MonoidHom.mem_ker, map_mul, map_mul, (hker _).2 (Subgroup.le_topologicalClosure _
        (Subgroup.subset_normalClosure ⟨c0, rfl⟩)), mul_one, map_inv, mul_inv_cancel]
    · exact isClosed_singleton.preimage hπ
  exact hle hz

theorem trace_weightProjector_mul_conj_capped (hMH : MarkedGaloisHypotheses p H0 F ρ α β x) (hZ : GaloisEigenclassElements p ρ ⊆ Cusp x) (hGS : GalHypS p H0 E ρ')
    (hπ : Continuous π) (hs : Function.Surjective π) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z))
    (hker : ∀ z : F, π z = 1 ↔ z ∈ (Subgroup.normalClosure (Set.range x)).topologicalClosure)
    (M : Subgroup E) (hMn : M.Normal) (hMo : IsOpen (M : Set E)) [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M)]
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hTh : ThSpec p ρ' M Th) (S : Finset ℤ) (h0 : (0 : ℤ) ∈ S)
    (h1 : (1 : ℤ) ∈ S) (hS : aeval Th (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0)
    (hSF : ∀ T, ThSpec p ρ (M.comap π) T → aeval T (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0)
    (d : E) (hd : d ∉ M) (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hc : CSpecC p M d c) (j : ℤ) :
    LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S j) * c) =
      (if j = 0 then 1 else 0) + (if j = 1 then 1 else 0) := by
  classical
  set N := M.comap π with hNdef
  have hN : ∀ u : F, u ∈ N ↔ π u ∈ M := fun u => Iff.rfl
  have hNo : IsOpen (N : Set F) := hMo.preimage hπ
  have hNn : N.Normal := hMn.comap π
  obtain ⟨hfdN, ⟨ThF, hThF⟩, -, -, hCF⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p H0 F ρ hMH.1 N hNn hNo
  obtain ⟨d', rfl⟩ := hs d
  obtain ⟨c', hc'⟩ := (hCF d').1
  have hSF' := hSF ThF hThF
  have hι : Function.Injective (continuousHomPullback p π hπ M N hN) := continuousHomPullback_injective p hs
  have hιT : ∀ φ, ThF (continuousHomPullback p π hπ M N hN φ) = continuousHomPullback p π hπ M N hN (Th φ) := fun φ =>
    (iota_Th p hGS.2.2.2.2.2 he hMo Th ThF hTh hThF φ).symm
  have hιc : ∀ φ, c' (continuousHomPullback p π hπ M N hN φ) = continuousHomPullback p π hπ M N hN (c φ) := fun φ =>
    (iota_c p hMn hNn (π d') d' rfl c c' hc hc' φ).symm
  have hZN : ∀ m ∈ N, d' * m ∉ GaloisEigenclassElements p ρ := by
    intro m hm hz
    apply hd
    have h1 := map_cusp_eq_one₂ hπ hker (d' * m) (hZ hz)
    rw [map_mul, mul_eq_one_iff_eq_inv] at h1
    rw [h1]
    exact M.inv_mem hm
  have htr : ∀ i : ℤ, i ≠ 1 → LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S i) * c) =
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (aeval ThF (u1_P p S i) * c') := by
    intro i hi
    obtain ⟨p1, -, -⟩ := u1_proj p ThF S i hSF'
    have hE := u1_eproj p ThF S i hSF' p1
    refine trace_eq_of_range_le_of_comm p (continuousHomPullback p π hπ M N hN) hι _ _ (fun a => ?_) (fun b => ?_)
    · rw [Module.End.mul_apply, Module.End.mul_apply, hιc, u1_aeval_res p _ ThF Th hιT]
    · obtain ⟨φ, hφ⟩ := mem_range_continuousHomPullback p hs hMo x hker _
        ((AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.eigenspace_le_cappedHom_and_sup_eq_top p hMH N hNo ThF hThF).1 i hi (hE.map_mem (c' b)))
      exact LinearMap.mem_range.2 ⟨φ, hφ⟩
  have hW : ∀ i : ℤ, i ≠ 0 → LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (aeval ThF (u1_P p S i) * c') = 0 := by
    intro i hi
    obtain ⟨p1, p2, -⟩ := u1_proj p ThF S i hSF'
    exact AbsoluteGrothendieck.SenOperatorFreeProP.Top.galois_weightSpaceTraceVanishing_holds p H0 F ρ hMH.1 N hNn hNo i d' ThF c' _ hi hThF hc' p1 p2 hZN
  have hF1 : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) c' = 1 :=
    trace_conj_eq_one_of_free p hMH.1.2.2.1 hMH.1.2.2.2.1 N hNn hNo d' c' (fun h => hd h) hc'
  have hsumF : ∑ i ∈ S, aeval ThF (u1_P p S i) = 1 := by
    rw [← map_sum, sum_lagrange_polynomial_eq_one p S ⟨0, h0⟩, map_one]
  have hsumE : ∑ i ∈ S, aeval Th (u1_P p S i) = 1 := by
    rw [← map_sum, sum_lagrange_polynomial_eq_one p S ⟨0, h0⟩, map_one]
  have hB0 : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (aeval ThF (u1_P p S 0) * c') = 1 := by
    have e1 : c' = ∑ i ∈ S, aeval ThF (u1_P p S i) * c' := by rw [← Finset.sum_mul, hsumF, one_mul]
    have e2 := congrArg (LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N)) e1
    rw [map_sum, ← Finset.add_sum_erase S _ h0,
      Finset.sum_eq_zero (fun i hi => hW i (Finset.ne_of_mem_erase hi)), add_zero, hF1] at e2
    exact e2.symm
  have hA : ∀ i : ℤ, i ≠ 0 → i ≠ 1 →
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S i) * c) = 0 :=
    fun i h0' h1' => (htr i h1').trans (hW i h0')
  have hA0 : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S 0) * c) = 1 :=
    (htr 0 (by norm_num)).trans hB0
  have hsub : ({0, 1} : Finset ℤ) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hpair : ∀ f : ℤ → ℂ_[p], (∀ i, i ≠ 0 → i ≠ 1 → f i = 0) → ∑ i ∈ S, f i = f 0 + f 1 := by
    intro f hf
    rw [← Finset.sum_subset hsub (fun y _ hy => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      exact hf y hy.1 hy.2), Finset.sum_pair zero_ne_one]
  have hTr1 : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) c =
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S 0) * c) +
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S 1) * c) := by
    have e1 : c = ∑ i ∈ S, aeval Th (u1_P p S i) * c := by
      rw [← Finset.sum_mul, hsumE, one_mul]
    conv_lhs => rw [e1]
    rw [map_sum]
    exact hpair _ hA
  have hLf := AbsoluteGrothendieck.ProcyclicUniformWeights.Top.lefschetzTraceEqTwo_holds p E hGS.2.2.1 hGS.2.2.2.1 M hMn hMo (π d') c hd hc
  have hA1 : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S 1) * c) = 1 := by
    rw [hTr1, hA0] at hLf
    linear_combination hLf
  by_cases hj0 : j = 0
  · subst hj0; simp [hA0]
  · by_cases hj1 : j = 1
    · subst hj1; simp [hA1]
    · rw [hA j hj0 hj1]; simp [hj0, hj1]

end
end
end AbsoluteGrothendieck.UniformWeights.CapU
