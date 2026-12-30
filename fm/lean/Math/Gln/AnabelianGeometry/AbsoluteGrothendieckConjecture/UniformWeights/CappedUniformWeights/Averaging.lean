import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedUniformWeights.CappedTrace

namespace AbsoluteGrothendieck.UniformWeights.CapU
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open AbsoluteGrothendieck.ProcyclicUniformWeights.U1 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ Classical

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {ρ : H0 →* MulAut F} {ρ' : H0 →* MulAut E}
  {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} {π : F →* E}

theorem key_identity_finrank_eigenspace (hMH : MarkedGaloisHypotheses p H0 F ρ α β x) (hZ : GaloisEigenclassElements p ρ ⊆ Cusp x) (hGS : GalHypS p H0 E ρ')
    (hπ : Continuous π) (hs : Function.Surjective π) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z))
    (hker : ∀ z : F, π z = 1 ↔ z ∈ (Subgroup.normalClosure (Set.range x)).topologicalClosure)
    (V M : Subgroup E) (hVo : IsOpen (V : Set E)) (hMo : IsOpen (M : Set E)) (hMn : M.Normal)
    (hMV : M ≤ V) (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : E) ∈ M → ψ m = 1)
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hTh : ThSpec p ρ' M Th) (k : ℤ) :
    (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ :
        Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) : ℂ_[p]) * (M.relIndex V : ℂ_[p]) =
      (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p])) : ℂ_[p]) +
        ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)) *
          ((if ψ = 1 then (M.relIndex V : ℂ_[p]) else 0) - 1) := by
  obtain ⟨hfdM, -, -, ⟨S0, hS0⟩, hC⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_main p H0 E ρ' hGS M hMn hMo
  obtain ⟨-, -, -, ⟨SF, hSF⟩, -⟩ :=
    AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p H0 F ρ hMH.1 (M.comap π) (hMn.comap π) (hMo.preimage hπ)
  choose c' hc' using fun y => (hC y).1
  have hcom : ∀ y, Commute Th (c' y) := fun y => (hC y).2.2 Th (c' y) hTh (hc' y)
  have : Finite (V ⧸ M.subgroupOf V) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ V M hVo hMo
  let _ : Fintype (V ⧸ M.subgroupOf V) := Fintype.ofFinite _
  set S := insert k (insert 0 (insert 1 (S0 ∪ SF))) with hSdef
  have hS : aeval Th (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0 :=
    u1_kill p Th S0 _ (by intro y hy; simp [hSdef, hy]) (hS0 Th hTh)
  have hSF' : ∀ T, ThSpec p ρ (M.comap π) T → aeval T (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0 :=
    fun T hT => u1_kill p T SF _ (by intro y hy; simp [hSdef, hy]) (hSF T hT)
  obtain ⟨p1, -, ptr⟩ := u1_proj p Th _ k hS
  have hE := u1_eproj p Th _ k hS p1
  have hce : ∀ y, Commute (aeval Th (u1_P p S k)) (c' y) :=
    fun y => u1_comm_aeval p Th (c' y) (hcom y) _
  have hcA : Commute (aeval Th (u1_P p S k)) (u1_avg p M V ψ c') := by
    unfold u1_avg
    exact (Commute.sum_right _ _ _ fun y _ => (hce _).smul_right _).smul_right _
  have key : (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ :
          Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) : ℂ_[p]) =
        (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p])⁻¹ * ∑ y : V ⧸ M.subgroupOf V,
          (((ψ (Quotient.out y))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
            LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M)
              (aeval Th (u1_P p S k) * c' ((Quotient.out y : V) : E)) := by
    rw [← u1_trace_inf p _ _ _ _ hE (u1_avg_proj p M V hMn ψ hψ c' hc') hcA]
    unfold u1_avg
    rw [mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  have hout : ∀ y : V ⧸ M.subgroupOf V, y ≠ 1 → ((Quotient.out y : V) : E) ∉ M := by
    intro y hy hmem
    apply hy
    rw [← QuotientGroup.out_eq' y]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hmem)
  have hoff : ∀ y : V ⧸ M.subgroupOf V, y ≠ 1 →
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M)
          (aeval Th (u1_P p S k) * c' ((Quotient.out y : V) : E)) =
        (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) :=
    fun y hy => trace_weightProjector_mul_conj_capped p hMH hZ hGS hπ hs he hker M hMn hMo Th hTh S (by simp [hSdef])
      (by simp [hSdef]) hS hSF' _ (hout y hy) _ (hc' _) k
  have hone : (((Quotient.out (1 : V ⧸ M.subgroupOf V)) : V) : E) ∈ M := by
    have h := QuotientGroup.out_eq' (1 : V ⧸ M.subgroupOf V)
    exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h)
  have hon : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M)
      (aeval Th (u1_P p S k) * c' ((Quotient.out (1 : V ⧸ M.subgroupOf V) : V) : E)) =
        (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p])) : ℂ_[p]) := by
    rw [AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments.conjPullback_eq_one_of_mem p M _ hone _ (hc' _), mul_one, ptr]
  have hψone : ψ (Quotient.out (1 : V ⧸ M.subgroupOf V)) = 1 := hψ _ hone
  have hchi : ∀ (w : V) (y : V ⧸ M.subgroupOf V),
      ψ (Quotient.out (y * (QuotientGroup.mk w : V ⧸ M.subgroupOf V))) =
        ψ (Quotient.out y) * ψ w := by
    intro w y
    rw [← map_mul]
    symm
    apply u1_chi_coset p M V ψ hψ
    have e1 : (QuotientGroup.mk (Quotient.out y * w) : V ⧸ M.subgroupOf V) =
        Quotient.out (y * (QuotientGroup.mk w : V ⧸ M.subgroupOf V)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    exact QuotientGroup.eq.1 e1
  have horth : ∑ y : V ⧸ M.subgroupOf V, (((ψ (Quotient.out y))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) =
      if ψ = 1 then (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p]) else 0 := by
    split_ifs with hψ1
    · rw [hψ1]
      simp
    · obtain ⟨w, hw⟩ : ∃ w : V, ψ w ≠ 1 := by
        by_contra h
        push Not at h
        exact hψ1 (MonoidHom.ext fun w => by simpa using h w)
      have hre := Equiv.sum_comp (Equiv.mulRight (QuotientGroup.mk w : V ⧸ M.subgroupOf V))
        (fun y => (((ψ (Quotient.out y))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]))
      simp only [Equiv.coe_mulRight, hchi w, mul_inv, Units.val_mul] at hre
      rw [← Finset.sum_mul] at hre
      have hne : (((ψ w)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ≠ 1 := by
        intro h
        apply hw
        rw [Units.val_eq_one, inv_eq_one] at h
        exact h
      have h3 : (∑ y : V ⧸ M.subgroupOf V, (((ψ (Quotient.out y))⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) *
          ((((ψ w)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) - 1) = 0 := by
        rw [mul_sub, mul_one, hre, sub_self]
      exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hne)
  have hsplit : ∑ y : V ⧸ M.subgroupOf V, (((ψ (Quotient.out y))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M)
          (aeval Th (u1_P p S k) * c' ((Quotient.out y : V) : E)) =
      (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p])) : ℂ_[p]) +
        ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)) *
          ((if ψ = 1 then (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p]) else 0) - 1) := by
    rw [← horth, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : V ⧸ M.subgroupOf V)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : V ⧸ M.subgroupOf V))]
    rw [hon, hψone, inv_one, Units.val_one, one_mul, add_sub_cancel_left, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hoff y (Finset.ne_of_mem_erase hy), mul_comm]
  rw [hsplit] at key
  have hcard : (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p]) = (M.relIndex V : ℂ_[p]) := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [hcard] at key
  have hne : (M.relIndex V : ℂ_[p]) ≠ 0 := by
    rw [← hcard]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [key, mul_comm, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end
end
end AbsoluteGrothendieck.UniformWeights.CapU
