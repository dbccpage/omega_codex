import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.TwistedUniformWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.TraceStatements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.TwistedUniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.U1 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
  Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Classical

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {ρ : H0 →* MulAut F}

theorem trace_weight_projector_mul_conj_atEveryPrime (hyp : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ)
    {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] [TotallyDisconnectedSpace Ph] {g : ℕ} {gen : Fin g × Fin 2 → Ph}
    {pr : Ph →* F} {ρt : H0 →* MulAut Ph} {e : Multiplicative ℤ_[p] →* Ph}
    (hL : IsSpecialLift p ρ Ph g gen pr ρt e) (hT : GaloisSenOperatorTraceEqOneAtEveryPrime p) (hLf : LefschetzTraceEqTwo p)
    (hZ : ∀ d ∈ GaloisEigenclassElements p ρ, d = 1) (M : Subgroup F) (hMn : M.Normal) (hMo : IsOpen (M : Set F))
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M)]
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hTh : ThSpec p ρ M Th) (S : Finset ℤ) (h0 : (0 : ℤ) ∈ S)
    (h1 : (1 : ℤ) ∈ S) (hS : aeval Th (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0)
    (d : F) (hd : d ∉ M) (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hc : CSpecC p M d c) (j : ℤ) :
    LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S j) * c) =
      (if j = 0 then 1 else 0) + (if j = 1 then 1 else 0) := by
  have hZM : ∀ n ∈ M, d * n ∉ GaloisEigenclassElements p ρ := by
    intro n hn hz
    apply hd
    have h := hZ _ hz
    rw [mul_eq_one_iff_eq_inv] at h
    rw [h]
    exact M.inv_mem hn
  have hW : ∀ j : ℤ, j ≠ 0 → j ≠ 1 →
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S j) * c) = 0 := by
    intro j hj0 hj1
    obtain ⟨p1, p2, -⟩ := u1_proj p Th S j hS
    exact AbsoluteGrothendieck.SenOperatorClosedSurface.Top.galois_surfaceWeightTraceVanishing_holds_atEveryPrime p H0 F ρ hyp Ph g gen pr ρt e hL M hMn hMo j d Th c _ hj0 hj1
      hTh hc p1 p2 hZM
  have hsum : ∑ j ∈ S, aeval Th (u1_P p S j) = 1 := by
    rw [← map_sum, sum_lagrange_polynomial_eq_one p S ⟨0, h0⟩, map_one]
  have hThe : ∀ j : ℤ, Th * aeval Th (u1_P p S j) = (j : ℂ_[p]) • aeval Th (u1_P p S j) := by
    intro j
    obtain ⟨p1, -, -⟩ := u1_proj p Th S j hS
    have hE := u1_eproj p Th S j hS p1
    refine LinearMap.ext fun φ => ?_
    rw [Module.End.mul_apply, LinearMap.smul_apply]
    exact Module.End.mem_eigenspace_iff.1 (hE.map_mem φ)
  have hsub : ({0, 1} : Finset ℤ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpair : ∀ f : ℤ → ℂ_[p], (∀ j, j ≠ 0 → j ≠ 1 → f j = 0) → ∑ j ∈ S, f j = f 0 + f 1 := by
    intro f hf
    rw [← Finset.sum_subset hsub (fun x _ hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2), Finset.sum_pair zero_ne_one]
  have hTr : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (Th * c) =
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S 1) * c) := by
    have e1 : Th * c = ∑ j ∈ S, (j : ℂ_[p]) • (aeval Th (u1_P p S j) * c) := by
      conv_lhs => rw [← mul_one Th, ← hsum]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hThe j, smul_mul_assoc]
    rw [e1, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [hpair (fun j => (j : ℂ_[p]) * LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S j) * c))
      (fun j h0' h1' => by simp only [hW j h0' h1', mul_zero])]
    simp
  have hTr1 : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) c =
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S 0) * c) +
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S 1) * c) := by
    have e1 : c = ∑ j ∈ S, aeval Th (u1_P p S j) * c := by
      rw [← Finset.sum_mul, hsum, one_mul]
    conv_lhs => rw [e1]
    rw [map_sum]
    exact hpair _ hW
  have hT1 : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S 1) * c) = 1 := by
    rw [← hTr]
    exact hT H0 F ρ hyp Ph g gen pr ρt e hL M hMn hMo d Th c hTh hc hZM
  have hT0 : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S 0) * c) = 1 := by
    have h2 := hLf F hyp.2.2.1 hyp.2.2.2.1 M hMn hMo d c hd hc
    rw [hTr1, hT1] at h2
    linear_combination h2
  by_cases hj0 : j = 0
  · subst hj0; simp [hT0]
  · by_cases hj1 : j = 1
    · subst hj1; simp [hT1]
    · rw [hW j hj0 hj1]; simp [hj0, hj1]

end

theorem isotypicWeightMultiplicity_of_lefschetzTraceEqTwo_atEveryPrime (hU0 : U0coreAtEveryPrime p) (hT : GaloisSenOperatorTraceEqOneAtEveryPrime p) (hLf : LefschetzTraceEqTwo p) : IsotypicWeightMultiplicityAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hyp Ph _ _ _ _ _ _ g gen pr ρt e hL hNS
  obtain ⟨hZ, s, hsf, hss, hm⟩ := hU0 H0 F ρ hyp Ph g gen pr ρt e hL hNS
  refine ⟨s, hsf, hss, ?_⟩
  intro V M hVo hMo hMn hMV ψ hψ Th hTh k
  obtain ⟨hfdM, -, -, ⟨S0, hS0⟩, hC⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_main_atEveryPrime p H0 F ρ hyp M hMn hMo
  choose c' hc' using fun x => (hC x).1
  have hcom : ∀ x, Commute Th (c' x) := fun x => (hC x).2.2 Th (c' x) hTh (hc' x)
  have : Finite (V ⧸ M.subgroupOf V) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ V M hVo hMo
  let _ : Fintype (V ⧸ M.subgroupOf V) := Fintype.ofFinite _
  have hS : aeval Th (∏ j ∈ insert k (insert 0 (insert 1 S0)), (X - C (j : ℂ_[p]))) = 0 :=
    u1_kill p Th S0 _ (by intro x hx; simp [hx]) (hS0 Th hTh)
  obtain ⟨p1, -, ptr⟩ := u1_proj p Th _ k hS
  have hE := u1_eproj p Th _ k hS p1
  have hce : ∀ x, Commute (aeval Th (u1_P p (insert k (insert 0 (insert 1 S0))) k)) (c' x) :=
    fun x => u1_comm_aeval p Th (c' x) (hcom x) _
  have hcA : Commute (aeval Th (u1_P p (insert k (insert 0 (insert 1 S0))) k))
      (u1_avg p M V ψ c') := by
    unfold u1_avg
    exact (Commute.sum_right _ _ _ fun x _ => (hce _).smul_right _).smul_right _
  have key : (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ :
          Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) : ℂ_[p]) =
        (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p])⁻¹ * ∑ x : V ⧸ M.subgroupOf V,
          (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
            LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M)
              (aeval Th (u1_P p (insert k (insert 0 (insert 1 S0))) k) *
                c' ((Quotient.out x : V) : F)) := by
    rw [← u1_trace_inf p _ _ _ _ hE (u1_avg_proj p M V hMn ψ hψ c' hc') hcA]
    unfold u1_avg
    rw [mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  have hout : ∀ x : V ⧸ M.subgroupOf V, x ≠ 1 → ((Quotient.out x : V) : F) ∉ M := by
    intro x hx hmem
    apply hx
    rw [← QuotientGroup.out_eq' x]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hmem)
  have hoff : ∀ x : V ⧸ M.subgroupOf V, x ≠ 1 →
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M)
          (aeval Th (u1_P p (insert k (insert 0 (insert 1 S0))) k) * c' ((Quotient.out x : V) : F)) =
        (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) :=
    fun x hx => trace_weight_projector_mul_conj_atEveryPrime p hyp hL hT hLf hZ M hMn hMo Th hTh _ (by simp) (by simp) hS _
      (hout x hx) _ (hc' _) k
  have hone : (((Quotient.out (1 : V ⧸ M.subgroupOf V)) : V) : F) ∈ M := by
    have h := QuotientGroup.out_eq' (1 : V ⧸ M.subgroupOf V)
    exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h)
  have hon : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M)
      (aeval Th (u1_P p (insert k (insert 0 (insert 1 S0))) k) *
        c' ((Quotient.out (1 : V ⧸ M.subgroupOf V) : V) : F)) =
        (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p])) : ℂ_[p]) := by
    rw [conjPullback_eq_one_of_mem p M _ hone _ (hc' _), mul_one, ptr]
  have hψone : ψ (Quotient.out (1 : V ⧸ M.subgroupOf V)) = 1 := hψ _ hone
  have hchi : ∀ (w : V) (x : V ⧸ M.subgroupOf V),
      ψ (Quotient.out (x * (QuotientGroup.mk w : V ⧸ M.subgroupOf V))) =
        ψ (Quotient.out x) * ψ w := by
    intro w x
    rw [← map_mul]
    symm
    apply u1_chi_coset p M V ψ hψ
    have e1 : (QuotientGroup.mk (Quotient.out x * w) : V ⧸ M.subgroupOf V) =
        Quotient.out (x * (QuotientGroup.mk w : V ⧸ M.subgroupOf V)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    exact QuotientGroup.eq.1 e1
  have horth : ∑ x : V ⧸ M.subgroupOf V, (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) =
      if ψ = 1 then (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p]) else 0 := by
    split_ifs with hψ1
    · rw [hψ1]
      simp
    · obtain ⟨w, hw⟩ : ∃ w : V, ψ w ≠ 1 := by
        by_contra h
        push Not at h
        exact hψ1 (MonoidHom.ext fun w => by simpa using h w)
      have hre := Equiv.sum_comp (Equiv.mulRight (QuotientGroup.mk w : V ⧸ M.subgroupOf V))
        (fun x => (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]))
      simp only [Equiv.coe_mulRight, hchi w, mul_inv, Units.val_mul] at hre
      rw [← Finset.sum_mul] at hre
      have hne : (((ψ w)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ≠ 1 := by
        intro h
        apply hw
        rw [Units.val_eq_one, inv_eq_one] at h
        exact h
      have h3 : (∑ x : V ⧸ M.subgroupOf V, (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) *
          ((((ψ w)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) - 1) = 0 := by
        rw [mul_sub, mul_one, hre, sub_self]
      exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hne)
  have hsplit : ∑ x : V ⧸ M.subgroupOf V, (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M)
          (aeval Th (u1_P p (insert k (insert 0 (insert 1 S0))) k) * c' ((Quotient.out x : V) : F)) =
      (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p])) : ℂ_[p]) +
        ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)) *
          ((if ψ = 1 then (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p]) else 0) - 1) := by
    rw [← horth, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : V ⧸ M.subgroupOf V)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : V ⧸ M.subgroupOf V))]
    rw [hon, hψone, inv_one, Units.val_one, one_mul, add_sub_cancel_left, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hoff x (Finset.ne_of_mem_erase hx), mul_comm]
  rw [hsplit] at key
  have hcard : (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p]) = (M.relIndex V : ℂ_[p]) := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hidx : M.index = V.index * M.relIndex V := by
    rw [← Subgroup.relIndex_mul_index hMV, mul_comm]
  have hmk := hm M hMn hMo Th hTh k
  unfold AbsoluteGrothendieck.ProcyclicUniformWeights.mult at hmk
  rw [hmk, hidx, hcard] at key
  have hne : (M.relIndex V : ℂ_[p]) ≠ 0 := by
    rw [← hcard]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  apply Nat.cast_injective (R := ℂ_[p])
  rw [key]
  push_cast
  field_simp
  by_cases hψ1 : ψ = 1 <;> by_cases k0 : k = 0 <;> by_cases k1 : k = 1 <;>
    simp only [hψ1, k0, k1, if_true, if_false] <;> ring

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.TwistedUniformWeights
