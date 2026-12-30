import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Moments.RestrictionCompatibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Existence.LocallyConstant

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments
open AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Facts
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {ρ : H0 →* MulAut F}

theorem finiteDimensional_continuousHoms_of_isOpen₂ (hTH : SurfaceSenOperatorExists p) (hyp : GalHypS p H0 F ρ) (N : Subgroup F) (hn : N.Normal)
    (hN : IsOpen (N : Set F)) : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) :=
  (hTH H0 F ρ hyp N hn hN).1

theorem senOp_spec_of_isOpen (hTH : SurfaceSenOperatorExists p) (hyp : GalHypS p H0 F ρ) (N : Subgroup F) (hn : N.Normal)
    (hN : IsOpen (N : Set F)) : ThSpec p ρ N (SenOp p ρ N) := by
  have h := (hTH H0 F ρ hyp N hn hN).2.1
  unfold SenOp
  rw [dif_pos h]
  exact h.choose_spec

theorem eq_senOp_of_spec₂ (hTH : SurfaceSenOperatorExists p) (hyp : GalHypS p H0 F ρ) (N : Subgroup F) (hn : N.Normal)
    (hN : IsOpen (N : Set F)) : ∀ T, ThSpec p ρ N T → T = SenOp p ρ N := fun T hT =>
  (hTH H0 F ρ hyp N hn hN).2.2.1 T _ hT (senOp_spec_of_isOpen p hTH hyp N hn hN)

theorem conjOp_spec_of_isOpen (hTH : SurfaceSenOperatorExists p) (hyp : GalHypS p H0 F ρ) (N : Subgroup F) (hn : N.Normal)
    (hN : IsOpen (N : Set F)) (d : F) : CSpecC p N d (ConjOp p N d) := by
  have h := ((hTH H0 F ρ hyp N hn hN).2.2.2.2 d).1
  unfold ConjOp
  rw [dif_pos h]
  exact h.choose_spec

theorem commute_senOp_pow_conjOp₂ (hTH : SurfaceSenOperatorExists p) (hyp : GalHypS p H0 F ρ) (N : Subgroup F) (hn : N.Normal)
    (hN : IsOpen (N : Set F)) (j : ℕ) (x : F) : Commute (SenOp p ρ N ^ j) (ConjOp p N x) := by
  have h := ((hTH H0 F ρ hyp N hn hN).2.2.2.2 x).2.2 _ _ (senOp_spec_of_isOpen p hTH hyp N hn hN)
    (conjOp_spec_of_isOpen p hTH hyp N hn hN x)
  exact (show Commute (SenOp p ρ N) (ConjOp p N x) from h).pow_left j

theorem mom_eq_of_inv_mul_mem (hTH : SurfaceSenOperatorExists p) (hyp : GalHypS p H0 F ρ) (N : Subgroup F) (hn : N.Normal)
    (hN : IsOpen (N : Set F)) (j : ℕ) (x x' : F) (hx : x⁻¹ * x' ∈ N) :
    cosetMoment p ρ j N x = cosetMoment p ρ j N x' := by
  unfold cosetMoment
  rw [surface_conjPullback_eq_of_inv_mul_mem p N hn (ConjOp p N) (conjOp_spec_of_isOpen p hTH hyp N hn hN) x x' hx]

end Facts

section Choice
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

def momentCosetSum (ρ : H0 →* MulAut F) (j : ℕ) (N : Subgroup F) (f : LocallyConstant F ℂ_[p]) : ℂ_[p] :=
  ∑ᶠ q : F ⧸ N, f (Quotient.out q) * cosetMoment p ρ j N (Quotient.out q)

theorem momentCosetSum_eq_of_le {ρ : H0 →* MulAut F} (hTH : SurfaceSenOperatorExists p) (hyp : GalHypS p H0 F ρ) (j : ℕ)
    (N N'' : Subgroup F) (hN : IsOpen (N : Set F)) (hn : N.Normal) (hN'' : IsOpen (N'' : Set F))
    (hn'' : N''.Normal) (hle : N'' ≤ N) (f : LocallyConstant F ℂ_[p])
    (hf : ∀ x y, x⁻¹ * y ∈ N → f x = f y) :
    momentCosetSum p ρ j N'' f = momentCosetSum p ρ j N f := by
  classical
  haveI : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  haveI : Finite (F ⧸ N'') := Subgroup.quotient_finite_of_isOpen N'' hN''
  letI : Fintype (F ⧸ N) := Fintype.ofFinite _
  letI : Fintype (F ⧸ N'') := Fintype.ofFinite _
  haveI := finiteDimensional_continuousHoms_of_isOpen₂ p hTH hyp N hn hN
  haveI := finiteDimensional_continuousHoms_of_isOpen₂ p hTH hyp N'' hn'' hN''
  have hi : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hi'' : N''.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx : (N''.index : ℂ_[p]) = (N''.relIndex N : ℂ_[p]) * (N.index : ℂ_[p]) := by
    rw [← Subgroup.relIndex_mul_index hle, Nat.cast_mul]
  have hr : (N''.relIndex N : ℂ_[p]) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hidx
    exact hi'' (by exact_mod_cast hidx)
  have hiQ : (N.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hi
  have hAR : ∀ μ, (SenOp p ρ N'' ^ j) (surfaceRestrictHoms p hle μ) = surfaceRestrictHoms p hle ((SenOp p ρ N ^ j) μ) :=
    fun μ => LinearMap.congr_fun (Module.End.commute_pow_left_of_commute
      (senOperator_comp_surfaceRestrictHoms p ρ hyp.2.2.2.2.2 N N'' hle hN'' _ _ (senOp_spec_of_isOpen p hTH hyp N hn hN)
        (eq_senOp_of_spec₂ p hTH hyp N hn hN) (senOp_spec_of_isOpen p hTH hyp N'' hn'' hN'')) j) μ
  unfold momentCosetSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let g : F ⧸ N'' → F ⧸ N := fun q => ((Quotient.out q : F) : F ⧸ N)
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hmem : ∀ i : F ⧸ N'', g i = q ↔ (Quotient.out q)⁻¹ * Quotient.out i ∈ N := by
    intro i
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
  have exists_place_above₆ : ∀ i ∈ Finset.univ.filter (fun i => g i = q), f (Quotient.out i) = f (Quotient.out q) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact (hf _ _ ((hmem i).1 hi.2)).symm
  rw [Finset.sum_congr rfl fun i hi => by rw [exists_place_above₆ i hi], ← Finset.mul_sum]
  congr 1
  have hS := surface_sum_trace_cosets_eq_relIndex_mul_trace p N N'' hN hN'' hn hn'' hle (Quotient.out q) (ConjOp p N (Quotient.out q))
    (conjOp_spec_of_isOpen p hTH hyp N hn hN _) (ConjOp p N'') (conjOp_spec_of_isOpen p hTH hyp N'' hn'' hN'')
    (SenOp p ρ N'' ^ j) (SenOp p ρ N ^ j) hAR (commute_senOp_pow_conjOp₂ p hTH hyp N'' hn'' hN'' j)
  rw [finsum_mem_eq_toFinset_sum] at hS
  have hset : ({q'' : F ⧸ N'' | (Quotient.out q)⁻¹ * Quotient.out q'' ∈ N} : Set (F ⧸ N'')).toFinset =
      Finset.univ.filter (fun i => g i = q) := by
    ext i
    simp only [Set.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hmem i).symm
  rw [hset] at hS
  unfold cosetMoment
  rw [← Finset.mul_sum, hS, hidx]
  field_simp

def constancySubgroup₃ (f : LocallyConstant F ℂ_[p]) : Subgroup F :=
  Classical.choose (AbsoluteGrothendieck.SecondMomentModules.T1.locallyConstantFactorsThroughCosets_holds p F f)

theorem constancySubgroup_spec₂ (f : LocallyConstant F ℂ_[p]) :
    IsOpen (constancySubgroup₃ p f : Set F) ∧ (constancySubgroup₃ p f).Normal ∧ ∀ x y, x⁻¹ * y ∈ constancySubgroup₃ p f → f x = f y :=
  Classical.choose_spec (AbsoluteGrothendieck.SecondMomentModules.T1.locallyConstantFactorsThroughCosets_holds p F f)

def momentDistributionFun (ρ : H0 →* MulAut F) (j : ℕ) (f : LocallyConstant F ℂ_[p]) : ℂ_[p] :=
  momentCosetSum p ρ j (constancySubgroup₃ p f) f

theorem normal_inf_of_normal₃ (A B : Subgroup F) (hA : A.Normal) (hB : B.Normal) : (A ⊓ B).Normal := by
  haveI := hA
  haveI := hB
  infer_instance

theorem momentDistributionFun_eq_momentCosetSum {ρ : H0 →* MulAut F} (hTH : SurfaceSenOperatorExists p) (hyp : GalHypS p H0 F ρ) (j : ℕ)
    (N : Subgroup F) (hN : IsOpen (N : Set F)) (hn : N.Normal) (f : LocallyConstant F ℂ_[p])
    (hf : ∀ x y, x⁻¹ * y ∈ N → f x = f y) : momentDistributionFun p ρ j f = momentCosetSum p ρ j N f := by
  obtain ⟨h1, h2, h3⟩ := constancySubgroup_spec₂ p f
  have hMo : IsOpen ((constancySubgroup₃ p f ⊓ N : Subgroup F) : Set F) := by
    rw [Subgroup.coe_inf]
    exact h1.inter hN
  have hMn := normal_inf_of_normal₃ _ _ h2 hn
  unfold momentDistributionFun
  rw [← momentCosetSum_eq_of_le p hTH hyp j _ _ h1 h2 hMo hMn inf_le_left f h3,
    momentCosetSum_eq_of_le p hTH hyp j _ _ hN hn hMo hMn inf_le_right f hf]

theorem momentCosetSum_add (ρ : H0 →* MulAut F) (j : ℕ) (N : Subgroup F) (hN : IsOpen (N : Set F))
    (f g : LocallyConstant F ℂ_[p]) : momentCosetSum p ρ j N (f + g) = momentCosetSum p ρ j N f + momentCosetSum p ρ j N g := by
  classical
  haveI : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  letI : Fintype (F ⧸ N) := Fintype.ofFinite _
  unfold momentCosetSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LocallyConstant.coe_add, Pi.add_apply, add_mul]

theorem momentCosetSum_smul (ρ : H0 →* MulAut F) (j : ℕ) (N : Subgroup F) (hN : IsOpen (N : Set F))
    (a : ℂ_[p]) (f : LocallyConstant F ℂ_[p]) : momentCosetSum p ρ j N (a • f) = a * momentCosetSum p ρ j N f := by
  classical
  haveI : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  letI : Fintype (F ⧸ N) := Fintype.ofFinite _
  unfold momentCosetSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

def momentDistribution₂ {ρ : H0 →* MulAut F} (hTH : SurfaceSenOperatorExists p) (hyp : GalHypS p H0 F ρ) (j : ℕ) : Dist p F where
  toFun := momentDistributionFun p ρ j
  map_add' f g := by
    obtain ⟨a1, a2, a3⟩ := constancySubgroup_spec₂ p f
    obtain ⟨b1, b2, b3⟩ := constancySubgroup_spec₂ p g
    have hMo : IsOpen ((constancySubgroup₃ p f ⊓ constancySubgroup₃ p g : Subgroup F) : Set F) := by
      rw [Subgroup.coe_inf]
      exact a1.inter b1
    have hMn := normal_inf_of_normal₃ _ _ a2 b2
    have hf : ∀ x y, x⁻¹ * y ∈ constancySubgroup₃ p f ⊓ constancySubgroup₃ p g → f x = f y :=
      fun x y h => a3 x y (Subgroup.mem_inf.1 h).1
    have hg : ∀ x y, x⁻¹ * y ∈ constancySubgroup₃ p f ⊓ constancySubgroup₃ p g → g x = g y :=
      fun x y h => b3 x y (Subgroup.mem_inf.1 h).2
    have hfg : ∀ x y, x⁻¹ * y ∈ constancySubgroup₃ p f ⊓ constancySubgroup₃ p g → (f + g) x = (f + g) y := by
      intro x y h
      rw [LocallyConstant.coe_add, Pi.add_apply, Pi.add_apply, hf x y h, hg x y h]
    rw [momentDistributionFun_eq_momentCosetSum p hTH hyp j _ hMo hMn _ hfg, momentDistributionFun_eq_momentCosetSum p hTH hyp j _ hMo hMn _ hf,
      momentDistributionFun_eq_momentCosetSum p hTH hyp j _ hMo hMn _ hg, momentCosetSum_add p ρ j _ hMo]
  map_smul' a f := by
    obtain ⟨a1, a2, a3⟩ := constancySubgroup_spec₂ p f
    have haf : ∀ x y, x⁻¹ * y ∈ constancySubgroup₃ p f → (a • f) x = (a • f) y := by
      intro x y h
      rw [LocallyConstant.coe_smul, Pi.smul_apply, Pi.smul_apply, a3 x y h]
    rw [RingHom.id_apply, smul_eq_mul, momentDistributionFun_eq_momentCosetSum p hTH hyp j _ a1 a2 _ haf, momentCosetSum_smul p ρ j _ a1]
    rfl

end Choice

theorem momentDistributionExists_of_senOperator (hTH : SurfaceSenOperatorExists p) : SurfaceMomentDistributionExists p := by
  intro H0 F _ _ _ _ _ _ ρ hyp j
  refine ⟨momentDistribution₂ p hTH hyp j, ?_⟩
  intro N hn hN d f hf
  classical
  have hfc : ∀ x y, x⁻¹ * y ∈ N → f x = f y := by
    intro x y hxy
    by_cases hx : d⁻¹ * x ∈ N
    · have hy : d⁻¹ * y ∈ N := by
        have := N.mul_mem hx hxy
        simpa [mul_assoc] using this
      rw [(hf x).1 hx, (hf y).1 hy]
    · have hy : d⁻¹ * y ∉ N := by
        intro hy
        apply hx
        have := N.mul_mem hy (N.inv_mem hxy)
        simpa [mul_assoc] using this
      rw [(hf x).2 hx, (hf y).2 hy]
  haveI : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  letI : Fintype (F ⧸ N) := Fintype.ofFinite _
  show momentDistributionFun p ρ j f = _
  rw [momentDistributionFun_eq_momentCosetSum p hTH hyp j N hN hn f hfc]
  unfold momentCosetSum
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single (QuotientGroup.mk d : F ⧸ N)]
  · have hq : d⁻¹ * Quotient.out (QuotientGroup.mk d : F ⧸ N) ∈ N :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
    rw [(hf _).1 hq, one_mul]
    exact (mom_eq_of_inv_mul_mem p hTH hyp N hn hN j d _ hq).symm
  · intro q _ hq
    have hq' : d⁻¹ * Quotient.out q ∉ N := by
      intro h
      exact hq ((QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.2 h).symm)
    rw [(hf _).2 hq', zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end
end AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments
