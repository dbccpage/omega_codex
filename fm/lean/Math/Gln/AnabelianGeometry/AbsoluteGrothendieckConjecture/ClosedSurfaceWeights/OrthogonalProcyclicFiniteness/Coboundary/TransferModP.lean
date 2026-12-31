import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.PadicPairingVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Shapiro.PushforwardTransfer

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem isLocallyConstant_toZMod₂ : IsLocallyConstant (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  exact AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃.mp_toZMod_eq_of_norm_lt p (by rwa [Metric.mem_ball, dist_eq_norm] at hy)

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem exists_padicHom_lift_of_homP {V : Subgroup F} {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b)
    {l' : F → ZMod p} (hl' : isLocallyConstantHomOn p V l') :
    ∃ M, IsHom p V M ∧ ∀ x ∈ V, PadicInt.toZMod (M x) = l' x := by
  classical
  obtain ⟨M, hM, hMe⟩ := MM.exists_isHom_of_isAbelianPPowerBasis p (MM.gen_of_surf p hS)
    (fun j => (((l' (Sum.elim a b j : V)).val : ℕ) : ℤ_[p]))
  refine ⟨M, hM, ?_⟩
  have hl1 : l' 1 = 0 := by
    have := hl'.2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    linear_combination -this
  let t1 : V →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (PadicInt.toZMod (M x))
      map_one' := by simp [padicHom_map_one p hM]
      map_mul' := fun x y => by
        simp only [Subgroup.coe_mul, hM.2 _ x.2 _ y.2, map_add, ofAdd_add] }
  let t2 : V →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (l' x)
      map_one' := by simp [hl1]
      map_mul' := fun x y => by simp only [Subgroup.coe_mul, hl'.2 _ x.2 _ y.2, ofAdd_add] }
  have hlc1 : IsLocallyConstant t1 := by
    show IsLocallyConstant (fun x : V => Multiplicative.ofAdd (PadicInt.toZMod (M x)))
    exact ((isLocallyConstant_toZMod₂ p).comp_continuous hM.1.domRestrict).comp
      (fun y : ZMod p => Multiplicative.ofAdd y)
  have hlc2 : IsLocallyConstant t2 := by
    show IsLocallyConstant (fun x : V => Multiplicative.ofAdd (l' x))
    exact hl'.1.comp (fun y : ZMod p => Multiplicative.ofAdd y)
  have hab : ∀ j, PadicInt.toZMod (M (Sum.elim a b j : V)) = l' (Sum.elim a b j : V) := by
    intro j
    rw [hMe j, map_natCast, ZMod.natCast_zmod_val]
  have := AbsoluteGrothendieck.SecondMomentModules.Mod.s2_ext p hS (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP.zmod_pgroup (p := p)) hlc1 hlc2
    (fun i => by simpa [t1, t2] using hab (.inl i)) (fun i => by simpa [t1, t2] using hab (.inr i))
  intro x hx
  have h := DFunLike.congr_fun this ⟨x, hx⟩
  simpa [t1, t2] using h

theorem transfer_eq_toZMod_homCorestriction {U U' : Subgroup F} [(U'.subgroupOf U).FiniteIndex] {M : F → ℤ_[p]}
    (ϕ : U'.subgroupOf U →* Multiplicative (ZMod p))
    (hϕ : ∀ x : U'.subgroupOf U, Multiplicative.toAdd (ϕ x) = PadicInt.toZMod (M ((x : U) : F)))
    (h : U) : Multiplicative.toAdd (ϕ.transfer h) = PadicInt.toZMod (homCorestriction p U U' M h) := by
  classical
  let _ : Fintype (U ⧸ U'.subgroupOf U) := (U'.subgroupOf U).fintypeQuotientOfFiniteIndex
  let s : U ⧸ U'.subgroupOf U → U := fun q => q.out
  have hs : ∀ q, ((s q : U) : U ⧸ U'.subgroupOf U) = q := fun q => QuotientGroup.out_eq' q
  let T : (U'.subgroupOf U).LeftTransversal := ⟨Set.range s, Subgroup.isComplement_range_left hs⟩
  have hT : ∀ q, ((T.2.leftQuotientEquiv q : U)) = s q := fun q =>
    Subgroup.IsComplement.leftQuotientEquiv_apply hs q
  have hhT : ∀ q, (((h • T).2.leftQuotientEquiv q : U)) = h * s (h⁻¹ • q) := fun q => by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, hT]; rfl
  rw [MonoidHom.transfer_def ϕ T h, homCorestriction_apply, map_sum]
  simp only [Subgroup.leftTransversals.diff, toAdd_prod, hϕ]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  congr 3
  rw [hT, hhT, mul_assoc]
end

theorem transferModP_holds : coboundaryModPLemma p := by
  intro F _ _ _ _ _ _ hP U U' hle hU' g g' a b a' b' hS hS' ℓ z hℓ hdual h0 l' hl' _ ϕ hϕ
  classical
  have hU : IsOpen (U : Set F) := Subgroup.isOpen_mono hle hU'
  obtain ⟨M, hM, hMl⟩ := exists_padicHom_lift_of_homP p hS' hl'
  have hϕ' : ∀ x : U'.subgroupOf U,
      Multiplicative.toAdd (ϕ x) = PadicInt.toZMod (M ((x : U) : F)) := fun x => by
    rw [hϕ, hMl _ (Subgroup.mem_subgroupOf.mp x.2)]
  rw [transfer_eq_toZMod_homCorestriction p ϕ hϕ' z]
  obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := U) hU'
  obtain ⟨ε, hε⟩ := intersectionProjectionFormula_holds p F hP U U' hU hU' hle g g' a b a' b' hS hS'
  have e := hε ℓ M hℓ hM
  rw [hdual _ (homCorestriction_isHom p hU' hM)] at e
  have e2 := congrArg PadicInt.toZMod e
  have hL : PadicInt.toZMod (om p a' b' ℓ M) = 0 := by
    unfold om
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_sub, map_mul, map_mul, h0 _ (a' i).2, h0 _ (b' i).2]
    ring
  rw [hL, map_mul] at e2
  have hu : IsUnit (PadicInt.toZMod (ε : ℤ_[p])) := (Units.isUnit ε).map _
  exact (hu.mul_right_eq_zero).mp e2.symm

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
