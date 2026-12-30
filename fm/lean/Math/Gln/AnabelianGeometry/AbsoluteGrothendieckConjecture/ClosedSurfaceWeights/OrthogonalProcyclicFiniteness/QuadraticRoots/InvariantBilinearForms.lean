import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.QuadraticDefect
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.NormalisersIntersections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Shapiro.InvariantFunctionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.FreeActions.InvariantMeasuresVanish

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps TensorProduct

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section quot
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem bi_sep (H : Subgroup F) (hH : IsClosed (H : Set F)) (x y : F ⧸ H) (hxy : x ≠ y) :
    ∃ s : Set (F ⧸ H), IsClopen s ∧ x ∈ s ∧ y ∈ sᶜ := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  have hab : a⁻¹ * b ∉ H := fun h => hxy (QuotientGroup.eq.mpr h)
  have hsInf := ProfiniteGrp.closedSubgroup_eq_sInf_open (⟨H, hH⟩ : ClosedSubgroup F)
  have hnot : a⁻¹ * b ∉ sInf {N : Subgroup F | IsOpen (N : Set F) ∧ H ≤ N} := by
    intro hm
    rw [← hsInf] at hm
    exact hab hm
  rw [Subgroup.mem_sInf] at hnot
  push_neg at hnot
  obtain ⟨N, ⟨hNo, hHN⟩, hN⟩ := hnot
  let s : Set (F ⧸ H) := {q | a⁻¹ * q.out ∈ N}
  have hpre : (QuotientGroup.mk : F → F ⧸ H) ⁻¹' s = (fun g => a⁻¹ * g) ⁻¹' (N : Set F) := by
    ext g
    simp only [Set.mem_preimage, s, SetLike.mem_coe]
    have h1 : g⁻¹ * (QuotientGroup.mk g : F ⧸ H).out ∈ H := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    have h2 : a⁻¹ * (QuotientGroup.mk g : F ⧸ H).out = (a⁻¹ * g) * (g⁻¹ * (QuotientGroup.mk g : F ⧸ H).out) := by
      group
    show a⁻¹ * (QuotientGroup.mk g : F ⧸ H).out ∈ N ↔ a⁻¹ * g ∈ N
    rw [h2]
    exact ⟨fun h => by simpa using N.mul_mem h (N.inv_mem (hHN h1)), fun h => N.mul_mem h (hHN h1)⟩
  have hq := (QuotientGroup.isOpenQuotientMap_mk (N := H)).isQuotientMap
  have hcl : IsClopen s := by
    constructor
    · rw [← hq.isClosed_preimage, hpre]
      exact (N.isClosed_of_isOpen hNo).preimage (continuous_const.mul continuous_id)
    · rw [← hq.isOpen_preimage, hpre]
      exact hNo.preimage (continuous_const.mul continuous_id)
  refine ⟨s, hcl, ?_, ?_⟩
  · show QuotientGroup.mk a ∈ s
    rw [← Set.mem_preimage, hpre, Set.mem_preimage, inv_mul_cancel]
    exact N.one_mem
  · show QuotientGroup.mk b ∉ s
    rw [← Set.mem_preimage, hpre, Set.mem_preimage]
    exact hN

theorem totallySeparatedSpace_quotient_of_isClosed (H : Subgroup F) (hH : IsClosed (H : Set F)) : TotallySeparatedSpace (F ⧸ H) :=
  totallySeparatedSpace_iff_exists_isClopen.mpr fun x y hxy => bi_sep H hH x y hxy

theorem bi_cs {k : ℕ} (c : Fin k → F) : ContinuousSMul F (procyclicCosetSpace c) := by
  constructor
  have h : (fun q : F × procyclicCosetSpace c => q.1 • q.2) =
      (fun z : Σ i, (F ⧸ Cyc (c i)) × F => (⟨z.1, z.2.2 • z.2.1⟩ : procyclicCosetSpace c)) ∘
        (Homeomorph.sigmaProdDistrib (X := fun j => F ⧸ Cyc (c j)) (Y := F)) ∘ Prod.swap := by
    funext q
    rfl
  rw [h]
  exact (continuous_sigma fun i => (continuous_sigmaMk (σ := fun j => F ⧸ Cyc (c j))).comp
      (show Continuous (fun z : (F ⧸ Cyc (c i)) × F => z.2 • z.1) from
        continuous_snd.smul continuous_fst)).comp
    ((Homeomorph.sigmaProdDistrib (X := fun j => F ⧸ Cyc (c j)) (Y := F)).continuous.comp
      continuous_swap)

theorem bi_t2E {k : ℕ} (c : Fin k → F) : T2Space (procyclicCosetSpace c) := by
  have : ∀ i, TotallySeparatedSpace (F ⧸ Cyc (c i)) := fun i =>
    totallySeparatedSpace_quotient_of_isClosed _ (Subgroup.isClosed_topologicalClosure _)
  infer_instance

theorem bi_tdE {k : ℕ} (c : Fin k → F) : TotallyDisconnectedSpace (procyclicCosetSpace c) := by
  have : ∀ i, TotallySeparatedSpace (F ⧸ Cyc (c i)) := fun i =>
    totallySeparatedSpace_quotient_of_isClosed _ (Subgroup.isClosed_topologicalClosure _)
  infer_instance

theorem bi_cpE {k : ℕ} (c : Fin k → F) : CompactSpace (procyclicCosetSpace c) := by
  infer_instance
end quot

section ten
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def locallyConstantTensorToProd : LocallyConstant X (ZMod p) ⊗[ZMod p] LocallyConstant Y (ZMod p) →ₗ[ZMod p]
    LocallyConstant (X × Y) (ZMod p) :=
  TensorProduct.lift ((LinearMap.mul (ZMod p) (LocallyConstant (X × Y) (ZMod p))).compl₁₂
    (LocallyConstant.comapₗ (ZMod p) (ContinuousMap.fst : C(X × Y, X)))
    (LocallyConstant.comapₗ (ZMod p) (ContinuousMap.snd : C(X × Y, Y))))

theorem bi_P_tmul (f : LocallyConstant X (ZMod p)) (h : LocallyConstant Y (ZMod p)) (z : X × Y) :
    locallyConstantTensorToProd p (f ⊗ₜ h) z = f z.1 * h z.2 := by
  simp [locallyConstantTensorToProd]

theorem bi_P_bij [CompactSpace X] [CompactSpace Y] : Function.Bijective (locallyConstantTensorToProd p (X := X) (Y := Y)) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    let 𝒞 := Module.Free.chooseBasis (ZMod p) (LocallyConstant Y (ZMod p))
    let E := TensorProduct.equivFinsuppOfBasisRight (M := LocallyConstant X (ZMod p)) 𝒞
    have htb : t = (E t).sum fun i m => m ⊗ₜ 𝒞 i := by
      rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply, LinearEquiv.symm_apply_apply]
    set b := E t
    rw [htb] at ht ⊢
    have hev : ∀ x y, ∑ i ∈ b.support, b i x * 𝒞 i y = 0 := by
      intro x y
      have := congrArg (fun φ => φ (x, y)) ht
      simp only [Finsupp.sum, map_sum] at this
      rw [fr_sum_apply] at this
      simpa [bi_P_tmul] using this
    have hb0 : ∀ x : X, ∀ i, b i x = 0 := by
      intro x
      obtain ⟨c, hcdef⟩ : ∃ c : _ →₀ ZMod p,
          c = b.mapRange (LocallyConstant.evalₗ (ZMod p) x) (map_zero _) := ⟨_, rfl⟩
      have hc : Finsupp.linearCombination (ZMod p) 𝒞 c = 0 := by
        ext y
        rw [Finsupp.linearCombination_apply, hcdef,
          Finsupp.sum_mapRange_index (fun i => zero_smul (ZMod p) (𝒞 i))]
        simp only [Finsupp.sum]
        rw [fr_sum_apply]
        simp only [LocallyConstant.evalₗ_apply, LocallyConstant.coe_smul, Pi.smul_apply,
          smul_eq_mul, LocallyConstant.coe_zero, Pi.zero_apply]
        exact hev x y
      have hc0 : c = 0 := 𝒞.linearIndependent (hc.trans (map_zero _).symm)
      intro i
      have := DFunLike.congr_fun hc0 i
      rw [hcdef, Finsupp.mapRange_apply, LocallyConstant.evalₗ_apply] at this
      exact this
    have hb : b = 0 := by
      ext i x
      exact hb0 x i
    rw [hb]
    simp
  · intro φ
    obtain ⟨n, a, b, hab⟩ := locallyConstant_prod_eq_sum_mul φ
    refine ⟨∑ i, a i ⊗ₜ b i, ?_⟩
    ext ⟨x, y⟩
    rw [map_sum, fr_sum_apply, hab]
    simp [bi_P_tmul]
end ten

theorem bi_conj {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (c t h : F)
    (hh : t⁻¹ * h * t ∈ Cyc c) : h ∈ Cyc (t * c * t⁻¹) := by
  have hcont : Continuous (fun x : F => t * x * t⁻¹) := by fun_prop
  have hsub : (fun x => t * x * t⁻¹) '' (Subgroup.zpowers c : Set F) ⊆
      (Subgroup.zpowers (t * c * t⁻¹) : Set F) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, by rw [conj_zpow]⟩
  have hh' : t⁻¹ * h * t ∈ closure (Subgroup.zpowers c : Set F) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hh
  have h1 : t * (t⁻¹ * h * t) * t⁻¹ ∈ closure ((fun x => t * x * t⁻¹) '' (Subgroup.zpowers c : Set F)) :=
    image_closure_subset_closure_image hcont ⟨_, hh', rfl⟩
  have h2 : t * (t⁻¹ * h * t) * t⁻¹ = h := by group
  rw [h2] at h1
  show h ∈ ((Subgroup.zpowers (t * c * t⁻¹)).topologicalClosure : Set F)
  rw [Subgroup.topologicalClosure_coe]
  exact closure_mono hsub h1

theorem invariantBilinearFormRankOne_holds : InvariantBilinearFormRankLeOne p := by
  intro F _ _ _ _ _ _ g a b k c H i β hβ
  classical
  obtain ⟨hP, hS, hMax, hNC, _⟩ := H
  have := bi_cs c
  have := bi_t2E c
  have := bi_tdE c
  let e := baseEdge c i
  let P := locallyConstantTensorToProd p (X := procyclicCosetSpace c) (Y := procyclicCosetSpace c)
  have hbij := bi_P_bij p (X := procyclicCosetSpace c) (Y := procyclicCosetSpace c)
  let Pe := LinearEquiv.ofBijective P hbij
  let μ : LocallyConstant (procyclicCosetSpace c × procyclicCosetSpace c) (ZMod p) →ₗ[ZMod p] ZMod p :=
    TensorProduct.lift β ∘ₗ Pe.symm.toLinearMap
  have hμP : ∀ t, μ (P t) = TensorProduct.lift β t := by
    intro t
    show TensorProduct.lift β (Pe.symm (Pe t)) = _
    rw [LinearEquiv.symm_apply_apply]
  have hci : c i ∈ Cyc (c i) :=
    Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers (c i))
  have hinv : AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing.isInvariantFunctional p (c i) μ := by
    intro φ φ' hφ'
    obtain ⟨t, rfl⟩ := hbij.2 φ
    have hφ'eq : φ' = P (TensorProduct.map (LocallyConstant.comapₗ (ZMod p) (smulContinuousMap (c i)))
        (LocallyConstant.comapₗ (ZMod p) (smulContinuousMap (c i))) t) := by
      ext z
      rw [hφ' z]
      clear hφ'
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f h =>
        rw [TensorProduct.map_tmul, bi_P_tmul, bi_P_tmul]
        rfl
      | add t1 t2 h1 h2 =>
        simp only [map_add, LocallyConstant.coe_add, Pi.add_apply] at h1 h2 ⊢
        rw [h1, h2]
    rw [hφ'eq, hμP, hμP]
    clear hφ' hφ'eq
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f h =>
      rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      exact hβ (c i) hci f h
    | add t1 t2 h1 h2 => rw [map_add, map_add, map_add, h1, h2]
  have hstab : ∀ z : procyclicCosetSpace c, z ≠ e → ∀ h ∈ Cyc (c i), h • z = z → h = 1 := by
    intro z hz h hh hhz
    obtain ⟨j, q⟩ := z
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
    have hq : (QuotientGroup.mk (h * t) : F ⧸ Cyc (c j)) = QuotientGroup.mk t := by
      have : (⟨j, h • (QuotientGroup.mk t : F ⧸ Cyc (c j))⟩ : procyclicCosetSpace c) = ⟨j, QuotientGroup.mk t⟩ := hhz
      have := Sigma.mk.inj_iff.mp this
      exact eq_of_heq this.2
    have hm : t⁻¹ * h * t ∈ Cyc (c j) := by
      have := QuotientGroup.eq.mp hq
      have h3 : (h * t)⁻¹ * t = (t⁻¹ * h * t)⁻¹ := by group
      rw [h3] at this
      simpa using (Cyc (c j)).inv_mem this
    have hcj := bi_conj (c j) t h hm
    by_cases hji : j = i
    · subst hji
      by_cases ht : t ∈ Cyc (c j)
      · exfalso
        apply hz
        show (⟨j, QuotientGroup.mk t⟩ : procyclicCosetSpace c) = ⟨j, QuotientGroup.mk 1⟩
        congr 1
        exact QuotientGroup.eq.mpr (by simpa using (Cyc (c j)).inv_mem ht)
      · have := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.maximalProcyclicMalnormal_holds p F g a b hP hS (c j) t (hMax j) ht
        have hmem : h ∈ Cyc (c j) ⊓ Cyc (t * c j * t⁻¹) := Subgroup.mem_inf.mpr ⟨hh, hcj⟩
        rw [this] at hmem
        exact (Subgroup.mem_bot.mp hmem)
    · have := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.nonConjProcyclicMeetTrivial_holds p F g a b hP hS (c i) (c j) (hMax i) (hMax j)
        (hNC i j (Ne.symm hji)) t
      have hmem : h ∈ Cyc (c i) ⊓ Cyc (t * c j * t⁻¹) := Subgroup.mem_inf.mpr ⟨hh, hcj⟩
      rw [this] at hmem
      exact (Subgroup.mem_bot.mp hmem)
  have hX₀ : ∀ z : procyclicCosetSpace c × procyclicCosetSpace c, z ∉ ({(e, e)} : Set (procyclicCosetSpace c × procyclicCosetSpace c)) →
      ∀ h ∈ Cyc (c i), h • z = z → h = 1 := by
    intro z hz h hh hhz
    have h1 : h • z.1 = z.1 := congrArg Prod.fst hhz
    have h2 : h • z.2 = z.2 := congrArg Prod.snd hhz
    by_cases hz1 : z.1 = e
    · have hz2 : z.2 ≠ e := by
        intro hz2; apply hz; rw [Set.mem_singleton_iff]; exact Prod.ext hz1 hz2
      exact hstab z.2 hz2 h hh h2
    · exact hstab z.1 hz1 h hh h1
  have hcn : ∀ n : ℕ, 0 < n → c i ^ n ≠ 1 := fun n hn hcn =>
    (hMax i).1 (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.surfaceGroupTorsionFree_holds p F g a b hP hS (c i) n hn hcn)
  have hINV := AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing.procyclicInvariantFunctional_vanishing_holds (p := p) F hP (procyclicCosetSpace c × procyclicCosetSpace c) (c i) hcn
    ({(e, e)} : Set (procyclicCosetSpace c × procyclicCosetSpace c)) hX₀ μ hinv
  refine ⟨β 1 1, fun f h => ?_⟩
  have hone : μ (P (1 ⊗ₜ 1)) = β 1 1 := by rw [hμP, TensorProduct.lift.tmul]
  have hφ := hINV (P (f ⊗ₜ h) - (f e * h e) • P (1 ⊗ₜ 1)) (by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    show P (f ⊗ₜ h) (e, e) - (f e * h e) * P (1 ⊗ₜ 1) (e, e) = 0
    rw [bi_P_tmul, bi_P_tmul]
    simp)
  rw [map_sub, map_smul, hone, hμP, TensorProduct.lift.tmul, smul_eq_mul, sub_eq_zero] at hφ
  rw [hφ]
  ring

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms
