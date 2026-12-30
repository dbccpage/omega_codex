import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.Heis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.EigenBasis
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem card_le_of_isotropic_linearIndependent {K : Type} [Field K] {g : ℕ} {ι : Type} [Fintype ι]
    (v : ι → (Fin g ⊕ Fin g → K)) (hli : LinearIndependent K v)
    (hv : ∀ i j, ∑ s, (v i (.inl s) * v j (.inr s) - v i (.inr s) * v j (.inl s)) = 0) :
    Fintype.card ι ≤ g := by
  classical
  set B : LinearMap.BilinForm K (Fin g ⊕ Fin g → K) := Matrix.toBilin' (Matrix.J (Fin g) K) with hB
  have hBn : B.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (Matrix.isUnit_det_J (Fin g) K).ne_zero
  have hval : ∀ a b : Fin g ⊕ Fin g → K,
      B a b = -∑ s, (a (.inl s) * b (.inr s) - a (.inr s) * b (.inl s)) := by
    intro a b
    rw [hB, Matrix.toBilin'_apply', Matrix.J, ← Sum.elim_comp_inl_inr b, Matrix.fromBlocks_mulVec,
      dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Matrix.neg_mulVec]
    ring
  set W := Submodule.span K (Set.range v) with hW
  have hle : W ≤ B.orthogonal W := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    have h1 : W ≤ LinearMap.ker (B.flip (v i)) := by
      rw [hW, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.BilinForm.flip_apply, hval, hv, neg_zero]
    have h2 := h1 hn
    rw [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply] at h2
    exact h2
  have h1 := Submodule.finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal hBn, hW, finrank_span_eq_card hli,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h1
  omega

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {g m : ℕ} {α β : Fin g → F} {x : Fin (m + 1) → F}

theorem markSys_hom_eq_zero_of_generators (hM : MarkSys p α β x) {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : isContinuousHomToCp p ⊤ φ)
    (h0 : ∀ j, φ (iso0_gen α β x j) = 0) : φ = 0 :=
  AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_zero_of_free ⊤ isOpen_univ _ (iso0_free p hM) φ hφ (fun i => h0 _)

theorem exists_dual_homs_killing_cusps (hM : MarkSys p α β x) :
    ∃ π : Fin g ⊕ Fin g → F → ℤ_[p], (∀ j, IsHom p ⊤ (π j)) ∧ (∀ j (c : Fin m), π j (x c.succ) = 0) ∧
      ∀ φ : (⊤ : Subgroup F) → ℂ_[p], isContinuousHomToCp p ⊤ φ → (∀ c : Fin m, φ (iso0_t (x c.succ)) = 0) →
        ∀ u, φ u = ∑ j, φ (iso0_gen α β x (.inl j)) * (rankOneBaseCp p).ι (π j u) := by
  classical
  obtain ⟨π0, hπ, hπe, -⟩ := exists_dual_homs p (iso0_mmgen p hM)
  refine ⟨fun j => π0 (.inl j), fun j => hπ _, fun j c => ?_, fun φ hφ hc u => ?_⟩
  · have h := hπe (.inl j) (.inr c)
    rw [if_neg (by simp)] at h
    exact h
  set ψ : (⊤ : Subgroup F) → ℂ_[p] :=
    fun v => φ v - ∑ j, φ (iso0_gen α β x (.inl j)) * (rankOneBaseCp p).ι (π0 (.inl j) v) with hψ
  have hψh : isContinuousHomToCp p ⊤ ψ := by
    refine ⟨hφ.1.sub (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (u0_h2_isHomC p (hπ (.inl j))).1), fun u v => ?_⟩
    have e := fun j => (u0_h2_isHomC p (hπ (.inl j))).2 u v
    simp only [hψ, hφ.2 u v, e, mul_add, Finset.sum_add_distrib]
    ring
  have hgen : ∀ k, ψ (iso0_gen α β x k) = 0 := by
    intro k
    rcases k with k | c
    · have hι : ∀ j : Fin g ⊕ Fin g, (rankOneBaseCp p).ι (π0 (.inl j) (iso0_gen α β x (.inl k))) =
          if k = j then 1 else 0 := fun j => by
        rw [hπe]
        by_cases h : k = j
        · simp [h]
        · have : (Sum.inl k : (Fin g ⊕ Fin g) ⊕ Fin m) ≠ Sum.inl j := fun e => h (Sum.inl.inj e)
          simp [h, this]
      simp only [hψ, hι, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        sub_self]
    · have hι : ∀ j : Fin g ⊕ Fin g, (rankOneBaseCp p).ι (π0 (.inl j) (iso0_gen α β x (.inr c))) = 0 :=
        fun j => by rw [hπe]; simp
      have hc' : φ (iso0_gen α β x (.inr c)) = 0 := hc c
      simp only [hψ, hι, hc', mul_zero, Finset.sum_const_zero, sub_self]
  have h0 := markSys_hom_eq_zero_of_generators p hM hψh hgen
  have := congrFun h0 u
  simp only [hψ, Pi.zero_apply, sub_eq_zero] at this
  exact this
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {g m : ℕ} {α β : Fin g → F} {x : Fin (m + 1) → F}
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem form_eq_zero_of_eigen_weights_sum_ne_one (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0) {k k' : ℤ} {ψ ψ' : (⊤ : Subgroup F) → ℂ_[p]}
    (hψ : isCyclotomicEigenHom p ρ ⊤ H k ψ) (hψ' : isCyclotomicEigenHom p ρ ⊤ H k' ψ')
    (hc : ∀ c : Fin m, ψ (iso0_t (x c.succ)) = 0) (hc' : ∀ c : Fin m, ψ' (iso0_t (x c.succ)) = 0)
    (hk : k + k' ≠ 1) :
    intersectionFormCp p (fun j => iso0_t (α j)) (fun j => iso0_t (β j)) ψ ψ' = 0 := by
  classical
  obtain ⟨π, hπ, hπc, hrep⟩ := exists_dual_homs_killing_cusps p hyp.2.1
  choose e he he1 hex using hyp.2.2
  set a : Fin g → (⊤ : Subgroup F) := fun j => iso0_t (α j) with ha
  set b : Fin g → (⊤ : Subgroup F) := fun j => iso0_t (β j) with hb
  refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_of_ne_two hyp.1.1) H hH (1 - (k + k')) (by omega) _ ?_
  intro σ hσ
  set σ0 : H0 := ⟨σ, hHH0 hσ⟩ with hσ0
  have hσH : (σ0 : padicInertiaSubgroup p) ∈ H := hσ
  set T : ((⊤ : Subgroup F) → ℂ_[p]) → (⊤ : Subgroup F) → ℂ_[p] :=
    fun f u => f (iso0_t (ρ σ0 (u : F))) with hT
  have hrel : ∀ j j', om p a b (fun z => π j (ρ σ0 z)) (fun z => π j' (ρ σ0 z)) =
      inertiaCyclotomicCharVal p σ * om p a b (π j) (π j') := fun j j' =>
    iso0_heis p hyp.2.1 (hπ j) (hπ j') (hπc j) (hπc j') e he he1 (ρ σ0).toMonoidHom (inertiaCyclotomicCharVal p σ)
      (fun c => hex c σ0)
  have hTotalTermRep : ∀ (f : (⊤ : Subgroup F) → ℂ_[p]), isContinuousHomToCp p ⊤ f →
      (∀ c : Fin m, f (iso0_t (x c.succ)) = 0) → ∀ u, T f u =
      ∑ j, f (iso0_gen α β x (.inl j)) * (rankOneBaseCp p).ι (π j (ρ σ0 (u : F))) := fun f hf hfc u =>
    hrep f hf hfc _
  have E1 : intersectionFormCp p a b (T ψ) (T ψ') = cyclotomicCharPow p σ 1 * intersectionFormCp p a b ψ ψ' := by
    rw [intersectionFormCp_sum_left p a b (T ψ) (T ψ') _ _ (hTotalTermRep ψ hψ.1 hc),
      intersectionFormCp_sum_left p a b ψ ψ' _ _ (hrep ψ hψ.1 hc), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intersectionFormCp_sum_right p a b _ (T ψ') _ _ (hTotalTermRep ψ' hψ'.1 hc'),
      intersectionFormCp_sum_right p a b _ ψ' _ _ (hrep ψ' hψ'.1 hc'), Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    have hio : intersectionFormCp p a b (fun u => (rankOneBaseCp p).ι (π j (ρ σ0 (u : F))))
        (fun u => (rankOneBaseCp p).ι (π j' (ρ σ0 (u : F)))) =
        (rankOneBaseCp p).ι (om p a b (fun z => π j (ρ σ0 z)) (fun z => π j' (ρ σ0 z))) :=
      intersectionFormCp_coe p a b (fun z => π j (ρ σ0 z)) (fun z => π j' (ρ σ0 z))
    rw [hio, intersectionFormCp_coe, hrel, map_mul]
    simp only [cyclotomicCharPow, zpow_one]
    ring
  have E2 : intersectionFormCp p a b (T ψ) (T ψ') =
      cyclotomicCharPow p σ k * cyclotomicCharPow p σ k' * σ • intersectionFormCp p a b ψ ψ' := by
    have hs : ∀ z : ℂ_[p], σ • z = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ z :=
      fun z => rfl
    unfold intersectionFormCp
    rw [hs, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hσσ : (σ0 : padicInertiaSubgroup p) = σ := rfl
    have q : ∀ u : (⊤ : Subgroup F), T ψ u = cyclotomicCharPow p σ k * σ • ψ u := fun u =>
      hψ.2 σ0 hσH u (Subgroup.mem_top _)
    have q' : ∀ u : (⊤ : Subgroup F), T ψ' u = cyclotomicCharPow p σ k' * σ • ψ' u := fun u =>
      hψ'.2 σ0 hσH u (Subgroup.mem_top _)
    simp only [q, q', hs, map_sub, map_mul]
    ring
  have h := E2.symm.trans E1
  rw [chiPow_add] at h
  have h2 := congrArg (fun z => cyclotomicCharPow p σ (-(k + k')) * z) h
  simp only [← mul_assoc, chiPow_add, neg_add_cancel, chiPow_zero, one_mul] at h2
  rw [h2]
  congr 2
  ring
end

theorem weightOneMultiplicity_holds : WeightOneMultiplicity p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp hW Th hTh
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hyp.2.1.1; omega⟩
  haveI := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hyp.1 ⊤ isOpen_univ
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ :=
    AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_basis ρ hyp.1.2.2.2.2.2 ⊤ isOpen_univ
  have hne : ∀ i, ((bs i : ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : (⊤ : Subgroup F) → ℂ_[p]) ≠ 0 := fun i h =>
    bs.ne_zero i (Subtype.ext h)
  have hw01 : ∀ i, w i = 0 ∨ w i = 1 := fun i =>
    hW ⊤ H (w i) (bs i) isOpen_univ hH hHH0 (hne i) (hw i)
  have hcard : Fintype.card ι = g + g + m := by
    rw [← Module.finrank_eq_card_basis bs,
      AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.finrank_hc_eq_of_freeSys p ⊤ isOpen_univ _ (iso0_free p hyp.2.1)]
  have h1 : Fintype.card {i // ¬ w i = 0} ≤ mult p (⊤ : Subgroup F) Th 1 := by
    have li : LinearIndependent ℂ_[p] (fun i : {i // ¬ w i = 0} => bs i) :=
      bs.linearIndependent.comp _ Subtype.val_injective
    rw [← finrank_span_eq_card li, mult]
    refine Submodule.finrank_mono ?_
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    have := hTh H (w i) (bs i) hH hHH0 hK (hw i)
    rwa [(hw01 i).resolve_left i.2] at this
  have hLOC : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.LocalProperty p := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.loc_main_of p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p)
  have hcusp : ∀ i, w i = 0 → ∀ c : Fin m,
      ((bs i : ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : (⊤ : Subgroup F) → ℂ_[p]) (iso0_t (x c.succ)) = 0 := by
    intro i hi c
    refine AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.eigenhomKillsCusps_holds p hLOC H0 F ρ g (m + 1) α β x hyp ⊤ H (w i) _ inferInstance isOpen_univ
      hH hHH0 (hw i) (by omega) _ ⟨c.succ, 1, ?_⟩
    have : (1 : F) * x c.succ * 1⁻¹ = x c.succ := by group
    rw [this]
    exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self _
  let L : ContinuousPadicComplexHoms p (⊤ : Subgroup F) →ₗ[ℂ_[p]] (Fin g ⊕ Fin g → ℂ_[p]) :=
    { toFun := fun f j => (f : (⊤ : Subgroup F) → ℂ_[p]) (iso0_gen α β x (.inl j))
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  let Z : Submodule ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) :=
    { carrier := {f | ∀ c : Fin m, (f : (⊤ : Subgroup F) → ℂ_[p]) (iso0_t (x c.succ)) = 0}
      add_mem' := by intro f g hf hg c; simp [hf c, hg c]
      zero_mem' := by intro c; simp
      smul_mem' := by intro a f hf c; simp [hf c] }
  have h0 : Fintype.card {i // w i = 0} ≤ g := by
    have li : LinearIndependent ℂ_[p] (fun i : {i // w i = 0} => bs i) :=
      bs.linearIndependent.comp _ Subtype.val_injective
    have li2 : LinearIndependent ℂ_[p] (L ∘ fun i : {i // w i = 0} => bs i) := by
      refine li.map ?_
      rw [Submodule.disjoint_def]
      intro f hf hf0
      have hfZ : f ∈ Z := by
        refine (Submodule.span_le.2 ?_ : _ ≤ Z) hf
        rintro _ ⟨i, rfl⟩
        exact hcusp i i.2
      apply Subtype.ext
      refine markSys_hom_eq_zero_of_generators p hyp.2.1 f.2 fun j => ?_
      rcases j with j | c
      · exact congrFun (LinearMap.mem_ker.1 hf0) j
      · exact hfZ c
    refine card_le_of_isotropic_linearIndependent _ li2 fun i j => ?_
    exact form_eq_zero_of_eigen_weights_sum_ne_one p hyp hH hHH0 (hw i) (hw j) (hcusp i i.2) (hcusp j j.2)
      (by rw [i.2, j.2]; norm_num)
  have h2 := Fintype.card_subtype_compl (fun i => w i = 0)
  have h3 := Fintype.card_subtype_le (fun i => w i = 0)
  omega
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
