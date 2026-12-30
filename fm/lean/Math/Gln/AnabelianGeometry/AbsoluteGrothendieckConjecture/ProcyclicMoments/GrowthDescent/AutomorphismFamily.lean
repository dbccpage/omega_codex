import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.VanishingOffEigenvectors

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem dist_eq_zero_of_local_vanishing {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (Q : Dist p F) (hP : ProP p F)
    (hAb : ∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V) (f : LocallyConstant F ℂ_[p])
    (hloc : ∀ d, f d ≠ 0 → ∃ (V : Subgroup F) (O : Set F) (M : OpenNormalSubgroup F),
      IsOpen (V : Set F) ∧ O ⊆ V ∧ (1 : F) ∉ O ∧
      (∀ z ∈ O, ∀ W : Subgroup F, IsOpen (W : Set F) → W ≤ V → z ∈ W → z ∉ NN p 1 W →
        VanAt p Q W z) ∧ ∀ k ∈ (M : Subgroup F), d * k ∈ O) : Q f = 0 := by
  classical
  have : Nonempty (OpenNormalSubgroup F) :=
    ⟨(ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_univ
      (Set.mem_univ (1 : F))).choose⟩
  choose! V O M hVo hOV hO1 hO2 hM using hloc
  set S : Set F := {x | f x ≠ 0} with hS
  have hSc : IsCompact S := (f.isLocallyConstant.isClopen_fiber 0).compl.isClosed.isCompact
  have hcov : S ⊆ ⋃ d : S, {x | (d : F)⁻¹ * x ∈ (M d : Set F)} := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by
      show x⁻¹ * x ∈ (M x : Set F)
      rw [inv_mul_cancel]; exact one_mem (M x)⟩
  obtain ⟨t, ht⟩ := hSc.elim_finite_subcover (fun d : S => {x | (d : F)⁻¹ * x ∈ (M d : Set F)})
    (fun d => (M d).toOpenSubgroup.isOpen.preimage (continuous_const.mul continuous_id)) hcov
  obtain ⟨Nf, hNf⟩ := exists_openNormalSubgroup_mul_invariant f
  set U0 : Set F := (Nf : Set F) ∩ ⋂ i ∈ t, (M i : Set F) with hU0
  have hU0o : IsOpen U0 := Nf.toOpenSubgroup.isOpen.inter
    (isOpen_biInter_finset fun i _ => (M i).toOpenSubgroup.isOpen)
  have hU01 : (1 : F) ∈ U0 := ⟨one_mem Nf, Set.mem_iInter₂.mpr fun i _ => one_mem (M i)⟩
  obtain ⟨N0, hN0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU0o hU01
  apply dist_eq_zero_of_coset_indicators p Q (N0 : Subgroup F) N0.toOpenSubgroup.isOpen f
    (fun x k hk => hNf x k (hN0 hk).1)
  intro z hz f' hf'
  obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (ht hz)
  set d : F := (i : F) with hdef
  have hd : f d ≠ 0 := i.2
  have hN0M : ∀ k ∈ (N0 : Subgroup F), k ∈ (M d : Subgroup F) := fun k hk =>
    Set.mem_iInter₂.mp (hN0 hk).2 i hi
  have hyO : ∀ y, z⁻¹ * y ∈ (N0 : Subgroup F) → y ∈ O d := by
    intro y hy
    have h1 : d⁻¹ * y ∈ (M d : Subgroup F) := by
      have := (M d : Subgroup F).mul_mem hzi (hN0M _ hy)
      simpa [mul_assoc] using this
    have h3 := hM d hd _ h1
    simpa using h3
  have hzO : z ∈ O d := hyO z (by rw [inv_mul_cancel]; exact one_mem _)
  have hN0V : ∀ k ∈ (N0 : Subgroup F), k ∈ V d := by
    intro k hk
    have h1 : z * k ∈ V d := hOV d hd (hyO _ (by simpa using hk))
    have h2 : z ∈ V d := hOV d hd hzO
    have := (V d).mul_mem ((V d).inv_mem h2) h1
    simpa using this
  have hzN : z ∉ (N0 : Subgroup F) := by
    intro hzN
    exact hO1 d hd (hyO 1 (by simpa using (N0 : Subgroup F).inv_mem hzN))
  set W := Subgroup.closure ({z} ∪ ((N0 : Subgroup F) : Set F)) with hW
  have hWV : W ≤ V d := (Subgroup.closure_le _).mpr
    (Set.union_subset (Set.singleton_subset_iff.mpr (hOV d hd hzO)) (fun k hk => hN0V k hk))
  have hWo : IsOpen (W : Set F) := by
    apply Subgroup.isOpen_of_mem_nhds W (g := 1)
    exact Filter.mem_of_superset (N0.toOpenSubgroup.isOpen.mem_nhds (one_mem _))
      (fun k hk => Subgroup.subset_closure (Or.inr hk))
  have hAbW : HasAbelianisationCoordinates p W := hAb W hWo
  obtain ⟨⟨a, ha⟩, hprim⟩ := levelSubgroup_closure_subset_and_coset_notMem p hP (N0 : Subgroup F) N0.toOpenSubgroup.isOpen
    inferInstance z hzN hAbW
  have hzW : z ∈ W := Subgroup.subset_closure (Or.inl rfl)
  have hyW : ∀ y, z⁻¹ * y ∈ (N0 : Subgroup F) → y ∈ W := fun y hy => by
    have := W.mul_mem hzW (Subgroup.subset_closure (Or.inr hy))
    simpa using this
  have hG : ∀ y, z⁻¹ * y ∈ (N0 : Subgroup F) → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z' : F,
      y⁻¹ * z' ∈ NN p n₀ W → ∀ g : LocallyConstant F ℂ_[p],
        IsInd p g {x | z'⁻¹ * x ∈ NN p n W} → Q g = 0 := fun y hy =>
    hO2 d hd y (hyO y hy) W hWo hWV (hyW y hy) (hprim y hy)
  choose! n0 hn0 using hG
  set C : Set F := {x | z⁻¹ * x ∈ (N0 : Subgroup F)} with hC
  have hCc : IsCompact C :=
    (((N0 : Subgroup F).isClosed_of_isOpen N0.toOpenSubgroup.isOpen).preimage
      (continuous_const.mul continuous_id)).isCompact
  have hNNo : ∀ n, IsOpen (NN p n W) := fun n => by
    obtain ⟨K, hK1, hK2⟩ := exists_isOpen_subgroup_eq_levelSubgroup p hWo hAbW n
    rw [← hK1]; exact hK2
  have hcov2 : C ⊆ ⋃ y : C, {x | (y : F)⁻¹ * x ∈ NN p (n0 y) W} := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by
      show x⁻¹ * x ∈ NN p (n0 x) W
      rw [inv_mul_cancel]
      exact ⟨W.one_mem, fun lam hlam => by rw [isHom_map_one₂ p hlam, norm_zero]; positivity⟩⟩
  obtain ⟨t2, ht2⟩ := hCc.elim_finite_subcover
    (fun y : C => {x | (y : F)⁻¹ * x ∈ NN p (n0 y) W})
    (fun y => (hNNo _).preimage (continuous_const.mul continuous_id)) hcov2
  set ns := max a (t2.sup fun y => n0 y) with hns
  obtain ⟨Ks, hKs1, hKs2⟩ := exists_isOpen_subgroup_eq_levelSubgroup p hWo hAbW ns
  apply dist_eq_zero_of_coset_indicators p Q Ks hKs2 f'
  · intro x k hk
    have hkN : k ∈ (N0 : Subgroup F) :=
      ha (levelSubgroup_anti p (le_max_left _ _) (by rw [← hKs1]; exact hk))
    have hiff : z⁻¹ * (x * k) ∈ (N0 : Subgroup F) ↔ z⁻¹ * x ∈ (N0 : Subgroup F) := by
      rw [← mul_assoc]; exact (N0 : Subgroup F).mul_mem_cancel_right hkN
    by_cases hx : z⁻¹ * x ∈ (N0 : Subgroup F)
    · rw [(hf' (x * k)).1 (hiff.mpr hx), (hf' x).1 hx]
    · rw [(hf' (x * k)).2 (fun h => hx (hiff.mp h)), (hf' x).2 hx]
  · intro z' hz' g hg
    have hz'C : z' ∈ C := by
      by_contra hn; exact hz' ((hf' z').2 hn)
    obtain ⟨y, hy, hyz⟩ := Set.mem_iUnion₂.mp (ht2 hz'C)
    have hle : n0 y ≤ ns := le_max_of_le_right (Finset.le_sup (f := fun y : C => n0 y) hy)
    refine hn0 y y.2 ns hle z' hyz g ?_
    rw [← hKs1]; exact hg

theorem automorphismFamilyMoments_of_descent (hNEO : NEOpen_Cut p) (hG5 : GroupGrowthOrderDescent p) : AutomorphismFamilyMoments p := by
  intro F _ _ _ _ _ _ I φ χ Q j hφ hP hχ hV hconj f hf
  classical
  apply dist_eq_zero_of_local_vanishing p Q hP (fun V hVo => (hV V hVo).1) f
  intro d hd
  have hdZ : ∃ a, d ∉ EigenclassElements p (φ a) := by
    by_contra hn
    push_neg at hn
    exact hd (hf d hn)
  obtain ⟨a, hdZ⟩ := hdZ
  have hTH : TopHyp p (φ a) (χ a) Q j :=
    ⟨hφ a, hP, hχ a, fun V hVo => ⟨(hV V hVo).1, (hV V hVo).2.1, (hV V hVo).2.2.1,
      (hV V hVo).2.2.2.1, (hV V hVo).2.2.2.2.1, ((hV V hVo).2.2.2.2.2 a).1,
      ((hV V hVo).2.2.2.2.2 a).2⟩, hconj⟩
  obtain ⟨hstep, hvan⟩ := hG5 F (φ a) (χ a) Q j hTH
  have hPP1 : PP p (φ a) Q 1 :=
    primitive_growth_order_one_of_descent p hstep j (primitive_growth_order_of_hasCosetGrowthOrder p (fun V hVo => (hV V hVo).2.2.2.1))
  simp only [EigenclassElements, Set.mem_setOf_eq, not_forall] at hdZ
  obtain ⟨V, hVo, hdV, hne⟩ := hdZ
  have hOV : PowerTrivialModLevel p (φ a) V := ((hV V hVo).2.2.2.2.2 a).2
  obtain ⟨O, hOo, hdO, hOVs, hO2⟩ := hNEO F (φ a) V (hφ a) hVo (hV V hVo).1 hOV d hdV hne
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hOo.preimage (continuous_mul_left d)) (show d * 1 ∈ O by rw [mul_one]; exact hdO)
  refine ⟨V, O, M, hVo, hOVs, fun h1 => not_isNotEigenvector_one_of_powerTrivial p hOV (hO2 1 h1), ?_, fun k hk => hM hk⟩
  intro z hz W hWo hWV hzW hprim
  exact hvan hPP1 W z hWo hzW hprim (isNotEigenvector_of_le p (hφ a) hOV hWV hzW (hO2 z hz))

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
