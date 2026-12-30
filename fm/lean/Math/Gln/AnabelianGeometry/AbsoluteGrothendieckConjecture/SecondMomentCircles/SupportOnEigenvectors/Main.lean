import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.CosetVanishing
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.SecondMomentDistributions.MM
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section

variable (p : ℕ) [Fact p.Prime]

def twoEigenformsAtNonEigenvector : Prop :=
  ∀ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F),
    Continuous φ → ∀ V : Subgroup F, IsOpen (V : Set F) → HasPrincipalUnitEigenvalues p φ V → ∀ d : F, d ∈ V →
    (¬ ∃ (j : ℕ) (u : ℤ_[p]), Keeps (φ ^ p ^ j : MulAut F) V ∧
      ∀ lam, IsHom p V lam → lam ((φ ^ p ^ j : MulAut F) d) = u * lam d) → hasTwoEigenformsAt p φ V d

def cyclicOverOpenNormal : Prop :=
  ∀ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F],
    ProP p F → ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∀ x : F, x ∉ N →
    HasAbelianisationCoordinates p (Subgroup.closure ({x} ∪ (N : Set F))) →
    (∃ a : ℕ, NN p a (Subgroup.closure ({x} ∪ (N : Set F))) ⊆ N) ∧
      ∀ z, x⁻¹ * z ∈ N → z ∉ NN p 1 (Subgroup.closure ({x} ∪ (N : Set F)))

theorem picardReductionImplication_of (hG4 : GroupTwoEigenformLemma p) (hU1 : U1_Cut p) (hEIG : twoEigenformsAtNonEigenvector p)
    (hCYC : cyclicOverOpenNormal p) : SecondMomentOnCircles p := by
  intro F _ _ _ _ _ _ φ Q hφ hP hV hRat hPow hInv hconj f hf
  classical
  have hB : ∀ d, f d ≠ 0 → ∃ (V : Subgroup F) (O : Set F) (M : OpenNormalSubgroup F),
      IsOpen (V : Set F) ∧ O ⊆ V ∧ (∀ z ∈ O, hasTwoEigenformsAt p φ V z) ∧
        ∀ k ∈ (M : Subgroup F), d * k ∈ O := by
    intro d hd
    have hdZ : d ∉ EigenclassElements p φ := fun h => hd (hf d h)
    simp only [EigenclassElements, Set.mem_setOf_eq, not_forall] at hdZ
    obtain ⟨V, hVo, hdV, hne⟩ := hdZ
    have h2 := hEIG φ hφ V hVo (hV V hVo).2.2.2.2 d hdV hne
    obtain ⟨O, hOo, hdO, hOV, hO2⟩ := two_open p h2 hVo hdV
    obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (hOo.preimage (continuous_const_mul d)) (show d * 1 ∈ O by rw [mul_one]; exact hdO)
    exact ⟨V, O, M, hVo, hOV, hO2, fun k hk => hM hk⟩
  have : Nonempty (OpenNormalSubgroup F) :=
    ⟨(ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_univ
      (Set.mem_univ (1 : F))).choose⟩
  choose! V O M hVo hOV hO2 hM using hB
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
    have h1 : (1 : F) ∈ O d := hyO 1 (by simpa using (N0 : Subgroup F).inv_mem hzN)
    obtain ⟨_, lam, _, _, _, _, hl, _, _, _, _, _, _, hl1, _⟩ := hO2 d hd 1 h1
    exact hl1 (isHom_map_one₂ p hl)
  set W := Subgroup.closure ({z} ∪ ((N0 : Subgroup F) : Set F)) with hW
  have hWV : W ≤ V d := (Subgroup.closure_le _).mpr
    (Set.union_subset (Set.singleton_subset_iff.mpr (hOV d hd hzO)) (fun k hk => hN0V k hk))
  have hWo : IsOpen (W : Set F) := by
    apply Subgroup.isOpen_of_mem_nhds W (g := 1)
    exact Filter.mem_of_superset (N0.toOpenSubgroup.isOpen.mem_nhds (one_mem _))
      (fun k hk => Subgroup.subset_closure (Or.inr hk))
  obtain ⟨hAbW, -, -, -, hOW⟩ := hV W hWo
  obtain ⟨⟨a, ha⟩, hprim⟩ := hCYC hP (N0 : Subgroup F) N0.toOpenSubgroup.isOpen
    inferInstance z hzN hAbW
  obtain ⟨c, hc⟩ := hOW
  have hKc : Keeps (φ ^ p ^ c : MulAut F) W := by simpa using (hc 0).1
  have hzW : z ∈ W := Subgroup.subset_closure (Or.inl rfl)
  have hyW : ∀ y, z⁻¹ * y ∈ (N0 : Subgroup F) → y ∈ W := fun y hy => by
    have := W.mul_mem hzW (Subgroup.subset_closure (Or.inr hy))
    simpa using this
  have hG : ∀ y, z⁻¹ * y ∈ (N0 : Subgroup F) → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z' : F,
      y⁻¹ * z' ∈ NN p n₀ W → ∀ g : LocallyConstant F ℂ_[p],
        IsInd p g {x | z'⁻¹ * x ∈ NN p n W} → Q g = 0 := by
    intro y hy
    obtain ⟨j, lam, lam', u, u', hK, hl, hl', he, he', hu, hu', hne, hz1, hz2⟩ :=
      hasTwoEigenformsAt_of_le p hU1 (hO2 d hd y (hyO y hy)) hWV c hKc
    exact hG4 F φ Q hφ hP hV hRat hPow hInv hconj W y j lam lam' u u' hWo (hyW y hy)
      (hprim y hy) hK hl hl' he he' hu hu' hne hz1 hz2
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

end
end AbsoluteGrothendieck.SecondMomentDistributions.MM
