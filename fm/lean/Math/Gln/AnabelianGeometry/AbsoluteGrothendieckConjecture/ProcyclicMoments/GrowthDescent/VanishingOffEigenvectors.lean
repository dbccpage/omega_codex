import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.CosetVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.ProcyclicCosets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.TwoEigenforms

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem hasGrowthOrderAt_mono {Q : Dist p F} {i i' : ℕ} (h : i ≤ i') {V : Subgroup F} {z : F}
    (hP : HasGrowthOrderAt p Q i V z) : HasGrowthOrderAt p Q i' V z := by
  obtain ⟨n₀, C, hC⟩ := hP
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine ⟨n₀, max C 0, fun k hk z' hz' f hf => (hC k hk z' hz' f hf).trans ?_⟩
  exact mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hp1 (Nat.mul_le_mul_right k h))
    (by positivity) (le_max_right _ _)

theorem primitive_growth_order_mono {φ : MulAut F} {Q : Dist p F} {i i' : ℕ} (h : i ≤ i')
    (hP : PP p φ Q i) : PP p φ Q i' :=
  fun V z h1 h2 h3 h4 => hasGrowthOrderAt_mono p h (hP V z h1 h2 h3 h4)

theorem primitive_growth_order_of_hasCosetGrowthOrder {φ : MulAut F} {Q : Dist p F} {j : ℕ}
    (hB : ∀ V : Subgroup F, IsOpen (V : Set F) → HasCosetGrowthOrder p Q j V) : PP p φ Q j := by
  intro V z hV hz _ _
  obtain ⟨c, hc⟩ := hB V hV
  refine ⟨0, (p : ℝ) ^ c, fun k _ z' hz' f hf => ?_⟩
  have hz'V : z' ∈ V := by
    have := V.mul_mem hz hz'.1
    simpa using this
  refine (hc k z' hz'V f hf).trans (le_of_eq ?_)
  rw [pow_add, mul_comm]

theorem primitive_growth_order_one_of_descent {φ : MulAut F} {Q : Dist p F}
    (hstep : ∀ i : ℕ, PP p φ Q (i + 2) → PP p φ Q (i + 1)) (j : ℕ) (hj : PP p φ Q j) :
    PP p φ Q 1 := by
  have key : ∀ m : ℕ, PP p φ Q (m + 1) → PP p φ Q 1 := by
    intro m
    induction m with
    | zero => exact id
    | succ m ih => intro h; exact ih (hstep m h)
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; exact primitive_growth_order_mono p (Nat.zero_le 1) hj
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hpos
    rw [hm, Nat.add_comm] at hj
    exact key m hj

theorem continuous_mulAut_pow₆ {φ : MulAut F} (hφ : Continuous φ) (n : ℕ) :
    Continuous (φ ^ n : MulAut F) := by
  induction n with
  | zero =>
    have : ((φ ^ 0 : MulAut F) : F → F) = id := by funext x; simp
    rw [this]; exact continuous_id
  | succ n ih =>
    have : ((φ ^ (n + 1) : MulAut F) : F → F) = (φ ^ n : MulAut F) ∘ φ := by
      funext x; rw [pow_succ, MulAut.mul_apply]; rfl
    rw [this]; exact ih.comp hφ

theorem isNotEigenvector_of_le {φ : MulAut F} (hφ : Continuous φ) {V W : Subgroup F} {y : F}
    (hO : PowerTrivialModLevel p φ V) (hWV : W ≤ V) (hyW : y ∈ W) (h : IsNotEigenvector p φ V y) : IsNotEigenvector p φ W y := by
  rintro ⟨j, u, hK, he⟩
  obtain ⟨c, hc⟩ := hO
  set T : MulAut F := φ ^ p ^ j with hTdef
  have hT : Continuous T := continuous_mulAut_pow₆ hφ _
  have hit : ∀ m : ℕ, ∀ lam, IsHom p W lam → lam ((T ^ m) y) = u ^ m * lam y := by
    intro m
    induction m with
    | zero => intro lam _; simp
    | succ m ih =>
      intro lam hlam
      have hg : IsHom p W (fun x => lam (T x)) := e_hom_T p T hT hK hlam
      have h1 := ih (fun x => lam (T x)) hg
      rw [pow_succ', MulAut.mul_apply, h1, he lam hlam]
      ring
  apply h
  refine ⟨j + c, u ^ p ^ c, (hc j).1, fun lam hlam => ?_⟩
  have hpow : (φ ^ p ^ (j + c) : MulAut F) = T ^ (p ^ c) := by
    rw [hTdef, ← pow_mul, pow_add]
  rw [hpow]
  exact hit _ lam (isHom_mono₂ p hlam hWV)

theorem not_isNotEigenvector_one_of_powerTrivial {φ : MulAut F} {V : Subgroup F} (hO : PowerTrivialModLevel p φ V) : ¬ IsNotEigenvector p φ V 1 := by
  obtain ⟨c, hc⟩ := hO
  intro h
  apply h
  refine ⟨0 + c, 0, (hc 0).1, fun lam hlam => ?_⟩
  rw [map_one, isHom_map_one₂ p hlam, zero_mul]

end Group

theorem descentToClosedGroup_holds₂ : FinalStep p := by
  intro hNEO hG5 F _ _ _ _ _ _ φ χ Q j hφ hP hχ hV hconj f hf
  classical
  have hTH : TopHyp p φ χ Q j := ⟨hφ, hP, hχ, hV, hconj⟩
  obtain ⟨hstep, hvan⟩ := hG5 F φ χ Q j hTH
  have hPP1 : PP p φ Q 1 :=
    primitive_growth_order_one_of_descent p hstep j (primitive_growth_order_of_hasCosetGrowthOrder p (fun V hVo => (hV V hVo).2.2.2.1))
  have hVan := hvan hPP1
  have hB : ∀ d, f d ≠ 0 → ∃ (V : Subgroup F) (O : Set F) (M : OpenNormalSubgroup F),
      IsOpen (V : Set F) ∧ O ⊆ V ∧ (∀ z ∈ O, IsNotEigenvector p φ V z) ∧
        ∀ k ∈ (M : Subgroup F), d * k ∈ O := by
    intro d hd
    have hdZ : d ∉ EigenclassElements p φ := fun h => hd (hf d h)
    simp only [EigenclassElements, Set.mem_setOf_eq, not_forall] at hdZ
    obtain ⟨V, hVo, hdV, hne⟩ := hdZ
    obtain ⟨O, hOo, hdO, hOV, hO2⟩ :=
      hNEO F φ V hφ hVo (hV V hVo).1 (hV V hVo).2.2.2.2.2.2 d hdV hne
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
  have hOd : PowerTrivialModLevel p φ (V d) := (hV (V d) (hVo d hd)).2.2.2.2.2.2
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
    exact not_isNotEigenvector_one_of_powerTrivial p hOd (hO2 d hd 1 h1)
  set W := Subgroup.closure ({z} ∪ ((N0 : Subgroup F) : Set F)) with hW
  have hWV : W ≤ V d := (Subgroup.closure_le _).mpr
    (Set.union_subset (Set.singleton_subset_iff.mpr (hOV d hd hzO)) (fun k hk => hN0V k hk))
  have hWo : IsOpen (W : Set F) := by
    apply Subgroup.isOpen_of_mem_nhds W (g := 1)
    exact Filter.mem_of_superset (N0.toOpenSubgroup.isOpen.mem_nhds (one_mem _))
      (fun k hk => Subgroup.subset_closure (Or.inr hk))
  have hAbW : HasAbelianisationCoordinates p W := (hV W hWo).1
  obtain ⟨⟨a, ha⟩, hprim⟩ := levelSubgroup_closure_subset_and_coset_notMem p hP (N0 : Subgroup F) N0.toOpenSubgroup.isOpen
    inferInstance z hzN hAbW
  have hzW : z ∈ W := Subgroup.subset_closure (Or.inl rfl)
  have hyW : ∀ y, z⁻¹ * y ∈ (N0 : Subgroup F) → y ∈ W := fun y hy => by
    have := W.mul_mem hzW (Subgroup.subset_closure (Or.inr hy))
    simpa using this
  have hG : ∀ y, z⁻¹ * y ∈ (N0 : Subgroup F) → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z' : F,
      y⁻¹ * z' ∈ NN p n₀ W → ∀ g : LocallyConstant F ℂ_[p],
        IsInd p g {x | z'⁻¹ * x ∈ NN p n W} → Q g = 0 := by
    intro y hy
    exact hVan W y hWo (hyW y hy) (hprim y hy)
      (isNotEigenvector_of_le p hφ hOd hWV (hyW y hy) (hO2 d hd y (hyO y hy)))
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
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
