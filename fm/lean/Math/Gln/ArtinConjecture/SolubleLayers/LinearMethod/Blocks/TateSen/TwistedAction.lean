import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.ApproximateInverse
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tate
open Tilt Ann
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {I J J' : Ivl} {R n : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]
  [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K R n) {η c : ℝ} {U : Subgroup (Weil p)}

theorem annulusTwist_annulusTwist (v w : weil K) (k : ∀ s ∈ I, s + deg v.1 ∈ J') (h : ∀ s ∈ J', s + deg w.1 ∈ J) (x) :
    twA ρ v k (twA ρ w h x) = twA ρ (v * w) (fun s hs => by simpa [add_assoc] using h _ (k s hs)) x := by
  ext i
  simp only [annulusTwist_apply, map_sum, map_smul, mor_mor, map_mul, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

theorem annulusTwist_one (h : ∀ s ∈ J', s + deg (1 : weil K).1 ∈ J) (x) : twA ρ 1 h x = fun i => mor 1 h (x i) := by
  ext i; simp [annulusTwist_apply, Matrix.one_apply]

theorem inertiaTwist_apply (g : inertia K) (x i) : twI J ρ g x i = ∑ j, ρ (ofI g) i j • ia g.1 (x j) := by
  rw [twI, annulusTwist_apply, annulusAction_eq_of_deg_zero (deg_inertia g), Ann.act]; rfl

theorem inertiaTwist_mul (g h : inertia K) (x) : twI J ρ (g * h) x = twI J ρ g (twI J ρ h x) := by simp only [twI, annulusTwist_annulusTwist, map_mul]
theorem inertiaTwist_one (x) : twI J ρ 1 x = x := by ext; simp [inertiaTwist_apply, Matrix.one_apply]

theorem inertiaTwist_smul (g : inertia K) (b : Ann p R J) (x) : twI J ρ g (b • x) = ia g.1 b • twI J ρ g x := by
  ext; simp [inertiaTwist_apply, Finset.mul_sum]

theorem continuous_inertiaTwist {X : Type} [TopologicalSpace X] {g : X → inertia K} {f : X → n → Ann p R J} (hg : Continuous g) (hf : Continuous f) :
    Continuous fun x => twI J ρ (g x) (f x) := continuous_pi fun i => by
  simp only [inertiaTwist_apply]
  exact continuous_finsetSum _ fun j _ => ((ρ.continuous.comp (ofI.continuous.comp hg)).matrix_elem i j).smul
    (continuous_ia₂ (fun _ => deg_inertia _) hg.subtype_val ((continuous_apply j).comp hf))

theorem norm_inertiaTwist_sub_smul_le {g : inertia K} {ϑ : R} (h : ∀ i j, ‖(ρ (ofI g) - ϑ • 1 : Matrix n n R) i j‖ ≤ η) (x i) :
    ‖twI J ρ g x i - ϑ • ia g.1 (x i)‖ ≤ η * ‖x‖ := by
  have := (norm_nonneg _).trans (h i i)
  refine ueq (x := ∑ j, (ρ (ofI g) - ϑ • 1 : Matrix n n R) i j • ia g.1 (x j)) (norm_sum_le_of_forall_le₄ fun j => ?_) (by simp [inertiaTwist_apply, sub_smul, Matrix.one_apply])
  grw [norm_smul_le, h, norm_annulusAction_le, norm_le_pi_norm x]

instance : CompactSpace (inertia K) := isCompact_iff_compactSpace.1
  (isCompact_deg.inter_left ((InfiniteGalois.fixingSubgroup_isClosed K).preimage gal.continuous))

theorem exists_norm_inertiaTwist_le : ∃ N > 0, ∀ J g x, ‖twI J ρ g x‖ ≤ N * ‖x‖ := by
  obtain ⟨N, N0, h⟩ := (isCompact_range (f := fun (g : inertia K) i j => ρ (ofI g) i j) (ρ.continuous.comp ofI.continuous)).isBounded.exists_pos_norm_le
  simp only [Set.forall_mem_range, pi_norm_le_iff_of_nonneg N0.le] at h
  exact ⟨N, N0, fun J g x => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by simpa using norm_inertiaTwist_sub_smul_le ρ (ϑ := 0) (η := N) (g := g) (by simpa using h g) x i⟩

variable (p R n) in
def vectorRestrictCLM (h : I ≤ J) : (n → Ann p R J) →L[R] n → Ann p R I := .piMap fun _ => annulusRestrictCLM p R h
theorem vectorRestrictCLM_apply (h : I ≤ J) (x i) : vectorRestrictCLM p R n h x i = res h (x i) := rfl

theorem vectorRestrictCLM_inertiaTwist (h : I ≤ J) (g : inertia K) (x) : vectorRestrictCLM p R n h (twI J ρ g x) = twI I ρ g (vectorRestrictCLM p R n h x) := by
  ext; simp only [vectorRestrictCLM_apply, inertiaTwist_apply, map_sum, map_smul, res_annulusAction]

variable (U J) in
def CyclotomicKernelInvariants : Submodule R (n → Ann p R J) where
  carrier := {x | ∀ g : inertia K, g.1 ∈ cycKer p ⊓ U → twI J ρ g x = x}
  zero_mem' _ _ := map_zero _
  add_mem' a b g h := by rw [map_add, a g h, b g h]
  smul_mem' _ _ a g h := by rw [map_smul, a g h]

instance : CompleteSpace (CyclotomicKernelInvariants J ρ U) := IsClosed.completeSpace_coe (hs := by
  change IsClosed {x | ∀ g : inertia K, g.1 ∈ cycKer p ⊓ U → twI J ρ g x = x}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (twI J ρ g).2 continuous_id)

theorem D_le : D J ρ ≤ CyclotomicKernelInvariants J ρ U := fun _ h g k => h g k.1.2
theorem DU_inertia_eq_D : CyclotomicKernelInvariants J ρ (inertia K) = D J ρ := le_antisymm (fun _ h g k => h g ⟨⟨g.2.2, k⟩, g.2⟩) (D_le ρ)

theorem inertiaTwist_mem_cyclotomicKernelInvariants {γ : inertia K} (h : γ.1 ∈ U) {x} (k : x ∈ CyclotomicKernelInvariants J ρ U) : twI J ρ γ x ∈ CyclotomicKernelInvariants J ρ U := fun g hg => by
  have := congrArg (twI J ρ γ) (k (γ⁻¹ * g * γ) ⟨Subgroup.Normal.conj_mem' inferInstance _ hg.1 γ.1, U.mul_mem (U.mul_mem (U.inv_mem h) hg.2) h⟩)
  rwa [← inertiaTwist_mul, mul_assoc, mul_inv_cancel_left, inertiaTwist_mul] at this

theorem inertiaTwist_mem_invariants (γ : inertia K) {x} (k : x ∈ D J ρ) : twI J ρ γ x ∈ D J ρ := DU_inertia_eq_D (J := J) ρ ▸ inertiaTwist_mem_cyclotomicKernelInvariants ρ γ.2 (D_le ρ k)
theorem vectorRestrictCLM_mem_invariants (h : I ≤ J) {x} (k : x ∈ D J ρ) : vectorRestrictCLM p R n h x ∈ D I ρ := fun g hg => by rw [← vectorRestrictCLM_inertiaTwist, k g hg]

theorem isClosed_inertia : IsClosed (inertia K : Set (Weil p)) := (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace (inertia K)))).isClosed

section
variable (J) (cl : IsClosed (U : Set (Weil p))) (le : U ≤ inertia K)
include cl le

theorem exists_proj_cyclotomicKernelInvariants (c1 : 1 < c) : ∃ P : (n → Ann p R J) →L[R] CyclotomicKernelInvariants J ρ U, (∀ x ∈ CyclotomicKernelInvariants J ρ U, (P x).1 = x) ∧
    ∀ x y e, (∀ g : inertia K, g.1 ∈ cycKer p ⊓ U → ‖twI J ρ g x - y‖ ≤ e) → ‖(P x).1 - y‖ ≤ c * e := by
  have : CompactSpace ↥(cycKer p ⊓ U) := isCompact_iff_compactSpace.1 (isCompact_cycKer.inter_right cl)
  obtain ⟨μ⟩ := haar R J (inf_le_left (a := cycKer p) (b := U)) c1
  obtain ⟨N, -, hN⟩ := exists_norm_inertiaTwist_le ρ
  have ct (x) : Continuous fun g : ↥(cycKer p ⊓ U) => twI J ρ ⟨g.1, le g.2.2⟩ x := continuous_inertiaTwist ρ (by fun_prop) continuous_const
  obtain ⟨P, e⟩ := exists_proj μ (fun g => twI J ρ ⟨g.1, le g.2.2⟩) ct fun _ => hN _ _
  have near (x y r) (h : ∀ g : inertia K, g.1 ∈ cycKer p ⊓ U → ‖twI J ρ g x - y‖ ≤ r) : ‖P x - y‖ ≤ c * r := by
    rw [e]; exact μ.norm_mean_sub_le (ct x) fun g => h _ g.2
  refine ⟨P.codRestrict _ fun x g hg => ?_, fun x hx => ?_, near⟩
  · rw [e]; exact μ.mean_act (ct x) (twI J ρ g) (twI J ρ g).2 ⟨g.1, hg⟩ (inertiaTwist_smul ρ g) fun v => inertiaTwist_mul ρ g ⟨v.1, le v.2.2⟩ x
  · change P x = x
    simpa [sub_eq_zero] using near x x 0 fun g hg => by simp [hx g hg]

theorem exists_eq_inertiaCoboundary {z} (h : z ∈ InertiaCocycles J ρ) : ∃ x, ∀ g : inertia K, g.1 ∈ cycKer p ⊓ U → z g = inertiaCoboundary₃ J ρ x g := by
  have : CompactSpace ↥(cycKer p ⊓ U) := isCompact_iff_compactSpace.1 (isCompact_cycKer.inter_right cl)
  obtain ⟨μ⟩ := haar R J (inf_le_left (a := cycKer p) (b := U)) one_lt_two
  refine ⟨-μ.mean fun g => z ⟨g.1, le g.2.2⟩, fun g hg => ?_⟩
  rw [inertiaCoboundary_apply, map_neg, neg_sub_neg]
  exact μ.cocycle (F := fun g => z ⟨g.1, le g.2.2⟩) (h.1.comp (by fun_prop)) (twI J ρ g) (twI J ρ g).2 ⟨g.1, hg⟩ (inertiaTwist_smul ρ g) fun v => h.2 g ⟨v.1, le v.2.2⟩
end

variable (J) in
theorem exists_proj_invariants : ∃ P : (n → Ann p R J) →L[R] D J ρ, ∀ x ∈ D J ρ, (P x).1 = x := by
  rw [← DU_inertia_eq_D]; exact (exists_proj_cyclotomicKernelInvariants J ρ isClosed_inertia le_rfl one_lt_two).imp fun _ h => h.1

theorem inertiaCoboundary_mem_cocycles (x) : inertiaCoboundary₃ J ρ x ∈ InertiaCocycles J ρ :=
  ⟨(continuous_inertiaTwist ρ continuous_id (continuous_const (y := x))).sub continuous_const, fun v w => by simp only [inertiaCoboundary_apply, inertiaTwist_mul, map_sub]; abel⟩

theorem exists_normal {s : Set (Weil p)} (h : s ∈ 𝓝 1) : ∃ U : Subgroup (Weil p), U.Normal ∧ IsOpen (U : Set (Weil p)) ∧ ↑U ⊆ s ∧
    ∃ m > 0, ∀ g, deg g = 0 → g ^ m ∈ U := by
  obtain ⟨L, k1, k2, k3⟩ := exists_inertia_subset h
  have n : L.fixingSubgroup.Normal := L.restrictNormalHom_ker ▸ MonoidHom.normal_ker _
  have : (weil L).Normal := n.comap _
  have := Subgroup.quotient_finite_of_isOpen _ L.fixingSubgroup_isOpen
  exact ⟨inertia L, Subgroup.normal_inf_normal _ _, (L.fixingSubgroup_isOpen.preimage gal.continuous).inter ((isOpen_discrete {1}).preimage degHom.continuous),
    k3, _, Nat.pos_of_ne_zero L.fixingSubgroup.index_ne_zero_of_finite, fun g h =>
    mem_inertia.2 ⟨by rw [weil, Subgroup.mem_comap, map_pow]; exact Subgroup.pow_index_mem .., by simp [h]⟩⟩

theorem inertia_mem_nhds [FiniteDimensional ℚ_[p] K] : (inertia K : Set (Weil p)) ∈ 𝓝 1 :=
  inter_mem ((K.fixingSubgroup_isOpen.preimage gal.continuous).mem_nhds (weil K).one_mem) eventually_deg

theorem comm_mem [h : U.Normal] {γ : Weil p} (k : γ ∈ U) (g : Weil p) : (g * γ)⁻¹ * (γ * g) ∈ cycKer p ⊓ U :=
  ⟨mem_cycKer.2 ⟨by simp only [deg_mul, deg_inv]; ring, by rw [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, mul_comm]⟩,
    by simpa [mul_assoc] using mul_mem (inv_mem k) (h.conj_mem' _ k g)⟩

end ArtinSoluble.L.Blk.Tate
