import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.EntropyCone
import Gln.ForMathlib.Entropy.Basic

open Function Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace ModP

open EntropyCone

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X]
  [EntropyCone X] {α β γ δ : Type} {Z : SampleSpace → α}
  {Z' : SampleSpace → β} {x x' y y' u : X} {I J : Finset Site} {g : LocalPerm}

local notation "F" I:max => point X (PartitionProfile.block 1 I)

theorem dependsOnVar_block : DependsOnVar (F I) (pattern I) := fun g hg => by
  rw [smul_point,
    PartitionProfile.smul_ofCoeffs_of_smul_pattern_eq hg (Finsupp.support_indicator_subset ..)]
  exact fun _ => by simp [Finsupp.indicator_apply, ite_nonneg]

theorem independent_pattern (disjoint : Disjoint I J) : Independent (pattern I) (pattern J) :=
  independent_of_dependsOn_of_disjoint (dependsOn_pattern I) (dependsOn_pattern J) disjoint

theorem block_union (disjoint : Disjoint I J) : F (I ∪ J) = F I ∔ F J := by
  rw [← point_add]
  exact congrArg (point X <| .ofCoeffs ·)
    (by ext; grind [Finsupp.add_apply, Finsupp.indicator_apply, Finset.disjoint_left])

variable (X Z) in
noncomputable def EntropyCone.info : X :=
  condProj Z (F (Classical.epsilon fun I : Finset Site => DependsOn Z (I : Set Site)))

noncomputable abbrev EntropyCone.oppositeInfo (I : Finset Site) : X := point X (.block (-1) I)

export EntropyCone (info oppositeInfo)

theorem info_eq_condProj (hZ : DependsOn Z (I : Set Site)) : info X Z = condProj Z (F I) := by
  have more {I : Finset Site} (J) (hZ : DependsOn Z (I : Set Site)) :
      condProj Z (F (J ∪ I)) = condProj Z (F I) := by
    rw [← Finset.sdiff_union_self_eq_union, block_union Finset.sdiff_disjoint]
    exact (independent_pattern Finset.sdiff_disjoint).condProj_coneAdd dependsOnVar_block
      dependsOnVar_block (Discrete.dependsOn_iff_factorsThrough.1 hZ)
  rw [info, ← more I (Classical.epsilon_spec (⟨I, hZ⟩ : IsLocal Z)), Finset.union_comm, more _ hZ]

theorem info_pattern : info X (pattern I) = F I :=
  (info_eq_condProj (dependsOn_pattern I)).trans dependsOnVar_block.condProj_eq_self

theorem EntropyCone.oppositeInfo_eq (disjoint : Disjoint J I) :
    oppositeInfo I = info X (pattern J) ∔ oppositeInfo (J ∪ I) := by
  rw [info_pattern, ← point_add]
  exact congrArg (point X <| .ofCoeffs ·)
    (by ext; grind [Finsupp.add_apply, Finsupp.indicator_apply, Finset.disjoint_left])

instance : IsCentered (info X Z) := inferInstanceAs (IsCentered (condProj ..))

theorem info_congr (h : Z.FactorsThrough Z') (h' : Z'.FactorsThrough Z) : info X Z = info X Z' := by
  have blocks (s) : DependsOn Z s ↔ DependsOn Z' s :=
    ⟨fun hZ _ _ eq => h' (hZ eq), fun hZ' _ _ eq => h (hZ' eq)⟩
  have points (u : X) : condProj Z u = condProj Z' u :=
    ((dependsOnVar_condProj Z u).mono h).eq_condProj_of_dist_le
      (((dependsOnVar_condProj Z' u).mono h').dist_condProj_le u)
  simp only [info, blocks, points]

theorem info_comp_of_injective {f : α → β} (hf : Injective f) : info X (f ∘ Z) = info X Z :=
  info_congr (FactorsThrough.rfl.comp_left f) fun _ _ h => hf h

theorem smul_info (g : LocalPerm) (hZ : IsLocal Z) : g • info X Z = info X (g • Z) := by
  obtain ⟨I, hI, hg⟩ := hZ.exists_dependsOn_mem_localPermsOn g
  rw [info_eq_condProj hI, info_eq_condProj (dependsOn_smul hg hI), smul_condProj, smul_point,
    PartitionProfile.smul_block hg]

theorem info_eq_smul (reads : Setoid.ker Z = Setoid.ker (g • pattern I)) :
    info X Z = g • info X (pattern I) :=
  (info_congr reads.ge reads.le).trans (smul_info g (isLocal_pattern I)).symm

theorem dependsOnVar_info (hZ : IsLocal Z) : DependsOnVar (info X Z) Z := fun g hg => by
  rw [smul_info g hZ, hg]

theorem info_pair (h : Independent Z Z') : info X (pair Z Z') = info X Z ∔ info X Z' := by
  obtain ⟨I, hI⟩ := h.left
  obtain ⟨g, fixes, J, disjoint, hJ⟩ := h.exists_fixing_dependsOn I
  rw [← fixes] at hI
  have both : DependsOn (g • pair Z Z') ↑(I ∪ J) :=
    fun _ _ eq => Prod.ext (hI.mono (by simp) eq) (hJ.mono (by simp) eq)
  apply MulAction.injective g
  simp only [group_smul_coneAdd, smul_info g, h.left, h.right, h.left.prodMk h.right]
  rw [info_eq_condProj hI, info_eq_condProj hJ, info_eq_condProj both, block_union disjoint]
  exact (independent_pattern disjoint).condProj_pair_coneAdd dependsOnVar_block dependsOnVar_block
    (Discrete.dependsOn_iff_factorsThrough.1 hI) (Discrete.dependsOn_iff_factorsThrough.1 hJ)

theorem info_const (a : α) : info X (fun _ => a) = 0 := by
  have fixed := dependsOnVar_info (X := X) (.const a)
  have apart := (IsLocal.const a).independent_unit.comp id fun _ => a
  simpa [inner_self] using apart.inner_eq_zero fixed fixed

theorem norm_sq_le_inner_info (hZ : IsLocal Z) (h : Z'.FactorsThrough Z) :
    ‖info X Z'‖ ^ 2 ≤ ⟪info X Z, info X Z'⟫ := by
  obtain ⟨I, hI⟩ := hZ
  rw [info_eq_condProj hI, info_eq_condProj fun _ _ eq => h (hI eq), ← inner_condProj_self]
  exact ((dependsOnVar_condProj Z' _).mono h).inner_le_inner_condProj _

theorem info_add_comp_coneAdd_info [AddCommGroup β] {E : SampleSpace → β} (hE : Uniform E)
    (hEZ : Independent E Z)
    (κ : α → β) : info X (E + κ ∘ Z) ∔ info X Z = info X E ∔ info X Z := by
  rw [← info_pair (hE.add_comp_and_independent hEZ κ).2, ← info_pair hEZ]
  apply info_congr <;> intro ω ω' <;> simp only [pair, Pi.add_apply, comp_apply] <;> grind

section Uniform

variable (hZ : Uniform Z)
include hZ

theorem _root_.Discrete.Uniform.exists_profile : ∃ x, ∀ (X : Type 1) [CatZeroCone X]
    [MulAction LocalPerm X] [EntropyCone X], point X x = info X Z := by
  obtain ⟨g, I, reads⟩ := hZ.exists_ker_eq_ker_smul
  exact ⟨g • .block 1 I, fun X _ _ _ => by rw [info_eq_smul reads, info_pattern, smul_point]⟩

theorem _root_.Discrete.Uniform.condProj_info (h : Z'.FactorsThrough Z) :
    condProj Z' (info X Z) = info X Z' := by
  obtain ⟨g, I, reads⟩ := hZ.exists_ker_eq_ker_smul
  have on_I : DependsOn (g⁻¹ • Z') ↑I := by
    rw [Discrete.dependsOn_iff_factorsThrough, ← inv_smul_smul g (pattern I)]
    exact fun _ _ eq => h (reads.ge eq)
  apply MulAction.injective g⁻¹
  calc g⁻¹ • condProj Z' (info X Z) = condProj (g⁻¹ • Z') (F I) := by
        rw [smul_condProj, info_eq_smul reads, inv_smul_smul, info_pattern]
    _ = g⁻¹ • info X Z' := by
        rw [← info_eq_condProj on_I, smul_info _ (hZ.isLocal.of_factorsThrough h)]

theorem _root_.Discrete.Uniform.inner_info (h : Z'.FactorsThrough Z) :
    ⟪info X Z, info X Z'⟫ = ‖info X Z'‖ ^ 2 := by
  rw [← hZ.condProj_info h, inner_condProj_self]

end Uniform

variable [IsCentered y]

theorem DependsOnVar.inner_info_pair (hy : DependsOnVar y Z') (h : Independent Z Z') :
    ⟪y, info X (pair Z Z')⟫ = ⟪y, info X Z'⟫ := by
  rw [info_pair h, inner_comm, inner_comm y]
  exact h.inner_coneAdd_left (dependsOnVar_info h.left) (dependsOnVar_info h.right) hy

section

variable (hZ : Uniform Z) (hy : IsFinitelySupported y)
include hZ hy

theorem inner_info_nonneg : 0 ≤ ⟪info X Z, y⟫ := by
  obtain ⟨_, _⟩ := And.intro hZ.finite hZ.nonempty
  obtain ⟨_⟩ := nonempty_commRing α
  obtain ⟨J, hy⟩ := hy
  replace hy := hy.pair_right Z
  obtain ⟨D, hD, fresh⟩ := (hZ.isLocal.prodMk (isLocal_pattern J)).exists_uniform_independent α
  have fresh' : Independent (D + Z) (pair Z (pattern J)) :=
    (hD.add_comp_and_independent fresh Prod.fst).2
  have unseen {D : SampleSpace → α} (fresh : Independent D (pair Z (pattern J))) :
      ⟪y, info X D⟫ = 0 :=
    fresh.symm.inner_eq_zero hy (dependsOnVar_info fresh.left)
  have same : info X (Z + D) ∔ info X D = info X Z ∔ info X D :=
    info_add_comp_coneAdd_info hZ fresh.of_pair_left.symm id
  calc 0 = ⟪y, info X (D + Z)⟫ + ⟪y, info X D⟫ := by rw [unseen fresh, unseen fresh', add_zero]
    _ ≤ ⟪info X D ∔ info X Z, y⟫ := by
        grw [inner_add_inner_le, add_comm D, same, coneAdd_comm, inner_comm]
    _ = _ := fresh.inner_coneAdd_left (dependsOnVar_info fresh.left)
        ((dependsOnVar_info hZ.isLocal).pair_left _) hy

theorem inner_info_le_inner_info (hZ' : Uniform Z') (h : Z'.FactorsThrough Z) :
    ⟪y, info X Z'⟫ ≤ ⟪y, info X Z⟫ := by
  have := hZ'.nonempty
  obtain ⟨f, rfl⟩ := (factorsThrough_iff Z').1 h
  obtain ⟨_, r, bijective⟩ := hZ.isBalanced_of_comp hZ'
  have both : Uniform (pair (f ∘ Z) (r ∘ Z)) := hZ.comp (.of_bijective bijective)
  calc _ ≤ ⟪y, info X (f ∘ Z)⟫ + ⟪info X (r ∘ Z), y⟫ :=
        le_add_of_nonneg_right (inner_info_nonneg both.snd hy)
    _ ≤ ⟪y, info X (pair (f ∘ Z) (r ∘ Z))⟫ := by
        grw [inner_comm _ y, inner_add_inner_le, info_pair both.independent]
    _ = _ := congrArg _ (info_comp_of_injective bijective.1)

end

section Families

variable {σ : Type} {α : σ → Type} {Z : ∀ i, SampleSpace → α i} {x x' : σ → X}
  (h : Uniform (tuple Z))
include h

theorem inner_coneSum_of_independent [∀ i, IsCentered (x i)]
    (hx : ∀ i, DependsOnVar (x i) (Z i)) [∀ i, IsCentered (x' i)]
    (hx' : ∀ i, DependsOnVar (x' i) (Z i)) (s : Finset σ) :
    ⟪coneSum s x, coneSum s x'⟫ = ∑ i ∈ s, ⟪x i, x' i⟫ := by
  let On (t : Finset σ) (u : X) := IsCentered u ∧ DependsOnVar u (tuple fun j : t => Z j)
  have add {i} {t : Finset σ} {hi y u} [IsCentered y] [IsCentered u] (hy : DependsOnVar y (Z i))
      (hu : DependsOnVar u (tuple fun j : t => Z j)) : On (t.cons i hi) (y ∔ u) := by
    refine ⟨inferInstance, .coneAdd (hy.mono ?_) (hu.mono ?_)⟩ <;>
      simp +contextual [FactorsThrough, funext_iff, tuple]
  have empty : On ∅ 0 := ⟨inferInstance, .zero _⟩
  let P t u u' := ⟪u, u'⟫ = ∑ i ∈ t, ⟪x i, x' i⟫ ∧ On t u ∧ On t u'
  refine (coneSum_induction_on₂ (P := P) s ⟨by simp, empty, empty⟩ ?_).1
  rintro i - t hi u u' ⟨eq, ⟨_, hu⟩, _, hu'⟩
  refine ⟨?_, add (hx i) hu, add (hx' i) hu'⟩
  rw [Finset.sum_cons, (h.independent_of_notMem hi).inner_coneAdd_coneAdd (hx i) hu (hx' i) hu', eq]

theorem info_tuple [Fintype σ] : info X (tuple Z) = coneSum .univ fun i => info X (Z i) := by
  trans info X (tuple fun j : (Finset.univ : Finset σ) => Z j)
  · apply info_congr <;> simp [FactorsThrough, funext_iff, tuple]
  refine coneSum_induction_on (P := fun (t : Finset σ) u => info X (tuple fun j : t => Z j) = u)
    _ ?_ ?_
  ·
    rw [← info_const (X := X) ()]
    exact info_congr (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
  ·
    rintro i - t hi _ rfl
    rw [← info_pair (h.independent_of_notMem hi)]
    apply info_congr <;> simp +contextual [FactorsThrough, funext_iff, pair, tuple]

end Families

end ModP
