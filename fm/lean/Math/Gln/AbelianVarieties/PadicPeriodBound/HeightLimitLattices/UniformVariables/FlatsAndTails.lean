import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Statement
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake

open Fintype Finset MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.Nm
open AbcFoundations HCone Classical
variable {F : Type} [Field F]

theorem nrmF (A : LeveledPartitionPartyModel F) {I : Finset Name} {Y : Var Name} (h : Y.IsVariableOn I) :
    nrm (A.F (LeveledPartitionParty.F Y)) ^ 2 = ent I Y := by
  rw [(A.mean_F ⟨I, LeveledPartitionParty.isOn_F h⟩).2, (LeveledPartitionParty.isOn_F h).norm_sq, (LeveledPartitionParty.oneChain_F h le_rfl).2]

theorem flat_fine_partitions (A : LeveledPartitionPartyModel F) {ι : Type} [Fintype ι] (I : ι → Finset Name)
    (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j)) :
    ∃ Ψ : (ι → ℝ≥0) → A.M.F, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧ (∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a) ∧
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ i, ent (I i) (fine (I i)) * ((a i : ℝ) - b i) ^ 2) ∧
      ∀ J : Finset ι, Ψ ((J : Set ι).indicator 1) = A.F (LeveledPartitionParty.F (J.inf fun i => fine (I i))) := by
  have top : ∀ i, (LeveledPartitionParty.F (fine (I i))).IsOn (I i) := fun i => LeveledPartitionParty.isOn_F le_rfl
  have top' : ∀ i, (LeveledPartitionParty.FT ⊤ (I i)).IsOn (I i) := fun i => LeveledPartitionParty.isOn_variablePartition le_top
  have comm : Fil.Comm (fun i => A.F (LeveledPartitionParty.F (fine (I i)))) (fun i => A.F (LeveledPartitionParty.FT ⊤ (I i))) := by
    refine ⟨fun i => A.opp_top _, fun i j => ?_⟩
    by_cases h : j = i
    · subst h
      exact ⟨(A.opp_top _).keeps_left, (A.opp_top _).keeps_right⟩
    · rw [(A.opp_top _).keeps_iff_par, (A.opp_top _).keeps_iff_par, Par, Par,
        A.inner_eq_zero_of_disjoint₂ (top j) (top i) (hd _ _ h), A.inner_eq_zero_of_disjoint₂ (top j) (top' i) (hd _ _ h),
        A.inner_eq_zero_of_disjoint₂ (top' j) (top i) (hd _ _ h), A.inner_eq_zero_of_disjoint₂ (top' j) (top' i) (hd _ _ h)]
      simp
  obtain ⟨ν, _, Φ, hΦ⟩ := comm.exists_flat
  have mem : ∀ i, MemLp (fun ω : ι → ℝ => ω i) 2 ν := fun i => Φ.memLp (hΦ i)
  have ex : ∀ a : ι → ℝ≥0, ∃ x, Φ.Rep (fun ω => ∑ i, (a i : ℝ) * ω i) x := fun a =>
    Φ.ex (by fun_prop) (memLp_finset_sum _ fun i _ => (mem i).const_mul _)
  choose Ψ hΨ using ex
  have gram : ∀ i j, ∫ ω, ω i * ω j ∂ν = if i = j then ent (I i) (fine (I i)) else 0 := fun i j => by
    rw [← Φ.ip_eq (hΦ i) (hΦ j)]
    split_ifs with h
    · subst h; rw [coneInner_self, nrmF A le_rfl]
    · exact A.inner_eq_zero_of_disjoint₂ (top i) (top j) (hd _ _ h)
  refine ⟨Ψ, fun a b => ?_, fun c a => ?_, fun a b => ?_, fun J => ?_⟩
  · refine Fil.Flat.unique (hΨ _) ?_
    convert Φ.add (hΨ a) (hΨ b) using 2
    simp [add_mul, Finset.sum_add_distrib]
  · refine Fil.Flat.unique (hΨ _) ?_
    convert Φ.smul c (hΨ a) using 2
    simp [Finset.mul_sum, mul_assoc]
  · rw [Fil.Flat.dist_sq (hΨ a) (hΨ b)]
    have e : ∀ ω : ι → ℝ, (∑ i, (a i : ℝ) * ω i - ∑ i, (b i : ℝ) * ω i) ^ 2 =
        ∑ i, ∑ j, (((a i : ℝ) - b i) * ((a j : ℝ) - b j)) * (ω i * ω j) := fun ω => by
      rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have int : ∀ i j, Integrable (fun ω : ι → ℝ =>
        (((a i : ℝ) - b i) * ((a j : ℝ) - b j)) * (ω i * ω j)) ν := fun i j =>
      ((mem i).integrable_mul (mem j)).const_mul _
    simp only [e]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => int i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => int i j]
    simp only [integral_const_mul, gram, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
    ring
  · refine Fil.Flat.unique (hΨ _) ?_
    have key : Φ.Rep (fun ω => ∑ i ∈ J, ω i) (A.F (LeveledPartitionParty.F (J.inf fun i => fine (I i)))) := by
      induction J using Finset.induction_on with
      | empty =>
        have : A.F (LeveledPartitionParty.F ⊤) = 0 := A.F_zero
        simpa [this] using Φ.zero
      | insert i J hi ih =>
        have on : Var.IsVariableOn (J.inf fun i => fine (I i)) (J.biUnion I) :=
          Finset.le_inf fun j hj => fine_anti' (Finset.subset_biUnion_of_mem I hj)
        rw [Finset.inf_insert, ← F_add_F, A.add _ _ _ _ (top i) (LeveledPartitionParty.isOn_F on)
          ((Finset.disjoint_biUnion_right _ _ _).2 fun j hj => hd _ _ (by rintro rfl; exact hi hj))]
        simpa only [Finset.sum_insert hi] using Φ.add (hΦ i) ih
    convert key using 2
    simp [Set.indicator_apply, apply_ite, Finset.sum_ite_mem]

section
variable {Ω : Type} [Fintype Ω] {I : Finset Name} (e : Wd I ≃ Ω)
theorem flatV (A : LeveledPartitionPartyModel F) {ι : Type} [Fintype ι] {Γ : ι → Type} [∀ i, Fintype (Γ i)] (Y : ∀ i, Ω → Γ i)
    (hY : Unif fun ω i => Y i ω) : ∃ Ψ : (ι → ℝ≥0) → A.M.F, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧
      (∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a) ∧
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ i, Real.log (card (Γ i)) * ((a i : ℝ) - b i) ^ 2) ∧
      ∀ J : Set ι, Ψ (J.indicator 1) = A.F (LeveledPartitionParty.F (vr e (Setoid.ker fun ω (i : J) => Y i ω))) := by
  have ne : ∀ i, Nonempty (Γ i) := fun i => ⟨Y i (e 0)⟩
  choose K hK eK using fun i => exists_finset_word_equiv (Γ i) (Fintype.equivFin ι i)
  have eK := fun i => (eK i).some
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := fun i j h => Finset.disjoint_left.2 fun n hi hj =>
    h ((Fintype.equivFin ι).injective (Fin.ext ((hK i n hi).symm.trans (hK j n hj))))
  obtain ⟨Ψ, add, smul, dst, ind⟩ := flat_fine_partitions A K hd
  let T := I ∪ univ.biUnion K
  have hT : ∀ i, K i ⊆ T := fun i => (Finset.subset_biUnion_of_mem K (mem_univ i)).trans Finset.subset_union_right
  have u₁ : Unif fun (b : Wd T) i => eK i (rs (K i) (extend T b)) :=
    (uniform_partition_finite_set K hd T hT).compP (unif_equiv (Equiv.piCongrRight eK))
  have u₂ : Unif fun (b : Wd T) i => Y i (e (rs I (extend T b))) :=
    ((uniform_partition_finite_set (fun _ : Unit => I) (fun _ _ h => absurd rfl h) T fun _ => Finset.subset_union_left).compP
      (unif_equiv ((Equiv.funUnique Unit (Wd I)).trans e))).compP hY
  obtain ⟨g, hg, hf⟩ := exists_conj T (fun ω i => eK i (rs (K i) ω)) (fun ω i => Y i (e (rs I ω)))
    (fun ω ω' h => funext fun i => congrArg (eK i) (fine_anti' (hT i) h))
    (fun ω ω' h => funext fun i => congrArg (fun z => Y i (e z)) (fine_anti' Finset.subset_union_left h))
    fun a => by
      unfold fibCard
      convert u₁.fib_eq u₂ a
  let γ : GG Name := ⟨g, T, hg⟩
  refine ⟨fun a => A.mv γ (Ψ a), fun a b => by simp only [add, A.mv_box], fun c a => by simp only [smul, A.mv_smul],
    fun a b => ?_, fun J => ?_⟩
  · rw [(A.isometry_mv γ).dist_eq, dst]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← entropy_partitionVariable_ker (eK i) (unif_equiv (Equiv.refl _))]
    congr 2
    exact Setoid.ext fun ω ω' => ((eK i).apply_eq_iff_eq (x := rs _ ω) (y := rs _ ω')).symm
  · have on : Var.IsVariableOn (J.toFinset.inf fun i => fine (K i)) T := Finset.le_inf fun j _ => fine_anti' (hT j)
    have := ind J.toFinset
    rw [Set.coe_toFinset] at this
    simp only [this]
    rw [A.mv_F γ ⟨T, LeveledPartitionParty.isOn_F on⟩, LeveledPartitionParty.move_F]
    congr 2
    have hk : (J.toFinset.inf fun i => fine (K i)) = Setoid.ker fun ω (i : J) => eK i (rs (K i) ω) :=
      le_antisymm (fun ω ω' h => funext fun i : J => congrArg (eK i)
          ((Finset.inf_le (f := fun i => fine (K i)) (Set.mem_toFinset.2 i.2)) h))
        (Finset.le_inf fun i hi ω ω' h => (eK i).injective (congrFun h ⟨i, Set.mem_toFinset.1 hi⟩))
    rw [hk]
    have hf' : ∀ ω i, eK i (rs (K i) (g.symm ω)) = Y i (e (rs I ω)) := fun ω i => by
      have := congrFun (hf (g.symm ω)) i
      simpa using this.symm
    refine Setoid.ext fun ω ω' => ?_
    change (fun i : J => eK i (rs (K i) (g.symm ω))) = (fun i : J => eK i (rs (K i) (g.symm ω'))) ↔ _
    simp only [hf']
    rfl
end


def IsP (A : LeveledPartitionPartyModel F) (y : A.M.F) : Prop := ∃ (c : ℝ≥0) (x : LeveledPartitionParty Name), x.Plus ∧ y = c • A.F x
variable {A : LeveledPartitionPartyModel F} {y : A.M.F}
theorem par_norm (h : IsP A y) : ∃ (c : ℝ≥0) (x : LeveledPartitionParty Name), c ≠ 0 ∧ x.Plus ∧ y = c • A.F x := by
  obtain ⟨c, x, hx, rfl⟩ := h
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨1, .zero, one_ne_zero, isLeveledPartitionPartyClass_plus.zero, by rw [HCone.zero_smul, A.F_zero, HCone.smul_zero]⟩
  · exact ⟨c, x, hc, hx, rfl⟩
theorem par_law (h : IsP A y) : y.law = (gaussianReal 0 1).map fun z => nrm y * z := by
  obtain ⟨c, x, hc, hx, rfl⟩ := par_norm h
  refine Fil.law_unique _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, Fil.smul_step hc, FiniteLengthSystem.val_eq_length, A.length_step_of_plus hx,
    nrm_smul, (A.mean_F hx).2, normalTail]
  congr 1
  ext z
  have : (0 : ℝ) < c := by positivity
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_setOf_eq, div_le_iff₀' this, mul_assoc]
theorem dist_truncation_le_of_partition (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ≥0, ∀ (F : Type) [Field F] (A : LeveledPartitionPartyModel F) y, IsP A y → nrm y ≤ R → dist y (y.clip a) ≤ ε := by
  have hi : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
    refine this.congr (.of_forall fun z => ?_)
    simp only [id, Real.norm_eq_abs]
    exact Even.pow_abs (by decide) z
  set m := ∫ z, z ^ 4 ∂gaussianReal 0 1
  have hm : 0 ≤ m := integral_nonneg fun z => by positivity
  have ha : 0 < (R ^ 4 * m + 1) / ε := by positivity
  refine ⟨((R ^ 4 * m + 1) / ε).toNNReal, fun F _ A y hy hR => ?_⟩
  refine abs_le_of_sq_le_sq' ?_ hε.le |>.2
  rw [Fil.dist_clip_sq, par_law hy, integral_map (by fun_prop) (by fun_prop), Real.coe_toNNReal _ ha.le]
  set a := (R ^ 4 * m + 1) / ε with hae
  have h4 : nrm y ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (nrm_nonneg y) hR 4
  calc _ ≤ ∫ z, R ^ 4 / a ^ 2 * z ^ 4 ∂gaussianReal 0 1 := by
        refine integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) (hi.const_mul _) (.of_forall fun z => ?_)
        have h1 : max (|nrm y * z| - a) 0 ≤ (nrm y * z) ^ 2 / a := by
          refine max_le ?_ (by positivity)
          rw [le_div_iff₀ ha, ← sq_abs]
          nlinarith [sq_nonneg (|nrm y * z| - a), abs_nonneg (nrm y * z)]
        refine (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans ?_
        have : ((nrm y * z) ^ 2 / a) ^ 2 = nrm y ^ 4 / a ^ 2 * z ^ 4 := by ring
        rw [this]
        beta_reduce
        gcongr
    _ = R ^ 4 / a ^ 2 * m := integral_const_mul _ _
    _ ≤ ε ^ 2 := by
        have e : ε * a = R ^ 4 * m + 1 := by rw [hae]; field_simp
        have p : 0 ≤ R ^ 4 * m := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_pow, e]
        nlinarith

end HeightLimitLattices.Nm
