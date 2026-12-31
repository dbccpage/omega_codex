import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Partitions.Entropy
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Partitions.DisjointFlat

open Fintype Finset
open scoped NNReal
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone Classical

abbrev Wd (I : Finset Name) : Type := (n : I) → Fin (Alphabet.size (n : Name))
def rs (I : Finset Name) (ω : Omega Name) : Wd I := fun n => ω n

theorem restrict_extend₂ (I : Finset Name) (a : Wd I) : rs I (extend I a) = a := by
  funext n; simp [rs, extend]

theorem exists_finset_word_equiv (Γ : Type) [Fintype Γ] [Nonempty Γ] (c : ℕ) :
    ∃ I : Finset Name, (∀ n ∈ I, Prod.snd n = c) ∧ Nonempty (Wd I ≃ Γ) := by
  by_cases h : 2 ≤ card Γ
  · let n₀ : Name := (card Γ - 2, c)
    refine ⟨{n₀}, fun n hn => by rw [Finset.mem_singleton.1 hn], ⟨Fintype.equivOfCardEq ?_⟩⟩
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Finset.prod_coe_sort {n₀} (fun n : Name => Alphabet.size n), Finset.prod_singleton]
    change card Γ - 2 + 2 = _
    omega
  · refine ⟨∅, by simp, ⟨Fintype.equivOfCardEq ?_⟩⟩
    have := Fintype.card_pos (α := Γ)
    rw [Fintype.card_pi]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    omega

theorem uniform_partition_finite_set {ι : Type} [Fintype ι] (I : ι → Finset Name) (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (J : Finset Name) (hJ : ∀ i, I i ⊆ J) : Unif fun (b : Wd J) i => rs (I i) (extend J b) := by
  refine unif_hom (fun x y => ?_) fun t => ?_
  · funext i n
    simp [rs, extend, hJ i n.2]
  · refine ⟨fun n => if h : ∃ i, (n : Name) ∈ I i then t h.choose ⟨n, h.choose_spec⟩ else 0, ?_⟩
    funext i n
    have h : ∃ j, (n : Name) ∈ I j := ⟨i, n.2⟩
    have key : ∀ j (hj : (n : Name) ∈ I j), t j ⟨n, hj⟩ = t i n := fun j hj => by
      by_cases e : j = i
      · subst e; rfl
      · exact absurd n.2 (Finset.disjoint_left.1 (hd _ _ e) hj)
    simp only [rs, extend, hJ i n.2, dif_pos, h]
    exact key _ _

section
variable {Ω : Type} [Fintype Ω] {I : Finset Name} (e : Wd I ≃ Ω)
def vr (Y : Setoid Ω) : Var Name := Setoid.comap (fun ω => e (rs I ω)) Y
omit [Fintype Ω] in
theorem partitionVariable_on (Y : Setoid Ω) : (vr e Y).IsVariableOn I := fun ω ω' h => by
  have : rs I ω = rs I ω' := h
  change Y (e (rs I ω)) (e (rs I ω'))
  rw [this]
theorem entropy_partitionVariable (Y : Setoid Ω) : ent I (vr e Y) = FiniteEntropy₂.H (Quotient.mk Y) := by
  rw [ent_eq_H, ← FiniteEntropy₂.H_comp_equiv e]
  refine FiniteEntropy₂.H_congr fun a b => ?_
  simp only [Function.comp, Quotient.eq]
  change Y (e a) (e b) ↔ Y (e (rs I _)) (e (rs I _))
  rw [restrict_extend₂, restrict_extend₂]
theorem entropy_partitionVariable_ker {Γ : Type} [Fintype Γ] {f : Ω → Γ} (h : Unif f) :
    ent I (vr e (Setoid.ker f)) = Real.log (card Γ) := by
  have : Nonempty Ω := ⟨e 0⟩
  rw [entropy_partitionVariable, ← h.H_eq]
  exact FiniteEntropy₂.H_congr fun a b => by simp [Quotient.eq, Setoid.ker_def]
omit [Fintype Ω] in
theorem exists_hom : ∃ π : Equiv.Perm Ω →* GG Name, ∀ g ω, e (rs I ((π g).1 ω)) = g (e (rs I ω)) := by
  choose p hp hq using fun g : Equiv.Perm Ω => exists_renaming I (e.trans (g.trans e.symm))
  have h : ∀ g ω, e (rs I (p g ω)) = g (e (rs I ω)) := fun g ω => by
    rw [show rs I (p g ω) = e.symm (g (e (rs I ω))) from funext (hq g ω), e.apply_symm_apply]
  refine ⟨MonoidHom.mk' (fun g => ⟨p g, I, hp g⟩) fun g g' => Subtype.ext (Equiv.ext fun ω => funext fun n => ?_), h⟩
  change p (g * g') ω n = p g (p g' ω) n
  by_cases hn : n ∈ I
  · have : rs I (p (g * g') ω) = rs I (p g (p g' ω)) := e.injective (by rw [h, h, h]; rfl)
    exact congrFun this ⟨n, hn⟩
  · exact (congrFun ((hp (g * g')).1 ω) ⟨n, hn⟩).trans (congrFun (((hp g).mul (hp g')).1 ω) ⟨n, hn⟩).symm

theorem flat_partitionVariable (A : Arith) {ι : Type} [Fintype ι] {Γ : ι → Type} [∀ i, Fintype (Γ i)] (Y : ∀ i, Ω → Γ i)
    (hY : Unif fun ω i => Y i ω) : ∃ Ψ : (ι → ℝ≥0) → A.M.F, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧
      (∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a) ∧
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ i, Real.log (card (Γ i)) * ((a i : ℝ) - b i) ^ 2) ∧
      ∀ J : Set ι, Ψ (J.indicator 1) = A.F (LeveledPartitionParty.F (vr e (Setoid.ker fun ω (i : J) => Y i ω))) := by
  have ne : ∀ i, Nonempty (Γ i) := fun i => ⟨Y i (e 0)⟩
  choose K hK eK using fun i => exists_finset_word_equiv (Γ i) (Fintype.equivFin ι i)
  have eK := fun i => (eK i).some
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := fun i j h => Finset.disjoint_left.2 fun n hi hj =>
    h ((Fintype.equivFin ι).injective (Fin.ext ((hK i n hi).symm.trans (hK j n hj))))
  obtain ⟨Ψ, add, smul, dst, ind⟩ := flat_disjoint_index_sets A K hd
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

theorem partitionSystemStatement_holds : PartitionSystemStatement := by
  intro A Ω _ h2
  have : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨I, -, ⟨e⟩⟩ := exists_finset_word_equiv Ω 0
  obtain ⟨π, hπ⟩ := exists_hom e
  have plus : ∀ Y, (LeveledPartitionParty.F (vr e Y)).Plus := fun Y => ⟨I, LeveledPartitionParty.isOn_F (partitionVariable_on e Y)⟩
  refine ⟨⟨π, fun Y => A.F (LeveledPartitionParty.F (vr e Y)), fun Y => ⟨1, _, plus Y, (one_smul _ _).symm⟩, fun g Y => ?_,
    fun Y => ?_, fun f hf => ?_, fun Y Y' h => ?_, fun m Y Y' h h' => ?_, fun Y hY => flat_partitionVariable e A Y hY⟩⟩
  · rw [A.mv_F _ (plus Y), LeveledPartitionParty.move_F]
    congr 2
    have key : ∀ ω, e (rs I ((π g).1.symm ω)) = g.symm (e (rs I ω)) := fun ω => by
      rw [Equiv.eq_symm_apply, ← hπ, Equiv.apply_symm_apply]
    refine Setoid.ext fun ω ω' => ?_
    change Y (e (rs I ((π g).1.symm ω))) (e (rs I ((π g).1.symm ω'))) ↔ _
    rw [key, key]
    rfl
  · rw [nrm_F_sq A (partitionVariable_on e Y), entropy_partitionVariable]
    exact (FiniteEntropy₂.H_le_of_fun (Z := id) fun _ _ h => congrArg _ h).trans (FiniteEntropy₂.H_le_log_card _)
  · rw [nrm_F_sq A (partitionVariable_on e _), entropy_partitionVariable_ker e hf]
  · have le : vr e Y ≤ vr e Y' := fun _ _ x => h x
    rw [nrm_F_sq A (partitionVariable_on e _), A.inner_eq_entropyInner_of_oneChain (LeveledPartitionParty.oneChain_F (partitionVariable_on e Y) le).1, (LeveledPartitionParty.oneChain_F (partitionVariable_on e Y) le).2]
  · refine (A.dist_F_le (partitionVariable_on e Y) (partitionVariable_on e Y')).trans ?_
    have i : vr e Y ⊓ vr e Y' = vr e (Y ⊓ Y') := rfl
    have h₁ := h.H_le
    have h₂ := h'.H_le
    rw [inf_comm] at h₂
    rw [i, entropy_partitionVariable, entropy_partitionVariable, entropy_partitionVariable, two_mul]
    exact add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))

end HeightLimitLattices
