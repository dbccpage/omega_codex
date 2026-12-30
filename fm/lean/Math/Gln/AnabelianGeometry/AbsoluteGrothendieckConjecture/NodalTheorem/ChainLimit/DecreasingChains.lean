import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.TowerColimit.FieldChainUnion

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous mem_sup_iff_mulAut_mem_sup)

theorem lm_pt {X : Type} [TopologicalSpace X] [CompactSpace X] (C : ℕ → Set X) (h1 : ∀ i : ℕ, IsClosed (C i))
    (h2 : ∀ i : ℕ, C (i + 1) ⊆ C i) (h3 : ∀ i : ℕ, (C i).Nonempty) : ∃ x : X, ∀ i : ℕ, x ∈ C i :=
  (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C h2 h3 (h1 0).isCompact h1).imp
    fun _ h => Set.mem_iInter.1 h

theorem lm_fin {X ι : Type} [TopologicalSpace X] [CompactSpace X] [Finite ι] (C : ι → ℕ → Set X)
    (h1 : ∀ (b : ι) (i : ℕ), IsClosed (C b i)) (h2 : ∀ (b : ι) (i : ℕ), C b (i + 1) ⊆ C b i)
    (h3 : ∀ i : ℕ, ∃ b : ι, (C b i).Nonempty) : ∃ (b : ι) (x : X), ∀ i : ℕ, x ∈ C b i := by
  by_contra h
  have : ∀ b : ι, ∃ i : ℕ, ¬ (C b i).Nonempty := fun b => by
    by_contra h'
    exact h ⟨b, lm_pt _ (h1 b) (h2 b) fun i => not_not.1 fun e => h' ⟨i, e⟩⟩
  choose m hm using this
  obtain ⟨M, hM⟩ := (Set.finite_range m).bddAbove
  obtain ⟨b, hb⟩ := h3 M
  exact hm b (hb.mono (antitone_nat_of_succ_le (f := C b) (h2 b) (hM ⟨b, rfl⟩)))

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem lm_cl {A R : Subgroup F} [R.Normal] (hA : IsClosed (A : Set F)) (hR : IsClosed (R : Set F)) :
    IsClosed ((A ⊔ R : Subgroup F) : Set F) := by
  rw [Subgroup.mul_normal]
  exact (hA.isCompact.mul hR.isCompact).isClosed

theorem lm_sup (R A : ℕ → Subgroup F) [∀ i : ℕ, (R i).Normal] (h1 : ∀ i : ℕ, IsClosed (R i : Set F))
    (h2 : ∀ i : ℕ, R (i + 1) ≤ R i) (hA : ∀ i : ℕ, IsClosed (A i : Set F)) (h : ∀ i : ℕ, A (i + 1) ⊔ R i = A i)
    (i : ℕ) : (⨅ j : ℕ, A j) ⊔ R i = A i := by
  have a1 : Antitone A := antitone_nat_of_succ_le fun j => le_sup_left.trans (h j).le
  have a2 : Antitone R := antitone_nat_of_succ_le h2
  refine le_antisymm (sup_le (iInf_le _ i) (le_sup_right.trans (h i).le)) fun d hd => ?_
  obtain ⟨x, hx⟩ := lm_pt (fun j : ℕ => {x : F | x ∈ A (i + j) ∧ x⁻¹ * d ∈ R i})
    (fun j => (hA _).inter ((h1 i).preimage (continuous_inv.mul continuous_const)))
    (fun j x hx => ⟨a1 (by omega) hx.1, hx.2⟩) fun j => by
      induction j with
      | zero => exact ⟨d, hd, by simpa using one_mem _⟩
      | succ j ih =>
        obtain ⟨x, x1, x2⟩ := ih
        rw [← h] at x1
        obtain ⟨a, ha, r, hr, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 x1
        refine ⟨a, ha, ?_⟩
        simpa [mul_assoc] using mul_mem (a2 (Nat.le_add_right i j) hr) x2
  exact Subgroup.mem_sup_of_normal_right.2 ⟨x, Subgroup.mem_iInf.2 fun j => a1 (Nat.le_add_left j i) (hx j).1,
    _, (hx 0).2, by group⟩

theorem lm_gen {R : Subgroup F} [R.Normal] (hR : IsClosed (R : Set F)) (y0 : F) :
    IsClosed {y : F | Cyc y ⊔ R = Cyc y0 ⊔ R} := by
  have c : ∀ y : F, IsClosed ((Cyc y ⊔ R : Subgroup F) : Set F) := fun y =>
    lm_cl (Subgroup.isClosed_topologicalClosure _) hR
  have e : {y : F | Cyc y ⊔ R = Cyc y0 ⊔ R} = ((Cyc y0 ⊔ R : Subgroup F) : Set F) ∩ {y : F | y0 ∈ Cyc y ⊔ R} := by
    ext y
    refine ⟨fun h => ⟨h.le (Subgroup.mem_sup_left (self_mem_procyclic y)), h.ge (Subgroup.mem_sup_left (self_mem_procyclic y0))⟩, fun h => ?_⟩
    exact le_antisymm (sup_le (procyclic_le_of_isClosed₄ (c y0) h.1) le_sup_right) (sup_le (procyclic_le_of_isClosed₄ (c y) h.2) le_sup_right)
  rw [e]
  refine (c y0).inter (isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun y1 hy => ?_))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := {m : F | y0 * m⁻¹ ∉ Cyc y1 ⊔ R}) ((c y1).isOpen_compl.preimage (continuous_const.mul continuous_inv))
    (by simpa using hy)
  refine ⟨{y : F | y1⁻¹ * y ∈ N}, fun y h1 h2 => ?_, N.isOpen.preimage (continuous_const.mul continuous_id), by
    simpa using one_mem N⟩
  have h3 : Cyc y ⊔ R ≤ (Cyc y1 ⊔ R) ⊔ N.toSubgroup := sup_le (procyclic_le_of_isClosed₄
    (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right N.isOpen)) (by
      have := Subgroup.mul_mem_sup (Subgroup.mem_sup_left (T := R) (self_mem_procyclic y1)) (show _ ∈ N.toSubgroup from h1)
      simpa using this)) (le_sup_right.trans le_sup_left)
  obtain ⟨a, ha, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (h3 h2)
  exact hN hm (by simpa using ha)

theorem lm_onto_sup {ψ : MulAut F} {f : F} {A B R : Subgroup F} [hR : R.Normal] (h : Onto ψ f A B)
    (hψ : ∀ z : F, z ∈ R ↔ ψ z ∈ R) : Onto ψ f (A ⊔ R) (B ⊔ R) := fun d => by
  simpa using mem_sup_iff_mulAut_mem_sup (MulAut.conj f⁻¹ * ψ) A B R (fun z => by simpa using h z) (fun z => (hψ z).trans
    ⟨fun hz => hR.conj_mem _ hz f⁻¹, fun hz => by simpa [mul_assoc] using hR.conj_mem _ hz f⟩) d

theorem lm_onto_cl {ψ : MulAut F} (hψ : Continuous (ψ⁻¹ : MulAut F)) {A B : Subgroup F} (hA : IsClosed (A : Set F))
    (hB : IsClosed (B : Set F)) : IsClosed {f : F | Onto ψ f A B} := by
  have e : {f : F | Onto ψ f A B} = (⋂ d ∈ A, {f : F | f⁻¹ * ψ d * f ∈ B}) ∩
      ⋂ d ∈ B, {f : F | (ψ⁻¹ : MulAut F) (f * d * f⁻¹) ∈ A} := by
    ext f
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    refine ⟨fun h => ⟨fun d hd => (h d).1 hd, fun d hd => (h _).2 (by simpa [mul_assoc] using hd)⟩,
      fun h d => ⟨h.1 d, fun hd => by simpa [mul_assoc] using h.2 _ hd⟩⟩
  rw [e]
  exact (isClosed_biInter fun d _ => hB.preimage (by fun_prop)).inter
    (isClosed_biInter fun d _ => hA.preimage (hψ.comp (by fun_prop)))

theorem lm_lc (R : ℕ → Subgroup F) (h1 : ∀ i : ℕ, IsClosed (R i : Set F)) (h2 : ∀ i : ℕ, R (i + 1) ≤ R i)
    (h3 : ∀ f : F, (∀ i : ℕ, f ∈ R i) → f = 1) {V Y : Type} [Finite V] (b : V → F → Y)
    (hb : ∀ v : V, IsLocallyConstant (b v)) : ∃ i : ℕ, ∀ (v : V) (f : F), ∀ r ∈ R i, b v (f * r) = b v f := by
  by_contra h
  obtain ⟨v, q, hq⟩ := lm_fin (fun (v : V) (i : ℕ) => {q : F × F | q.2 ∈ R i ∧ b v (q.1 * q.2) ≠ b v q.1})
    (fun v i => ((h1 i).preimage continuous_snd).inter (isOpen_compl_iff.1
      ((((hb v).comp_continuous continuous_mul).prodMk ((hb v).comp_continuous continuous_fst))
        {w : Y × Y | ¬ w.1 ≠ w.2})))
    (fun v i q hq => ⟨h2 i hq.1, hq.2⟩) fun i => by
      by_contra h'
      exact h ⟨i, fun v f r hr => not_not.1 fun e => h' ⟨v, (f, r), hr, e⟩⟩
  exact (hq 0).2 (by rw [h3 _ fun i => (hq i).1, mul_one])

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit
