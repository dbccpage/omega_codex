import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelGraph

namespace AbsoluteGrothendieck.VertexKernelTriviality
open AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem mem_cj_iff_conj_mem {h y : F} {X : Subgroup F} : y ∈ cj h X ↔ h⁻¹ * y * h ∈ X := by
  unfold cj
  constructor
  · rintro ⟨z, hz, rfl⟩; simpa [mul_assoc] using hz
  · intro hy; exact ⟨_, hy, by simp [mul_assoc]⟩
theorem mem_Nm_iff_cj_eq {h : F} {X : Subgroup F} : h ∈ SubgroupNormaliser X ↔ cj h X = X := by
  constructor
  · intro hh
    ext y
    rw [mem_cj_iff_conj_mem, Subgroup.mem_normalizer_iff.1 hh]
    simp [mul_assoc]
  · intro e
    refine Subgroup.mem_normalizer_iff.2 fun y => ?_
    have : h * y * h⁻¹ ∈ cj h X ↔ y ∈ X := by rw [mem_cj_iff_conj_mem]; simp [mul_assoc]
    rw [e] at this
    exact this.symm

theorem mem_memProPResidual_iff {p : ℕ} {N : Subgroup F} {y : F} : y ∈ LevelTreeComparison.Op p N ↔ ∃ hy : y ∈ N, ∀ V : Subgroup N, V.Normal →
    IsOpen (V : Set N) → (∃ a : ℕ, V.index = p ^ a) → (⟨y, hy⟩ : N) ∈ V := by
  unfold LevelTreeComparison.Op
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, fun V h1 h2 h3 => Subgroup.mem_iInf.1 hz ⟨V, h1, h2, h3⟩⟩
  · rintro ⟨hy, h⟩
    exact ⟨⟨y, hy⟩, Subgroup.mem_iInf.2 fun V => h V.1 V.2.1 V.2.2.1 V.2.2.2, rfl⟩
theorem memProPResidual_le {p : ℕ} {N : Subgroup F} : LevelTreeComparison.Op p N ≤ N := fun _ hy => (mem_memProPResidual_iff.1 hy).1
theorem memProPResidual_conj_mem {p : ℕ} {N : Subgroup F} {h y : F} (hh : h ∈ SubgroupNormaliser N) (hy : y ∈ LevelTreeComparison.Op p N) :
    h * y * h⁻¹ ∈ LevelTreeComparison.Op p N := by
  obtain ⟨hyN, hV⟩ := mem_memProPResidual_iff.1 hy
  refine mem_memProPResidual_iff.2 ⟨conj_mem_of_mem_normaliser₃ hh hyN, fun V h1 h2 h3 => ?_⟩
  let φ : N →* N := ((MulAut.conj h).toMonoidHom.comp N.subtype).codRestrict N fun u => conj_mem_of_mem_normaliser₃ hh u.2
  have hs : Function.Surjective φ := fun u => ⟨⟨h⁻¹ * u * h⁻¹⁻¹, conj_mem_of_mem_normaliser₃ ((SubgroupNormaliser N).inv_mem hh) u.2⟩,
    Subtype.ext (by simp [φ, mul_assoc])⟩
  have hc : Continuous φ := Continuous.subtype_mk (by
    show Continuous fun u : N => h * (u : F) * h⁻¹
    fun_prop) _
  exact hV (V.comap φ) (h1.comap φ) (h2.preimage hc) (by rwa [Subgroup.index_comap_of_surjective _ hs])

theorem Kc_mul_of_Kc {p : ℕ} {N V : Subgroup F} {s t : F} (hs : CentralisesModProPResidual p N V s) (ht : CentralisesModProPResidual p N V t) : CentralisesModProPResidual p N V (s * t) := by
  refine ⟨(SubgroupNormaliser N).mul_mem hs.1 ht.1, fun d hd => ?_⟩
  have := (LevelTreeComparison.Op p N).mul_mem (memProPResidual_conj_mem hs.1 (ht.2 d hd)) (hs.2 d hd)
  convert this using 1
  group
theorem Kc_inv_of_Kc {p : ℕ} {N V : Subgroup F} {s : F} (hs : CentralisesModProPResidual p N V s) : CentralisesModProPResidual p N V s⁻¹ := by
  refine ⟨(SubgroupNormaliser N).inv_mem hs.1, fun d hd => ?_⟩
  have := memProPResidual_conj_mem ((SubgroupNormaliser N).inv_mem hs.1) ((LevelTreeComparison.Op p N).inv_mem (hs.2 d hd))
  convert this using 1
  group
theorem Kc_cj_conj {p : ℕ} {N V : Subgroup F} {s h : F} (hh : h ∈ SubgroupNormaliser N) (hs : CentralisesModProPResidual p N V s) :
    CentralisesModProPResidual p N (cj h V) (h * s * h⁻¹) := by
  refine ⟨(SubgroupNormaliser N).mul_mem ((SubgroupNormaliser N).mul_mem hh hs.1) ((SubgroupNormaliser N).inv_mem hh), fun d hd => ?_⟩
  have := memProPResidual_conj_mem hh (hs.2 _ (mem_cj_iff_conj_mem.1 hd))
  convert this using 1
  group
theorem mem_Ks_iff_Kc {p : ℕ} {N V : Subgroup F} {s : F} : s ∈ CentraliserModProPResidual₂ p N V ↔ CentralisesModProPResidual p N V s := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem y hy => exact hy
  | one => exact ⟨(SubgroupNormaliser N).one_mem, fun d _ => by simpa using (LevelTreeComparison.Op p N).one_mem⟩
  | mul _ _ _ _ a b => exact Kc_mul_of_Kc a b
  | inv _ _ a => exact Kc_inv_of_Kc a
theorem mem_Nm_of_Kc {p : ℕ} {N V X : Subgroup F} {s : F} (hs : CentralisesModProPResidual p N V s) (h1 : LevelTreeComparison.Op p N ≤ X) (h2 : X ≤ V) :
    s ∈ SubgroupNormaliser X := by
  refine le_normaliser_of_conj_mem₂ (H := CentraliserModProPResidual₂ p N V) (fun g hg u hu => ?_) (mem_Ks_iff_Kc.2 hs)
  have := X.mul_mem (h1 ((mem_Ks_iff_Kc.1 hg).2 u (h2 hu))) hu
  simpa using this
theorem mem_sup_vertexKernel_iff {p : ℕ} {N V : Subgroup F} {k : F} : k ∈ N ⊔ CentraliserModProPResidual₂ p N V ↔ ∃ u ∈ N, CentralisesModProPResidual p N V (u * k) := by
  constructor
  · intro h
    rw [Subgroup.sup_eq_closure] at h
    induction h using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact ⟨y⁻¹, N.inv_mem hy, by rw [inv_mul_cancel]; exact mem_Ks_iff_Kc.1 (CentraliserModProPResidual₂ p N V).one_mem⟩
      · exact ⟨1, N.one_mem, by rw [one_mul]; exact mem_Ks_iff_Kc.1 hy⟩
    | one => exact ⟨1, N.one_mem, by rw [one_mul]; exact mem_Ks_iff_Kc.1 (CentraliserModProPResidual₂ p N V).one_mem⟩
    | mul s t _ _ a b =>
      obtain ⟨u, hu, a⟩ := a
      obtain ⟨u', hu', b⟩ := b
      refine ⟨(u * s) * u' * (u * s)⁻¹ * u, N.mul_mem (conj_mem_of_mem_normaliser₃ a.1 hu') hu, ?_⟩
      convert Kc_mul_of_Kc a b using 1
      group
    | inv s _ a =>
      obtain ⟨u, hu, a⟩ := a
      refine ⟨(u * s)⁻¹ * u⁻¹ * (u * s)⁻¹⁻¹, conj_mem_of_mem_normaliser₃ ((SubgroupNormaliser N).inv_mem a.1) (N.inv_mem hu), ?_⟩
      convert Kc_inv_of_Kc a using 1
      group
  · rintro ⟨u, hu, h⟩
    have := (N ⊔ CentraliserModProPResidual₂ p N V).mul_mem (Subgroup.mem_sup_left (N.inv_mem hu)) (Subgroup.mem_sup_right (mem_Ks_iff_Kc.2 h))
    simpa using this

variable {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F} {n : ℕ} {x : Fin n → F} {g : ℕ} {N : Subgroup F}
theorem vertexClass_eq_iff_conj {V W : Subgroup F} {h : V ∈ T.VertexSubgroups N} {h' : W ∈ T.VertexSubgroups N} :
    T.mv N V h = T.mv N W h' ↔ ∃ u ∈ N, W = cj u V := Quotient.eq
theorem md_eq_md_iff {C U U' C1 U1 U1' : Subgroup F} {h : T.AreEndsOfEdge N C U U'} {h' : T.AreEndsOfEdge N C1 U1 U1'} :
    T.md N C U U' h = T.md N C1 U1 U1' h' ↔ ∃ u ∈ N, C1 = cj u C ∧ U1 = cj u U ∧ U1' = cj u U' := by
  refine Quotient.eq.trans ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, ?_⟩, fun ⟨u, hu, e1, e2, e3⟩ => ⟨u, hu, ?_⟩⟩
  · simpa [conjSubgroupTriple] using e
  · simp [conjSubgroupTriple, e1, e2, e3]
theorem exists_vertexClass_rep (v : T.VertexClasses₂ N) : ∃ (V : Subgroup F) (h : V ∈ T.VertexSubgroups N), v = T.mv N V h := by
  induction v using Quotient.inductionOn with
  | h W => exact ⟨W.1, W.2, rfl⟩
theorem exists_eq_md (d : T.DartClasses N) : ∃ (C U U' : Subgroup F) (h : T.AreEndsOfEdge N C U U'), d = T.md N C U U' h := by
  induction d using Quotient.inductionOn with
  | h W => exact ⟨_, _, _, W.2, rfl⟩
variable (a : T.Ax1 p x g N)
theorem lvOf_av_mv {h : F} (hh : h ∈ SubgroupNormaliser N) (V : Subgroup F) (hV : V ∈ T.VertexSubgroups N) :
    (levelGraphOf a).av h (T.mv N V hV) = T.mv N (cj h V) (a.eqV h hh V hV) := classAction_mk _ _ _ _ _ _ hh _
theorem levelGraphOf_dartAction_mk {h : F} (hh : h ∈ SubgroupNormaliser N) (C U U' : Subgroup F) (hC : T.AreEndsOfEdge N C U U') :
    (levelGraphOf a).ad h (T.md N C U U' hC) = T.md N (cj h C) (cj h U) (cj h U') (conjSubgroupTriple_mem_Ds a h hh (C, U, U') hC) :=
  classAction_mk _ _ _ _ _ _ hh _
theorem levelGraphOf_tgt_mk (C U U' : Subgroup F) (hC : T.AreEndsOfEdge N C U U') :
    (levelGraphOf a).tgt (T.md N C U U' hC) = T.mv N U' hC.2.2.1 := rfl
theorem levelGraphOf_src_mk (C U U' : Subgroup F) (hC : T.AreEndsOfEdge N C U U') :
    (levelGraphOf a).src (T.md N C U U' hC) = T.mv N U hC.2.1 := rfl
theorem levelGraphOf_rev_mk (C U U' : Subgroup F) (hC : T.AreEndsOfEdge N C U U') : (levelGraphOf a).rev (T.md N C U U' hC) =
    T.md N C U' U ⟨hC.1, hC.2.2.1, hC.2.1, hC.2.2.2.1.symm, hC.2.2.2.2.2, hC.2.2.2.2.1⟩ := rfl
theorem levelGraphOf_leg_eq_of_cuspGroup_le (j : Fin n) (f : F) (V : Subgroup F) (hV : V ∈ T.VertexSubgroups N) (h : CuspGroupAtLevel p N (x j) f ≤ V) :
    (levelGraphOf a).leg j f = T.mv N V hV := by
  have := (a.leg j f).unique (a.leg j f).exists.choose_spec ⟨hV, h⟩
  exact vertexClass_eq_iff_conj.2 ⟨1, N.one_mem, by rw [cj_one_eq_self, this]⟩
theorem vertexClass_out_eq_conj (V : Subgroup F) (hV : V ∈ T.VertexSubgroups N) : ∃ u ∈ N, (T.mv N V hV).out.1 = cj u V :=
  (Quotient.exact (Quotient.out_eq (T.mv N V hV)).symm :)
theorem lvOf_de_mv (V : Subgroup F) (hV : V ∈ T.VertexSubgroups N) : (levelGraphOf a).de (T.mv N V hV) = T.dg N V := by
  obtain ⟨u, hu, e⟩ := vertexClass_out_eq_conj V hV
  show T.dg N _ = _
  rw [e, a.eqD u hu V hV]
theorem mem_levelGraphOf_vertexKernel_iff (V : Subgroup F) (hV : V ∈ T.VertexSubgroups N) (k : F) :
    k ∈ (levelGraphOf a).K (T.mv N V hV) ↔ ∃ u ∈ N, CentralisesModProPResidual p N V (u * k) := by
  obtain ⟨m, hm, e⟩ := vertexClass_out_eq_conj V hV
  show k ∈ N ⊔ CentraliserModProPResidual₂ p N _ ↔ _
  rw [e, mem_sup_vertexKernel_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    have h1 := Kc_cj_conj ((SubgroupNormaliser N).inv_mem (le_normaliser_self N hm)) h
    rw [cj_inv_cj_eq_self] at h1
    refine ⟨m⁻¹ * ((u * k) * m * (u * k)⁻¹) * u, N.mul_mem (N.mul_mem (N.inv_mem hm) (conj_mem_of_mem_normaliser₃ h.1 hm)) hu, ?_⟩
    convert h1 using 1
    group
  · rintro ⟨u, hu, h⟩
    refine ⟨m * ((u * k) * m⁻¹ * (u * k)⁻¹) * u, N.mul_mem (N.mul_mem hm (conj_mem_of_mem_normaliser₃ h.1 (N.inv_mem hm))) hu, ?_⟩
    convert Kc_cj_conj (le_normaliser_self N hm) h using 1
    group

end
end AbsoluteGrothendieck.VertexKernelTriviality
