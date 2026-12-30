import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupTreeDefs

namespace AbsoluteGrothendieck.VertexKernelTriviality
open AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem cj_mul_eq_cj_cj (g h : F) (X : Subgroup F) : cj (g * h) X = cj g (cj h X) := by
  unfold cj; rw [Subgroup.map_map]; congr 1; ext y; simp [mul_assoc]
omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem cj_one_eq_self (X : Subgroup F) : cj 1 X = X := by
  unfold cj; ext y; simp
omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem cj_inv_cj_eq_self (g : F) (X : Subgroup F) : cj g⁻¹ (cj g X) = X := by rw [← cj_mul_eq_cj_cj, inv_mul_cancel, cj_one_eq_self]
omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem cj_le_cj_of_le (g : F) {X Y : Subgroup F} (h : X ≤ Y) : cj g X ≤ cj g Y := Subgroup.map_mono h

def ClS {Ω : Type} (c : F → Ω → Ω) (c1 : ∀ a : Ω, c 1 a = a) (cm : ∀ (g h : F) (a : Ω), c (g * h) a = c g (c h a))
    (N : Subgroup F) (S : Set Ω) : Setoid S where
  r := fun a b : S => ∃ u ∈ N, b.1 = c u a.1
  iseqv := ⟨fun a => ⟨1, N.one_mem, (c1 _).symm⟩, fun ⟨u, hu, h⟩ => ⟨u⁻¹, N.inv_mem hu, by
      rw [h, ← cm, inv_mul_cancel, c1]⟩,
    fun ⟨u, hu, h⟩ ⟨u', hu', h'⟩ => ⟨u' * u, N.mul_mem hu' hu, by rw [h', h, cm]⟩⟩

open Classical in
def clA {Ω : Type} (c : F → Ω → Ω) (c1 : ∀ a : Ω, c 1 a = a) (cm : ∀ (g h : F) (a : Ω), c (g * h) a = c g (c h a))
    (N : Subgroup F) (S : Set Ω) (hS : ∀ h ∈ SubgroupNormaliser N, ∀ a ∈ S, c h a ∈ S) (h : F) :
    Quotient (ClS c c1 cm N S) → Quotient (ClS c c1 cm N S) :=
  if hh : h ∈ SubgroupNormaliser N then Quotient.map (fun a : S => (⟨c h a.1, hS h hh a.1 a.2⟩ : S)) fun a b ⟨u, hu, e⟩ =>
    ⟨h * u * h⁻¹, conj_mem_of_mem_normaliser₃ hh hu, by
      show c h b.1 = c (h * u * h⁻¹) (c h a.1)
      rw [e, ← cm, ← cm]; simp⟩
  else id

theorem classAction_mk {Ω : Type} (c : F → Ω → Ω) (c1 : ∀ a : Ω, c 1 a = a)
    (cm : ∀ (g h : F) (a : Ω), c (g * h) a = c g (c h a)) (N : Subgroup F) (S : Set Ω)
    (hS : ∀ h ∈ SubgroupNormaliser N, ∀ a ∈ S, c h a ∈ S) {h : F} (hh : h ∈ SubgroupNormaliser N) (a : S) :
    clA c c1 cm N S hS h (Quotient.mk _ a) = Quotient.mk _ ⟨c h a.1, hS h hh a.1 a.2⟩ := by
  unfold clA; rw [dif_pos hh]; rfl

theorem clA_mul {Ω : Type} (c : F → Ω → Ω) (c1 : ∀ a : Ω, c 1 a = a)
    (cm : ∀ (g h : F) (a : Ω), c (g * h) a = c g (c h a)) (N : Subgroup F) (S : Set Ω)
    (hS : ∀ h ∈ SubgroupNormaliser N, ∀ a ∈ S, c h a ∈ S) (g : F) (hg : g ∈ SubgroupNormaliser N) (h : F) (hh : h ∈ SubgroupNormaliser N)
    (q : Quotient (ClS c c1 cm N S)) : clA c c1 cm N S hS (g * h) q = clA c c1 cm N S hS g (clA c c1 cm N S hS h q) := by
  induction q using Quotient.inductionOn with
  | h a =>
    rw [classAction_mk _ _ _ _ _ _ hh, classAction_mk _ _ _ _ _ _ hg, classAction_mk _ _ _ _ _ _ ((SubgroupNormaliser N).mul_mem hg hh)]
    congr 2
    exact cm _ _ _

theorem clA_N {Ω : Type} (c : F → Ω → Ω) (c1 : ∀ a : Ω, c 1 a = a)
    (cm : ∀ (g h : F) (a : Ω), c (g * h) a = c g (c h a)) (N : Subgroup F) (S : Set Ω)
    (hS : ∀ h ∈ SubgroupNormaliser N, ∀ a ∈ S, c h a ∈ S) (u : F) (hu : u ∈ N) (q : Quotient (ClS c c1 cm N S)) :
    clA c c1 cm N S hS u q = q := by
  induction q using Quotient.inductionOn with
  | h a =>
    rw [classAction_mk _ _ _ _ _ _ (le_normaliser_self N hu)]
    exact (Quotient.sound (s := ClS c c1 cm N S) ⟨u, hu, rfl⟩).symm

def conjSubgroupTriple (h : F) (t : Subgroup F × Subgroup F × Subgroup F) : Subgroup F × Subgroup F × Subgroup F :=
  (cj h t.1, cj h t.2.1, cj h t.2.2)
omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem cj3_one (t : Subgroup F × Subgroup F × Subgroup F) : conjSubgroupTriple 1 t = t := by simp [conjSubgroupTriple, cj_one_eq_self]
omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem cj3_mul (g h : F) (t : Subgroup F × Subgroup F × Subgroup F) : conjSubgroupTriple (g * h) t = conjSubgroupTriple g (conjSubgroupTriple h t) := by
  simp [conjSubgroupTriple, cj_mul_eq_cj_cj]

variable {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F} {n : ℕ} {x : Fin n → F} {g : ℕ} {N : Subgroup F}
def SubgroupTreeData.EdgesWithEnds (T : SubgroupTreeData F) (N : Subgroup F) : Set (Subgroup F × Subgroup F × Subgroup F) :=
  {t | T.AreEndsOfEdge N t.1 t.2.1 t.2.2}
theorem conjSubgroupTriple_mem_Ds (a : T.Ax1 p x g N) : ∀ h ∈ SubgroupNormaliser N, ∀ t ∈ T.EdgesWithEnds N, conjSubgroupTriple h t ∈ T.EdgesWithEnds N := by
  rintro h hh t ⟨a1, a2, a3, a4, a5, a6⟩
  refine ⟨a.eqE h hh _ a1, a.eqV h hh _ a2, a.eqV h hh _ a3, fun e => a4 ?_, cj_le_cj_of_le h a5, cj_le_cj_of_le h a6⟩
  have := congrArg (cj h⁻¹) e
  simpa [conjSubgroupTriple, cj_inv_cj_eq_self] using this
abbrev SubgroupTreeData.VertexClasses₂ (T : SubgroupTreeData F) (N : Subgroup F) : Type := Quotient (ClS cj cj_one_eq_self cj_mul_eq_cj_cj N (T.VertexSubgroups N))
abbrev SubgroupTreeData.DartClasses (T : SubgroupTreeData F) (N : Subgroup F) : Type := Quotient (ClS conjSubgroupTriple cj3_one cj3_mul N (T.EdgesWithEnds N))
def SubgroupTreeData.mv (T : SubgroupTreeData F) (N : Subgroup F) (V : Subgroup F) (h : V ∈ T.VertexSubgroups N) : T.VertexClasses₂ N := Quotient.mk _ ⟨V, h⟩
def SubgroupTreeData.md (T : SubgroupTreeData F) (N : Subgroup F) (C U U' : Subgroup F) (h : T.AreEndsOfEdge N C U U') : T.DartClasses N :=
  Quotient.mk _ ⟨(C, U, U'), h⟩

theorem finite_vertexClasses (a : T.Ax1 p x g N) : Finite (T.VertexClasses₂ N) := by
  obtain ⟨r, V, h1, h2, -⟩ := a.finV
  refine Finite.of_surjective (fun i : Fin r => T.mv N (V i) (h1 i)) fun q => ?_
  induction q using Quotient.inductionOn with
  | h W =>
    obtain ⟨i, hi, -⟩ := h2 W.1 W.2
    exact ⟨i, Quotient.sound hi⟩
theorem finite_dartClasses (a : T.Ax1 p x g N) : Finite (T.DartClasses N) := by
  obtain ⟨S, h1, h2⟩ := a.finE
  have : Finite (S ∩ T.EdgesWithEnds N : Set _) := (h1.inter_of_left _).to_subtype
  refine Finite.of_surjective (fun t : (S ∩ T.EdgesWithEnds N : Set _) => (Quotient.mk _ ⟨t.1, t.2.2⟩ : T.DartClasses N)) fun q => ?_
  induction q using Quotient.inductionOn with
  | h W =>
    obtain ⟨t, t1, t2, u, hu, e1, e2, e3⟩ := h2 _ _ _ W.2
    exact ⟨⟨t, t1, t2⟩, Quotient.sound ⟨u, hu, Prod.ext e1 (Prod.ext e2 e3)⟩⟩

def levelGraphOf (a : T.Ax1 p x g N) : LevelGraphWithLegs N n where
  V := T.VertexClasses₂ N
  Dt := T.DartClasses N
  fV := @Fintype.ofFinite _ (finite_vertexClasses a)
  fD := @Fintype.ofFinite _ (finite_dartClasses a)
  rev := Quotient.map (fun t : T.EdgesWithEnds N => (⟨(t.1.1, t.1.2.2, t.1.2.1), t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2.1.symm,
      t.2.2.2.2.2.2, t.2.2.2.2.2.1⟩ : T.EdgesWithEnds N)) fun _ _ ⟨u, hu, e⟩ => ⟨u, hu, by
        show (_, _, _) = conjSubgroupTriple u (_, _, _)
        rw [e]; rfl⟩
  tgt := Quotient.map (fun t : T.EdgesWithEnds N => (⟨t.1.2.2, t.2.2.2.1⟩ : T.VertexSubgroups N)) fun _ _ ⟨u, hu, e⟩ => ⟨u, hu, congrArg (fun t : Subgroup F × Subgroup F × Subgroup F => t.2.2) e⟩
  leg := fun (j : Fin n) (f : F) => T.mv N (a.leg j f).exists.choose (a.leg j f).exists.choose_spec.1
  av := clA cj cj_one_eq_self cj_mul_eq_cj_cj N (T.VertexSubgroups N) a.eqV
  ad := clA conjSubgroupTriple cj3_one cj3_mul N (T.EdgesWithEnds N) (conjSubgroupTriple_mem_Ds a)
  K := fun q : T.VertexClasses₂ N => N ⊔ CentraliserModProPResidual₂ p N q.out.1
  de := fun q : T.VertexClasses₂ N => T.dg N q.out.1
  vertexActionMul := clA_mul _ _ _ _ _ _
  ad_mul := clA_mul _ _ _ _ _ _
  vertexAction_trivial := clA_N _ _ _ _ _ _
  ad_N := clA_N _ _ _ _ _ _

def SubgroupTreeData.VertexLiesOver (p : ℕ) (T : SubgroupTreeData F) (N2 N1 : Subgroup F) (v : T.VertexClasses₂ N2) (w : T.VertexClasses₂ N1) : Prop :=
  ∃ (V : Subgroup F) (h : V ∈ T.VertexSubgroups N2) (h' : Im p N1 V ∈ T.VertexSubgroups N1), v = T.mv N2 V h ∧ w = T.mv N1 (Im p N1 V) h'
def sysOf (a : T.Ax p x g) : Sys F n :=
  ⟨fun N : OpenSubgroup F => levelGraphOf (a.1 N), fun N2 N1 : OpenSubgroup F => T.VertexLiesOver p N2.toSubgroup N1.toSubgroup⟩

end
end AbsoluteGrothendieck.VertexKernelTriviality
