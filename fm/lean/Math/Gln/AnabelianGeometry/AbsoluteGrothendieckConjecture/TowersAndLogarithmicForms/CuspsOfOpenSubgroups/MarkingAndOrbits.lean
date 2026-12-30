import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.Representatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOfLifts.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem mem_cyc_conj_iff_conj_mem_cyc (t a z : F) : z ∈ Cyc (t * a * t⁻¹) ↔ t⁻¹ * z * t ∈ Cyc a := by
  constructor
  · intro h
    have := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.conj_mem_cyc_conj₄ t⁻¹ h
    simpa [mul_assoc] using this
  · intro h
    have := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.conj_mem_cyc_conj₄ t h
    simpa [mul_assoc] using this

variable {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups (hp : p ≠ 2) (hP : ProP p F) (hM : MarkSys p α β x) (c c' : Fin n) (t t' d : F)
    (hd : d ≠ 1) (h1 : d ∈ Cyc (t * x c * t⁻¹)) (h2 : d ∈ Cyc (t' * x c' * t'⁻¹)) :
    c = c' ∧ t⁻¹ * t' ∈ Cyc (x c) := by
  have hC := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.cusp_main_of p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) hp F g n α β x hP hM
  have hz : t⁻¹ * d * t ∈ Cyc (x c) := (mem_cyc_conj_iff_conj_mem_cyc t (x c) d).1 h1
  have hz1 : t⁻¹ * d * t ≠ 1 := by
    intro h; apply hd
    calc d = t * (t⁻¹ * d * t) * t⁻¹ := by group
      _ = 1 := by rw [h]; group
  have hs : (t'⁻¹ * t) * (t⁻¹ * d * t) * (t'⁻¹ * t)⁻¹ ∈ Cyc (x c') := by
    have := (mem_cyc_conj_iff_conj_mem_cyc t' (x c') d).1 h2
    convert this using 1; group
  obtain ⟨hcc, hst⟩ := hC.2.2 c c' _ _ hz1 hz hs
  refine ⟨hcc, ?_⟩
  have := (Cyc (x c)).inv_mem hst
  simpa using this

variable (V : Subgroup F) [Finite (F ⧸ V)] (x)

theorem subgroupCuspGenerator_mem (hV : IsOpen (V : Set F)) (i : subgroupCusps V x) : subgroupCuspGenerator V x i ∈ V := by
  have := cyc_pow_relIndex_eq_cyc_inf V hV (subgroupCuspConjugator V x i * x i.1 * (subgroupCuspConjugator V x i)⁻¹)
  have h := Subgroup.le_topologicalClosure (Subgroup.zpowers (subgroupCuspGenerator V x i))
    (Subgroup.mem_zpowers (subgroupCuspGenerator V x i))
  exact ((le_of_eq (this.trans rfl)).trans inf_le_right) (by unfold subgroupCuspGenerator; exact h)

theorem cyc_y (hV : IsOpen (V : Set F)) (i : subgroupCusps V x) :
    Cyc (subgroupCuspGenerator V x i) = Cyc (subgroupCuspConjugator V x i * x i.1 * (subgroupCuspConjugator V x i)⁻¹) ⊓ V :=
  cyc_pow_relIndex_eq_cyc_inf V hV _

theorem subgroupCuspGenerator_ne_one (hp : p ≠ 2) (hP : ProP p F) (hFr : IsFreeProP p (⊤ : Subgroup F)) (hM : MarkSys p α β x)
    (i : subgroupCusps V x) : subgroupCuspGenerator V x i ≠ 1 := by
  intro h
  have hmax := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p hp hP hM i.1
  have h1 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts.sc_tors p hP hFr _ _ (relIndex_cyc_pos V _) h
  apply hmax.1
  calc x i.1 = (subgroupCuspConjugator V x i)⁻¹ * (subgroupCuspConjugator V x i * x i.1 * (subgroupCuspConjugator V x i)⁻¹) * subgroupCuspConjugator V x i := by group
    _ = 1 := by rw [h1]; group

theorem subgroupCusp_eq_of_cyc_generator_conj (hp : p ≠ 2) (hP : ProP p F) (hFr : IsFreeProP p (⊤ : Subgroup F)) (hM : MarkSys p α β x)
    (hV : IsOpen (V : Set F)) (i j : subgroupCusps V x) (w : F) (hw : w ∈ V)
    (h : Cyc (subgroupCuspGenerator V x i) = Cyc (w * subgroupCuspGenerator V x j * w⁻¹)) : i = j := by
  have hyi : subgroupCuspGenerator V x i ∈ Cyc (subgroupCuspGenerator V x i) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have h1 : subgroupCuspGenerator V x i ∈ Cyc (subgroupCuspConjugator V x i * x i.1 * (subgroupCuspConjugator V x i)⁻¹) := by
    rw [cyc_y x V hV] at hyi; exact hyi.1
  have h2 : subgroupCuspGenerator V x i ∈ Cyc ((w * subgroupCuspConjugator V x j) * x j.1 * (w * subgroupCuspConjugator V x j)⁻¹) := by
    rw [h, mem_cyc_conj_iff_conj_mem_cyc] at hyi
    rw [mem_cyc_conj_iff_conj_mem_cyc]
    have hj : Cyc (subgroupCuspGenerator V x j) ≤ Cyc (subgroupCuspConjugator V x j * x j.1 * (subgroupCuspConjugator V x j)⁻¹) := by
      rw [cyc_y x V hV]; exact inf_le_left
    have := (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 (hj hyi)
    convert this using 1; group
  obtain ⟨hc, hs⟩ := cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hP hM _ _ _ _ _ (subgroupCuspGenerator_ne_one p x V hp hP hFr hM i) h1 h2
  obtain ⟨k, -, hk⟩ := existsUnique_subgroupCusp_doubleCoset V x hV i.1 (subgroupCuspConjugator V x i)
  have e1 := hk i ⟨rfl, 1, V.one_mem, 1, (Cyc (x i.1)).one_mem, by group⟩
  have e2 := hk j ⟨hc.symm, w, hw, ((subgroupCuspConjugator V x i)⁻¹ * (w * subgroupCuspConjugator V x j))⁻¹, ?_, by group⟩
  · rw [e1, e2]
  · exact (Cyc (x i.1)).inv_mem hs

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CP
