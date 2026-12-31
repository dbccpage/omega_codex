import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.LinearAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroWeights.ProcyclicFamilies

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_isHom_apply_eq_mul_of_mem_cyc (hP : ProP p F) (V : Subgroup F) (hV : IsOpen (V : Set F)) {y z : F} (hy : y ∈ V)
    (hz : z ∈ Cyc y) : ∃ a : ℤ_[p], ∀ l, IsHom p V l → l z = a * l y := by
  obtain ⟨E, hE, hE1, hErange⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts.exists_padicInt_hom_range_cyc₂ p hP y
  obtain ⟨u, rfl⟩ := (hErange z).1 hz
  have hCV : Cyc y ≤ V := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.cyc_le_of_isClosed₂ (V.isClosed_of_isOpen hV) hy
  refine ⟨Multiplicative.toAdd u, fun l hl => ?_⟩
  let f : ℤ_[p] → ℤ_[p] := fun a => l (E (Multiplicative.ofAdd a))
  have hmem : ∀ a, E (Multiplicative.ofAdd a) ∈ V := fun a => hCV ((hErange _).2 ⟨_, rfl⟩)
  have hf : Continuous f :=
    hl.1.comp_continuous (hE.comp continuous_ofAdd) hmem
  have ha : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    simp only [f, ofAdd_add, map_mul]
    exact hl.2 _ (hmem a) _ (hmem b)
  have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts.sc_lin p f hf ha (Multiplicative.toAdd u)
  simp only [f, ofAdd_toAdd] at this
  rw [this, hE1]

theorem exists_isHom_apply_eq_mul_and_of_cyc_eq_conj (hP : ProP p F) (V : Subgroup F) (hV : IsOpen (V : Set F)) {z y v : F}
    (hy : y ∈ V) (hv : v ∈ V) (h : Cyc z = Cyc (v * y * v⁻¹)) :
    ∃ a b : ℤ_[p], ∀ l, IsHom p V l → l z = a * l y ∧ l y = b * l z := by
  have hvy : v * y * v⁻¹ ∈ V := V.mul_mem (V.mul_mem hv hy) (V.inv_mem hv)
  have hz : z ∈ Cyc (v * y * v⁻¹) := h ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers z)
  have hzV : z ∈ V := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.cyc_le_of_isClosed₂ (V.isClosed_of_isOpen hV) hvy hz
  have hz' : v⁻¹ * z * v ∈ Cyc y := (mem_cyc_conj_iff_conj_mem_cyc v y z).1 hz
  have hy' : v * y * v⁻¹ ∈ Cyc z := h ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  obtain ⟨a, ha⟩ := exists_isHom_apply_eq_mul_of_mem_cyc p hP V hV hy hz'
  obtain ⟨b, hb⟩ := exists_isHom_apply_eq_mul_of_mem_cyc p hP V hV hzV hy'
  refine ⟨a, b, fun l hl => ⟨?_, ?_⟩⟩
  · rw [← ha l hl]
    have := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.isHom_map_conj p hl (V.inv_mem hv) hzV
    simpa using this.symm
  · rw [← hb l hl]
    exact (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.isHom_map_conj p hl hv hy).symm

theorem cyc_conj_eq {a b : F} (t : F) (h : Cyc a = Cyc b) : Cyc (t * a * t⁻¹) = Cyc (t * b * t⁻¹) := by
  ext z; rw [mem_cyc_conj_iff_conj_mem_cyc, mem_cyc_conj_iff_conj_mem_cyc, h]

variable {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (V : Subgroup F) [Finite (F ⧸ V)]

theorem exists_cyc_eq_cyc_conj_subgroupCuspGenerator (hV : IsOpen (V : Set F)) (w : F) (c : Fin n) (t : F) (h : Cyc w = Cyc (t * x c * t⁻¹) ⊓ V) :
    ∃ i : subgroupCusps V x, ∃ v ∈ V, Cyc w = Cyc (v * subgroupCuspGenerator V x i * v⁻¹) := by
  obtain ⟨i, ⟨hic, v, hv, s, hs, ht⟩, -⟩ := existsUnique_subgroupCusp_doubleCoset V x hV c t
  subst hic
  refine ⟨i, v, hv, ?_⟩
  have e : t * x i.1 * t⁻¹ = v * (subgroupCuspConjugator V x i * x i.1 * (subgroupCuspConjugator V x i)⁻¹) * v⁻¹ := by
    rw [ht]
    have hc := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.comm_of_mem_cyc hs
    calc v * subgroupCuspConjugator V x i * s * x i.1 * (v * subgroupCuspConjugator V x i * s)⁻¹
        = v * subgroupCuspConjugator V x i * (s * x i.1) * s⁻¹ * (subgroupCuspConjugator V x i)⁻¹ * v⁻¹ := by group
      _ = _ := by rw [hc]; group
  rw [h, e]
  ext z
  rw [Subgroup.mem_inf, mem_cyc_conj_iff_conj_mem_cyc v _ z, mem_cyc_conj_iff_conj_mem_cyc v (subgroupCuspGenerator V x i) z, cyc_y x V hV, Subgroup.mem_inf]
  have : z ∈ V ↔ v⁻¹ * z * v ∈ V := by
    constructor
    · intro hz; exact V.mul_mem (V.mul_mem (V.inv_mem hv) hz) hv
    · intro hz
      have := V.mul_mem (V.mul_mem hv hz) (V.inv_mem hv)
      simpa [mul_assoc] using this
  rw [this]

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CP
