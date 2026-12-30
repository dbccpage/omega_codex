import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.SumZero

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
open Classical AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CrossedProductTowers.CP MulAction
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {U : Subgroup F}
  [Finite (F ⧸ U)] {m : ℕ} {l : F → ZMod m} {n n1 : ℕ} {x : Fin n → F} {cb : Fin n1 → Fin n}
  {tb : Fin n1 → F}

def cuspOrbitIndex (U : Subgroup F) [Finite (F ⧸ U)] (x : Fin n → F) (cb : Fin n1 → Fin n) (tb : Fin n1 → F)
    (hU : IsOpen (U : Set F)) (b : Fin n1) : subgroupCusps U x :=
  (existsUnique_subgroupCusp_doubleCoset U x hU (cb b) (tb b)).exists.choose

theorem cuspOrbitIndex_spec (hU : IsOpen (U : Set F)) (b : Fin n1) :
    (cuspOrbitIndex U x cb tb hU b).1 = cb b ∧ ∃ v ∈ U, ∃ s ∈ Cyc (x (cb b)), tb b = v * subgroupCuspConjugator U x (cuspOrbitIndex U x cb tb hU b) * s :=
  (existsUnique_subgroupCusp_doubleCoset U x hU (cb b) (tb b)).exists.choose_spec

theorem cuspOrbitIndex_bijective (hU : IsOpen (U : Set F)) (hL : ListsCuspDoubleCosets x U cb tb) : Function.Bijective (cuspOrbitIndex U x cb tb hU) := by
  constructor
  · intro b b' hbb
    obtain ⟨h1, v, hv, s, hs, ht⟩ := cuspOrbitIndex_spec (cb := cb) (tb := tb) hU b
    obtain ⟨h1', v', hv', s', hs', ht'⟩ := cuspOrbitIndex_spec (cb := cb) (tb := tb) hU b'
    set i := cuspOrbitIndex U x cb tb hU b with hi
    rw [← hbb] at h1' ht'
    obtain ⟨b0, -, hu⟩ := hL i.1 (subgroupCuspConjugator U x i)
    rw [← h1] at hs
    rw [← h1'] at hs'
    have e1 := hu b ⟨h1.symm, v⁻¹, U.inv_mem hv, s⁻¹, (Cyc _).inv_mem hs, by rw [ht]; group⟩
    have e2 := hu b' ⟨h1'.symm, v'⁻¹, U.inv_mem hv', s'⁻¹, (Cyc _).inv_mem hs', by rw [ht']; group⟩
    exact e1.trans e2.symm
  · intro i
    obtain ⟨b, ⟨hb, u, hu, z, hz, ht⟩, -⟩ := hL i.1 (subgroupCuspConjugator U x i)
    refine ⟨b, ?_⟩
    obtain ⟨i0, -, hi0⟩ := existsUnique_subgroupCusp_doubleCoset U x hU (cb b) (tb b)
    have e1 := hi0 (cuspOrbitIndex U x cb tb hU b) (cuspOrbitIndex_spec hU b)
    rw [← hb] at hz
    have e2 := hi0 i ⟨hb.symm, u⁻¹, U.inv_mem hu, z⁻¹, (Cyc _).inv_mem hz, by rw [ht]; group⟩
    exact e1.trans e2.symm

theorem character_cuspElement_eq_cuspOrbitIndex (hU : IsOpen (U : Set F)) (hl : CurveSurfaceGroup.IsLocallyConstantCharacter m U l) (b : Fin n1) :
    l (cu U (tb b) (x (cb b))) = l (subgroupCuspGenerator U x (cuspOrbitIndex U x cb tb hU b)) := by
  obtain ⟨hi, v, hv, s, hs, ht⟩ := cuspOrbitIndex_spec (cb := cb) (tb := tb) hU b
  set i := cuspOrbitIndex U x cb tb hU b
  set T := subgroupCuspConjugator U x i
  have hxx : x (cb b) ∈ Cyc (x (cb b)) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have hsx : s * x (cb b) * s⁻¹ = x (cb b) := by
    rw [mul_comm_of_mem_cyc₃ (x (cb b)) hs hxx]; group
  have e : tb b * x (cb b) * (tb b)⁻¹ = v * (T * x (cb b) * T⁻¹) * v⁻¹ := by
    rw [ht]
    calc v * T * s * x (cb b) * (v * T * s)⁻¹ = v * T * (s * x (cb b) * s⁻¹) * T⁻¹ * v⁻¹ := by group
      _ = _ := by rw [hsx]; group
  unfold subgroupCuspGenerator cu
  rw [hi, e, relIndex_zpowers_conj hv, relIndex_cyc_eq_relIndex_zpowers _ U hU, conj_pow]
  apply character_map_conj hl hv
  exact pow_relIndex_zpowers_mem _

theorem sum_character_cuspElement_eq_zero {g : ℕ} {α β : Fin g → F} (hU : IsOpen (U : Set F)) (hr : rel α β x = 1)
    (hL : ListsCuspDoubleCosets x U cb tb) (hl : CurveSurfaceGroup.IsLocallyConstantCharacter m U l) : ∑ b : Fin n1, l (cu U (tb b) (x (cb b))) = 0 := by
  rw [Fintype.sum_bijective (cuspOrbitIndex U x cb tb hU) (cuspOrbitIndex_bijective hU hL) _ (fun i => l (subgroupCuspGenerator U x i))
    (character_cuspElement_eq_cuspOrbitIndex hU hl)]
  exact sum_character_cuspOrbits_eq_zero hU hr hl

end
end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
