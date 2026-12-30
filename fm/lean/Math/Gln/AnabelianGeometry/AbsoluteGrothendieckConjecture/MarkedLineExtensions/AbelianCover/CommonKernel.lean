import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.ProfiniteNormalisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.Isomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableOpenSubgroup.ProcyclicAndRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {M : ℕ+} {m : ℕ} {x : Fin (m + 3) → E}

theorem commonKernel_le_ker : Uab pr M ≤ pr.ker := fun _ h => h.1

instance instNormalCommonKernel : (Uab pr M).Normal :=
  ⟨fun f hf e => ⟨(MonoidHom.normal_ker pr).conj_mem f hf.1 e, fun l hl => hf.2 _ (isCharacterModOn_comp_conj hl e)⟩⟩

theorem pow_mem_characterKernel {y : E} (hy : y ∈ pr.ker) : y ^ (M : ℕ) ∈ Uab pr M :=
  ⟨pr.ker.pow_mem hy _, fun l hl => by rw [characterModOn_pow hl hy]; simp⟩

theorem isOpen_characterKernel₂ (hm : Mark pr x) : IsOpen {u : pr.ker | (u : E) ∈ Uab pr M} := by
  classical
  have h : {u : pr.ker | (u : E) ∈ Uab pr M} = ⋂ a : Fin (m + 3) → ZMod M,
      {u : pr.ker | ∀ l : E → ZMod M, IsCharacterModOn pr.ker M l → (∀ c, l (x c) = a c) → l u = 0} := by
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun hu a l hl _ => hu.2 l hl, fun hu => ⟨u.2, fun l hl => hu _ l hl fun _ => rfl⟩⟩
  rw [h]
  refine isOpen_iInter_of_finite fun a => ?_
  by_cases ha : ∃ l : E → ZMod M, IsCharacterModOn pr.ker M l ∧ ∀ c, l (x c) = a c
  · obtain ⟨l0, h0, h1⟩ := ha
    convert h0.1.isOpen_fiber 0 using 1
    ext u
    refine ⟨fun hu => hu l0 h0 h1, fun hu l hl h2 => ?_⟩
    have h3 := (hm.ab M).2 _ (isCharacterModOn_sub_mul hl h0 1) (fun c => by simp [h1, h2]) u u.2
    have h4 : l0 u = 0 := hu
    simpa [h4] using h3
  · convert isOpen_univ
    ext u
    exact ⟨fun _ => trivial, fun _ l hl h2 => (ha ⟨l, hl, h2⟩).elim⟩

theorem isClosed_characterKernel (hm : Mark pr x) : IsClosed (Uab pr M : Set E) := by
  have h1 : IsClosed (((Uab pr M).subgroupOf pr.ker : Subgroup pr.ker) : Set pr.ker) :=
    Subgroup.isClosed_of_isOpen _ (isOpen_characterKernel₂ hm)
  convert (ker_closed hm.cont).isClosedMap_subtype_val _ h1 using 1
  ext z
  exact ⟨fun h => ⟨⟨z, h.1⟩, h, rfl⟩, fun ⟨u, h, e⟩ => e ▸ h⟩

theorem mem_closedCyclic_conj_iff (y t z : E) : z ∈ ClosedCyclicSubgroup₂ (t * y * t⁻¹) ↔ t⁻¹ * z * t ∈ ClosedCyclicSubgroup₂ y := ProPCurveIsomorphisms.ProPIsomorphismAssembly.mem_cyc_conj_iff_conj_mem₂ y t z

theorem exists_inv_pow_mul_mem_closedCyclic_pow {y z : E} (hz : z ∈ ClosedCyclicSubgroup₂ y) : ∃ i : ℕ, i < M ∧ (y ^ i)⁻¹ * z ∈ ClosedCyclicSubgroup₂ (y ^ (M : ℕ)) := by
  have hc : IsClosed (⋃ i : Fin M, (fun z : E => (y ^ (i : ℕ))⁻¹ * z) ⁻¹' (ClosedCyclicSubgroup₂ (y ^ (M : ℕ)) : Set E)) :=
    isClosed_iUnion_of_finite fun i => (isClosed_closedCyclic _).preimage (by fun_prop)
  have hs : ((Subgroup.zpowers y : Subgroup E) : Set E) ⊆
      ⋃ i : Fin M, (fun z : E => (y ^ (i : ℕ))⁻¹ * z) ⁻¹' (ClosedCyclicSubgroup₂ (y ^ (M : ℕ)) : Set E) := by
    rintro _ ⟨a, rfl⟩
    have h0 : (0 : ℤ) < (M : ℕ) := by exact_mod_cast M.pos
    have h1 := Int.emod_nonneg a h0.ne'
    have h2 := Int.emod_lt_of_pos a h0
    refine Set.mem_iUnion.2 ⟨⟨(a % (M : ℕ)).toNat, by omega⟩, ?_⟩
    have h3 : (y ^ (a % (M : ℕ)).toNat)⁻¹ * y ^ a = (y ^ (M : ℕ)) ^ (a / (M : ℕ)) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h1, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add]
      congr 1
      have := Int.mul_ediv_add_emod a (M : ℕ)
      linarith
    show (y ^ (a % (M : ℕ)).toNat)⁻¹ * y ^ a ∈ ClosedCyclicSubgroup₂ _
    rw [h3]
    exact Subgroup.zpow_mem _ (self_mem_closedCyclic _) _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (closure_minimal hs hc hz)
  exact ⟨i, i.2, hi⟩

theorem exists_character_single_sub_single (hm : Mark pr x) (c c' : Fin (m + 3)) (a : ZMod M) : ∃ l : E → ZMod M, IsCharacterModOn pr.ker M l ∧
    ∀ j, l (x j) = (Pi.single c a : Fin (m + 3) → ZMod M) j - (Pi.single c' a : Fin (m + 3) → ZMod M) j :=
  ((hm.ab M).1 _).2 (by simp [Finset.sum_sub_distrib])

theorem mem_closedCyclic_iff_mem_closedCyclic_pow (hm : Mark pr x) (c : Fin (m + 3)) {z : E} (hU : z ∈ Uab pr M) :
    z ∈ ClosedCyclicSubgroup₂ (x c) ↔ z ∈ ClosedCyclicSubgroup₂ (x c ^ (M : ℕ)) := by
  refine ⟨fun hz => ?_, fun hz => closedCyclic_le_of_isClosed (isClosed_closedCyclic _) (Subgroup.pow_mem _ (self_mem_closedCyclic _) _) hz⟩
  obtain ⟨i, hi, h⟩ := exists_inv_pow_mul_mem_closedCyclic_pow (M := M) hz
  obtain ⟨c', hc⟩ := exists_ne c
  obtain ⟨l, hl, h1⟩ := exists_character_single_sub_single hm c c' (1 : ZMod M)
  have h2 : l (x c) = 1 := by simp [h1, hc.symm]
  have h3 := closedCyclic_le_of_isClosed (isClosed_characterKernel hm) (pow_mem_characterKernel (M := M) (hm.mem c)) h
  have h4 : x c ^ i ∈ Uab pr M := by
    simpa using (Uab pr M).inv_mem ((Uab pr M).mul_mem h3 ((Uab pr M).inv_mem hU))
  have h5 := h4.2 l hl
  rw [characterModOn_pow hl (hm.mem c), h2, mul_one, ZMod.natCast_eq_zero_iff] at h5
  simpa [Nat.eq_zero_of_dvd_of_lt h5 hi] using h

theorem mem_characterKernel_of_forall_character (hm : Mark pr x) {f : E} (hf : f ∈ pr.ker)
    (h : ∀ (c : Fin (m + 3)) (l : E → ZMod M), IsCharacterModOn pr.ker M l → l (x c) = 0 → l f = 0) : f ∈ Uab pr M := by
  refine ⟨hf, fun l hl => ?_⟩
  have h01 : (1 : Fin (m + 3)) ≠ 0 := by simp
  have h02 : (0 : Fin (m + 3)) ≠ 2 := fun h => by have := congrArg Fin.val h; rw [Fin.val_two] at this; simp at this
  have h12 : (1 : Fin (m + 3)) ≠ 2 := fun h => by have := congrArg Fin.val h; rw [Fin.val_two] at this; simp at this
  obtain ⟨l', hl', h1⟩ := exists_character_single_sub_single hm 0 2 (l (x 0))
  have h2 := h 1 l' hl' (by simp [h1, h01, h12])
  have h3 := h 0 _ (isCharacterModOn_sub_mul hl hl' 1) (by simp [h1, h02])
  simpa [h2] using h3

end
end AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
