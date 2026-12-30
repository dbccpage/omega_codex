import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelLemmas

namespace AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
open AbsoluteGrothendieck.VertexKernelTriviality
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def autPreservingSubgroup (N : Subgroup F) : Subgroup (MulAut F) where
  carrier := {ψ : MulAut F | PreservesSubgroup ψ N}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {ψ χ : MulAut F} h1 h2 f => (h1 (χ f)).trans (h2 f)
  inv_mem' := fun {ψ : MulAut F} h f => by
    have := h (ψ⁻¹ f)
    rw [MulAut.apply_inv_self] at this
    exact this.symm

def autTrivialOnCosets (N : Subgroup F) : Subgroup (MulAut F) where
  carrier := {ψ : MulAut F | ∀ f : F, ψ f * f⁻¹ ∈ N}
  one_mem' := fun f => by simp
  mul_mem' := fun {ψ χ : MulAut F} h1 h2 f => by
    have := N.mul_mem (h1 (χ f)) (h2 f)
    simpa [mul_assoc] using this
  inv_mem' := fun {ψ : MulAut F} h f => by
    have := N.inv_mem (h (ψ⁻¹ f))
    rw [MulAut.apply_inv_self] at this
    simpa using this

def continuousMulAutSubgroup (F : Type) [Group F] [TopologicalSpace F] [CompactSpace F] [T2Space F] : Subgroup (MulAut F) where
  carrier := {ψ : MulAut F | Continuous ψ}
  one_mem' := continuous_id
  mul_mem' := fun {ψ χ : MulAut F} (h1 : Continuous ψ) (h2 : Continuous χ) => h1.comp h2
  inv_mem' := fun {ψ : MulAut F} (h : Continuous ψ) =>
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := ψ.toEquiv) h

theorem invariant_levels_core_holds (p : ℕ) [Fact p.Prime] : Core_Cut p := by
  intro l _ F _ _ _ _ _ _ φ N B A M hφ kB kA hAB hM hAN
  have kBi : ∀ i : ℤ, PreservesSubgroup (φ ^ i) B := fun i => (autPreservingSubgroup (B : Subgroup F)).zpow_mem kB i
  have kAi : ∀ i : ℤ, PreservesSubgroup (φ ^ i) A := fun i => (autPreservingSubgroup (A : Subgroup F)).zpow_mem kA i
  let C : Subgroup F :=
    { carrier := {x : F | ∀ b ∈ B, ∀ i : ℤ, b * (φ ^ i) x * b⁻¹ ∈ M}
      one_mem' := fun b _ i => by simpa using M.toSubgroup.one_mem
      mul_mem' := fun {g h : F} hg hh b hb i => by
        have := M.toSubgroup.mul_mem (hg b hb i) (hh b hb i)
        simpa [mul_assoc] using this
      inv_mem' := fun {g : F} hg b hb i => by
        have := M.toSubgroup.inv_mem (hg b hb i)
        simpa [mul_assoc] using this }
  have hCM : C ≤ (M : Subgroup F) := fun g hg => by simpa using hg 1 B.toSubgroup.one_mem 0
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one M.isOpen M.toSubgroup.one_mem
  obtain ⟨j, hj⟩ := hφ.2 U.toOpenSubgroup
  have hpos : (0 : ℤ) < (p ^ j : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos j
  have hC : IsOpen (C : Set F) := by
    refine Subgroup.isOpen_of_mem_nhds C (g := 1) ?_
    have ho : IsOpen (⋂ r ∈ Finset.range (p ^ j), (φ ^ r : MulAut F) ⁻¹' (U : Set F)) :=
      isOpen_biInter_finset fun r _ => U.isOpen.preimage ((continuousMulAutSubgroup F).pow_mem hφ.1 r)
    refine Filter.mem_of_superset (ho.mem_nhds ?_) fun x hx b _ i => ?_
    · simp only [Set.mem_iInter, Set.mem_preimage, map_one]
      exact fun _ _ => U.toSubgroup.one_mem
    · simp only [Set.mem_iInter, Set.mem_preimage] at hx
      obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i hpos.ne')
      have h1 : (φ ^ r) x ∈ U.toSubgroup := hx r (Finset.mem_range.2 (by
        have := Int.emod_lt_of_pos i hpos
        rw [hr] at this
        exact_mod_cast this))
      have h2 := (autTrivialOnCosets U.toSubgroup).zpow_mem (show φ ^ p ^ j ∈ autTrivialOnCosets U.toSubgroup from hj) (i / (p ^ j : ℕ))
        ((φ ^ r) x)
      have h3 : φ ^ i = (φ ^ p ^ j) ^ (i / (p ^ j : ℕ)) * φ ^ r := by
        rw [← zpow_natCast φ r, ← hr, ← zpow_natCast φ (p ^ j), ← zpow_mul, ← zpow_add, Int.mul_ediv_add_emod]
      refine hU (U.isNormal'.conj_mem _ ?_ b)
      rw [h3]
      simpa using U.toSubgroup.mul_mem h2 h1
  have hn : (B : Subgroup F) ≤ SubgroupNormaliser C := le_normaliser_of_conj_mem₂ fun g hg u hu b hb i => by
    have := hu (b * (φ ^ i) g) (B.toSubgroup.mul_mem hb ((kBi i g).2 hg)) i
    simpa [mul_assoc] using this
  refine ⟨⟨C, hC⟩, ⟨⟨⟨fun g hg => hAB.1 (hM.2.1 (hCM hg)), hn⟩, fun g hg => hM.2.1 (hCM hg), ?_⟩, fun f => ?_⟩, hCM⟩
  · refine (Pp_iff_forall_pow_mem (U := ⟨C, hC⟩) (le_trans hAB.1 hn)).2 fun s hs => ?_
    obtain ⟨a, ha⟩ := hM.2.2
    refine ⟨a, fun b hb i => ?_⟩
    have := pow_relIndex_mem_of_le_normaliser (le_trans (show (A : Subgroup F) ≤ N from hAN) hM.1.2)
      (conj_mem_of_mem_normaliser₃ (hAB.2 hb) ((kAi i s).2 hs))
    rw [ha, conj_pow, ← map_pow] at this
    exact this
  · refine ⟨fun h b hb i => ?_, fun h b hb i => ?_⟩
    · have := h b hb (i - 1)
      rwa [← MulAut.mul_apply, ← zpow_add_one, sub_add_cancel] at this
    · have := h b hb (i + 1)
      rwa [zpow_add_one, MulAut.mul_apply] at this

end
end AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
