import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.RationalFunctionGaloisGroup

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Lc
open AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

section Img
variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]

theorem mem_closedCyclic_map_iff (π : G →* E) (hc : Continuous π) (ν : G) (u : E) :
    u ∈ ClosedCyclicSubgroup₂ (π ν) ↔ ∃ γ ∈ ClosedCyclicSubgroup₂ ν, π γ = u := by
  have h1 : ((ClosedCyclicSubgroup₂ (π ν) : Subgroup E) : Set E) = π '' ((ClosedCyclicSubgroup₂ ν : Subgroup G) : Set G) := by
    simp only [ClosedCyclicSubgroup₂, Subgroup.topologicalClosure_coe]
    have hz : ((Subgroup.zpowers (π ν) : Subgroup E) : Set E) = π '' (Subgroup.zpowers ν : Set G) := by
      rw [← MonoidHom.map_zpowers, Subgroup.coe_map]
    rw [hz]
    apply le_antisymm
    · exact closure_minimal (Set.image_mono subset_closure) ((isClosed_closure.isCompact.image hc).isClosed)
    · exact image_closure_subset_closure_image hc
  constructor
  · intro h
    have h' : u ∈ ((ClosedCyclicSubgroup₂ (π ν) : Subgroup E) : Set E) := h
    rw [h1] at h'
    exact h'
  · rintro ⟨γ, hγ, rfl⟩
    show π γ ∈ ((ClosedCyclicSubgroup₂ (π ν) : Subgroup E) : Set E)
    rw [h1]
    exact ⟨γ, hγ, rfl⟩
end Img

def conjugationByHom {E : Type} [Group E] (t : E) : E →* E := MonoidHom.mk' (fun g => t * g * t⁻¹) (fun a b => by group)

theorem conjugationByHom_apply {E : Type} [Group E] (t g : E) : conjugationByHom t g = t * g * t⁻¹ := rfl

theorem conj_mem_closedCyclic_conj_iff {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (t x e : E) : t * e * t⁻¹ ∈ ClosedCyclicSubgroup₂ (t * x * t⁻¹) ↔ e ∈ ClosedCyclicSubgroup₂ x := by
  have hc : Continuous (conjugationByHom t) := by
    show Continuous (fun g : E => t * g * t⁻¹)
    fun_prop
  rw [← conjugationByHom_apply t x, ← conjugationByHom_apply t e, mem_closedCyclic_map_iff _ hc]
  constructor
  · rintro ⟨γ, hγ, he⟩
    have : γ = e := by simpa [conjugationByHom_apply] using he
    exact this ▸ hγ
  · exact fun h => ⟨e, h, rfl⟩

theorem lc_bot_eq {E : Type} [Group E] (a b : E) : ((a : E ⧸ (⊥ : Subgroup E)) = b) ↔ a = b := by
  rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one]

theorem levelGenusAndPoints_of_inertia_generated (hP : Pui_Cut) : LevelStatement := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x K _ _ y hε hm hF M
  obtain ⟨Ω, iF, iA, iB, iT, iC, ι, π, hι, hc, hpr, hun, hcusp⟩ := hF
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := lc_compact (K := K) (Ω := Ω)
  let q := QuotientGroup.mk' (⊥ : Subgroup E)
  refine ⟨Ω, iF, iA, iB, iT, iC, ι, ⊥, inferInstance, q.comp π, hι, ?_, hm.nrm M, ?_, ?_, ?_, ?_⟩
  · intro l hl u hu
    rw [Subgroup.mem_bot] at hu
    rw [hu]
    exact characterModOn_one hl
  · exact continuous_quot_mk.comp hc
  · intro γ e he z
    have h : π γ = e := (lc_bot_eq _ _).1 he
    rw [← h]
    exact hpr γ z
  · intro O a hA hne γ hI
    rw [MonoidHom.comp_apply, hun O a hA hne γ hI, map_one]
  · intro c
    obtain ⟨O, f, ν, hA, hf, hI, hν, hπ⟩ := hcusp c
    have hpu := hP K Ω O (algebraMap K Ω (y c)) ν (fun M => ι (ε M)) hA hI
      (fun M => (hε.1 M).map_of_injective ι.injective) hν
    refine ⟨O, f, x c.castSucc, ν, hA, hf, ?_, hI, hν M, ?_, fun l _ => by simp⟩
    · intro e
      rw [sup_bot_eq, ← conj_mem_closedCyclic_conj_iff f, ← hπ, mem_closedCyclic_map_iff π hc]
      constructor
      · rintro ⟨γ, hγ, he⟩
        exact ⟨γ, (hpu γ).1 hγ, (lc_bot_eq _ _).1 he⟩
      · rintro ⟨γ, hγ, he⟩
        exact ⟨γ, (hpu γ).2 hγ, (lc_bot_eq _ _).2 he⟩
    · rw [MonoidHom.comp_apply, hπ]
      rfl

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Lc
