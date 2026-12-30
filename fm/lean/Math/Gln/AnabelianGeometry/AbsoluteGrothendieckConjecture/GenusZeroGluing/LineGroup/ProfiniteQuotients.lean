import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP FreeSys)
noncomputable section
set_option autoImplicit false
variable (l : ℕ) [Fact l.Prime]

theorem ge_kill {G F : Type} [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hF : ProP l F) (π : G →* F) (hc : Continuous π)
    (hs : Function.Surjective π) (T : Set G) (hT : ∀ t ∈ T, π t = 1) (γ : G)
    (h : ∀ V : Subgroup G, V.Normal → IsOpen (V : Set G) → (∃ a : ℕ, V.index = l ^ a) → T ⊆ V → γ ∈ V) :
    π γ = 1 := by
  by_contra hne
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := F) (U := {π γ}ᶜ)
    isOpen_compl_singleton (by simpa [eq_comm] using hne)
  have hN : (H.toOpenSubgroup.toSubgroup).Normal := H.isNormal'
  obtain ⟨a, ha⟩ := hF H.toOpenSubgroup.toSubgroup H.isOpen' hN
  have hmem := h (H.toOpenSubgroup.toSubgroup.comap π) (hN.comap π) (H.isOpen'.preimage hc)
    ⟨a, by rw [Subgroup.index_comap_of_surjective _ hs, ha]⟩
    (fun t ht => by
      show π t ∈ H.toOpenSubgroup.toSubgroup
      rw [hT t ht]; exact one_mem _)
  exact hH hmem rfl

theorem fre_of_freeSys_top {F : Type} [Group F] [TopologicalSpace F] (hF : ProP l F) {m : ℕ} {e : Fin m → (⊤ : Subgroup F)}
    (h : FreeSys l (⊤ : Subgroup F) m e) : Fre l (fun i : Fin m => (e i : F)) := by
  refine ⟨hF, fun P _ _ hP a => ?_⟩
  obtain ⟨t, ⟨ht1, ht2⟩, hu⟩ := h P hP a
  let j : F →* (⊤ : Subgroup F) := Subgroup.topEquiv.symm.toMonoidHom
  have hj : ∀ x : F, ((j x : (⊤ : Subgroup F)) : F) = x := fun _ => rfl
  refine ⟨t.comp j, ⟨?_, fun i => ?_⟩, fun t' ⟨h1, h2⟩ => ?_⟩
  · have hcj : Continuous j := by
      show Continuous fun x : F => (⟨x, Subgroup.mem_top x⟩ : (⊤ : Subgroup F))
      exact continuous_id.subtype_mk _
    exact ht1.comp_continuous hcj
  · show t (j (e i)) = a i
    have : j (e i : F) = e i := Subtype.ext rfl
    rw [this, ht2]
  · have e1 : t'.comp (⊤ : Subgroup F).subtype = t :=
      hu _ ⟨h1.comp_continuous continuous_subtype_val, fun i => h2 i⟩
    ext x
    show t' x = t (j x)
    rw [← e1]; rfl

theorem ge_fac {G F₀ F : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group F₀] [TopologicalSpace F₀]
    [T2Space F₀] [Group F] [TopologicalSpace F] (π₀ : G →* F₀) (π : G →* F) (h0 : Continuous π₀)
    (hs : Function.Surjective π₀) (hc : Continuous π) (hk : π₀.ker ≤ π.ker) :
    ∃ q : F₀ →* F, Continuous q ∧ ∀ g : G, q (π₀ g) = π g := by
  let q := π₀.liftOfSurjective hs ⟨π, hk⟩
  have hq : ∀ g : G, q (π₀ g) = π g := fun g =>
    MonoidHom.liftOfRightInverse_comp_apply π₀ _ (Function.rightInverse_surjInv hs) ⟨π, hk⟩ g
  refine ⟨q, ?_, hq⟩
  have hQ : Topology.IsQuotientMap π₀ := (h0.isClosedMap).isQuotientMap h0 hs
  rw [hQ.continuous_iff]
  have : (q ∘ π₀) = π := funext hq
  rw [this]; exact hc

end
end AbsoluteGrothendieck.GenusZeroProLGluing
