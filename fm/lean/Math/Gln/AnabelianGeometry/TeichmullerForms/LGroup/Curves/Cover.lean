import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Continuity

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
open Function SurfaceGroup

variable {A Δ ι : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group Δ] [TopologicalSpace Δ]
  [IsTopologicalGroup Δ] [CompactSpace Δ] [TotallyDisconnectedSpace Δ] {s : ℕ}

theorem innerAut_image_mem_cuspGroups {g n : ℕ} {T} (h : T ∈ cuspGroups g n) (u : ProSurface g n) :
    inn u '' T ∈ cuspGroups g n := by
  obtain ⟨i, γ, rfl⟩ := h
  exact ⟨i, u * γ, by rw [Set.image_image, map_mul]; rfl⟩

theorem exists_marking_of_galois (hs : 3 ≤ s) (hΔ : ∃ x y : Δ, x * y ≠ y * x) (ν : A →* ProSurface 0 s)
    (hν : Continuous ν) (hopen : IsOpen (Set.range ν)) (f : A →* Δ) (hf : Continuous f) (onto : Surjective f)
    (hνf : ∀ x, ν x = 1 → f x = 1) (I : ι → Set A)
    (above : ∀ T ∈ cuspGroups 0 s, ∃ V, T ∩ Set.range ν = ν '' I V)
    (below : ∀ V, ∀ x ∈ I V, ν x ≠ 1 → ∃ T ∈ cuspGroups 0 s, T ∩ Set.range ν = ν '' I V)
    (hker : ∀ N : Subgroup A, IsClosed (N : Set A) → (∀ V, f '' I V ⊆ {1} → I V ⊆ N) → f.ker ≤ N) :
    ∃ (g n : ℕ) (e : ProSurface g n ≃ₜ* Δ), 2 < 2 * g + n ∧
      Set.image e '' cuspGroups g n = (f '' I ·) '' {V | ¬ f '' I V ⊆ {1}} ∧
      ∀ (ψ : MulAut A) (β : Aut (ProSurface 0 s)) (α : Aut (ProSurface g n)) φ, Extends β φ →
        (∀ x, β (ν x) = ν (ψ x)) → (∀ x, e (α (e.symm (f x))) = f (ψ x)) → Extends α φ := by
  have hr : Continuous ν.rangeRestrict := hν.subtype_mk _
  obtain ⟨q, hq⟩ := exists_factor _ hr ν.rangeRestrict_surjective f hf fun x h => hνf x congr($h.1)
  have image {T V} (h : T ∩ Set.range ν = ν '' I V) : q '' {u | u.1 ∈ T} = f '' I V := by
    have : {u : ν.range | u.1 ∈ T} = ν.rangeRestrict '' I V := Set.ext fun u =>
      ⟨fun hu => let ⟨x, hx, e⟩ := h.le ⟨hu, u.2⟩; ⟨x, hx, Subtype.ext e⟩,
        fun ⟨x, hx, e⟩ => (h.ge ⟨x, hx, congr($e.1)⟩).1⟩
    simp only [this, Set.image_image, hq]
  let J := {T ∈ cuspGroups 0 s | q '' {u | u.1 ∈ T} ⊆ {1}}
  have conj : ∀ T ∈ J, ∀ u ∈ ν.range, inn u '' T ∈ J := fun T hT u hu => by
    refine ⟨innerAut_image_mem_cuspGroups hT.1 u, ?_⟩
    rintro _ ⟨v, ⟨x, hx, e⟩, rfl⟩
    simpa [mul_assoc, inv_mul_eq_one] using hT.2 ⟨⟨u, hu⟩⁻¹ * v * ⟨u, hu⟩, by simpa [← e, mul_assoc] using hx, rfl⟩
  have ker : q.ker = (Subgroup.closure {u : ν.range | ∃ T ∈ J, u.1 ∈ T}).topologicalClosure := by
    refine le_antisymm (ν.rangeRestrict_surjective.forall.2 fun x hx => ?_)
      (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun u ⟨T, hT, hu⟩ => hT.2 ⟨u, hu, rfl⟩)
        (isClosed_singleton.preimage q.continuous))
    refine hker (.comap ν.rangeRestrict (.topologicalClosure _)) (isClosed_closure.preimage hr)
      (fun V hV y hy => ?_) ((hq x).symm.trans hx)
    by_cases h : ν y = 1
    · exact Subgroup.ker_le_comap _ _ (Subtype.ext h)
    obtain ⟨T, hT, e⟩ := below V y hy h
    exact Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨T, ⟨hT, (image e).trans_subset hV⟩, (e.ge ⟨y, hy, rfl⟩).1⟩)
  obtain ⟨g, n, e, hyp, cusps, H⟩ := exists_marking_of_cover hs ν.range hopen hΔ q
    (onto.forall.2 fun x => ⟨_, hq x⟩) J (Set.sep_subset ..) conj ker
  refine ⟨g, n, e.symm, hyp, ?_, fun ψ β α φ h hβ hα => H β α φ h (fun y => ?_) ?_⟩
  · simp only [cusps, Set.image_image, ContinuousMulEquiv.symm_apply_apply]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨T, ⟨hT, hJ⟩, rfl⟩
      obtain ⟨V, hV⟩ := above T hT
      exact ⟨V, fun h => hJ ⟨hT, (image hV).trans_subset h⟩, (image hV).symm⟩
    · rintro _ ⟨V, hV, rfl⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := Set.not_subset.1 hV
      obtain ⟨T, hT, h⟩ := below V x hx (mt (hνf x) h)
      exact ⟨T, ⟨hT, fun hJ => hV ((image h).symm.trans_subset hJ.2)⟩, image h⟩
  · exact ψ.surjective.exists.trans (by simp [← hβ])
  · refine ν.rangeRestrict_surjective.forall.2 fun x v hv => ?_
    obtain rfl : ν.rangeRestrict (ψ x) = v := Subtype.ext ((hβ x).symm.trans hv)
    simp [hq, ← hα]

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
