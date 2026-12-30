import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.Generation

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
open scoped Pointwise
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem on_char {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
    [T2Space Φ] [TotallyDisconnectedSpace Φ] (hP : ProP p Φ) (B W : Subgroup Φ)
    (hW : IsOpen (W : Set Φ)) : B ≤ W ∨ ∃ f ∈ on_V p ⊥ B, f ≠ 0 ∧ ∀ z ∈ W, f z = 0 := by
  classical
  refine AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (p := p) Φ hP
    (fun U => B ≤ U ∨ ∃ f ∈ on_V p ⊥ B, f ≠ 0 ∧ ∀ z ∈ U, f z = 0) (Or.inl le_top) ?_ W hW
  rintro U U' _ hU ⟨hle, ch, hlc, -, hker⟩
  rcases hU with hBU | ⟨f, hf, hf0, hfU⟩
  · by_cases hB : B ≤ U'
    · exact Or.inl hB
    right
    let f : Φ → ZMod p := fun z => if h : z ∈ B then (ch ⟨z, hBU h⟩).toAdd else 0
    have hf : ∀ (z : Φ) (h : z ∈ B), f z = (ch ⟨z, hBU h⟩).toAdd := fun z h => dif_pos h
    have hU' : ∀ z ∈ U', f z = 0 := by
      intro z hz
      by_cases h : z ∈ B
      · rw [hf z h, (hker ⟨z, hBU h⟩).1 hz]
        rfl
      · exact dif_neg h
    refine ⟨f, ⟨fun a ha b hb => ?_, fun r hr => hU' r (bot_le (a := U') hr), ?_,
      fun z hz => dif_neg hz⟩, fun h0 => hB fun z hz => (hker ⟨z, hBU hz⟩).2 ?_, hU'⟩
    · rw [hf a ha, hf b hb, hf _ (B.mul_mem ha hb), ← toAdd_mul, ← map_mul]
      rfl
    · have e : (fun z : B => f z) = fun z : B => (ch ⟨z, hBU z.2⟩).toAdd := funext fun z => hf z z.2
      rw [e]
      exact (hlc.comp_continuous (continuous_subtype_val.subtype_mk fun z : B => hBU z.2)).comp
        Multiplicative.toAdd
    · have h := hf z hz
      rw [h0] at h
      exact toAdd_eq_zero.1 h.symm
  · exact Or.inr ⟨f, hf, hf0, fun z hz => hfU z (hle hz)⟩

theorem frattini_argument_of_characters {Φ Φ' : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
    [T2Space Φ] [TotallyDisconnectedSpace Φ] [Group Φ'] [TopologicalSpace Φ'] [CompactSpace Φ']
    (hP : ProP p Φ) (R B : Subgroup Φ) (hR : R.Normal) (hRc : IsClosed (R : Set Φ))
    (θ : Φ' →* Φ) (hθ : Continuous θ)
    (hk : ∀ f ∈ on_V p R B, (∀ z, f (θ z) = 0) → f = 0) : ∀ y ∈ B, ∃ z, y * (θ z)⁻¹ ∈ R := by
  intro y hy
  have hset : ((R ⊔ θ.range : Subgroup Φ) : Set Φ) = (R : Set Φ) * (θ.range : Set Φ) :=
    Subgroup.normal_mul R θ.range
  have hcl : IsClosed ((R ⊔ θ.range : Subgroup Φ) : Set Φ) := by
    rw [hset]
    exact (hRc.isCompact.mul (isCompact_range hθ)).isClosed
  have hm : y ∈ R ⊔ θ.range := by
    by_contra hn
    obtain ⟨W, hWo, hHW, hyW⟩ := on_sep _ hcl hn
    rcases on_char p hP B W hWo with h | ⟨f, hf, hf0, hfW⟩
    · exact hyW (h hy)
    · exact hf0 (hk f ⟨hf.1, fun r hr => hfW r (hHW (Subgroup.mem_sup_left hr)), hf.2.2⟩
        fun z => hfW _ (hHW (Subgroup.mem_sup_right ⟨z, rfl⟩)))
  have hm' : y ∈ ((R ⊔ θ.range : Subgroup Φ) : Set Φ) := hm
  rw [hset] at hm'
  obtain ⟨r, hr, _, ⟨z, rfl⟩, e⟩ := hm'
  refine ⟨z, ?_⟩
  rw [← e]
  simpa using hr

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
