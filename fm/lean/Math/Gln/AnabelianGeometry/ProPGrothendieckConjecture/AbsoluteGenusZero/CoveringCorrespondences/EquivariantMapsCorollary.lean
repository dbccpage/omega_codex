import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function Polynomial

theorem s2_of (s1 : ProPGrothendieck.AbsoluteGenusZero.N.S1) : ProPGrothendieck.AbsoluteGenusZero.N.S2 := by
  intro p _ G E M _ _ _ _ _ C g L S d m N so W hW
  classical
  obtain ⟨-, -, hD, ⟨hb, j, hj, hli⟩, hz, hs, -⟩ := s1 p G E M C g L S d m N so _ rfl
  set D := Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E)) with hDdef
  haveI := so.ac.1
  have hSI := so.dk.1
  let ρ : (M →ₗ[ℚ_[p]] E) →ₗ[ℚ_[p]] (W →ₗ[ℚ_[p]] E) := LinearMap.lcomp ℚ_[p] E W.subtype
  have hρ : ∀ x, ρ x = x ∘ₗ W.subtype := fun _ => rfl
  have hDk : ∀ (a : End ℚ_[p] E) (b : End ℚ_[p] M), (∀ x ∈ L, a ∘ₗ x ∘ₗ b ∈ L) → ∀ x ∈ D, a ∘ₗ x ∘ₗ b ∈ D := by
    intro a b h x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (h x hx)
    | zero => simp
    | add x y _ _ hx hy => rw [LinearMap.add_comp, LinearMap.comp_add]; exact D.add_mem hx hy
    | smul c x _ hx => rw [LinearMap.smul_comp, LinearMap.comp_smul]; exact D.smul_mem c hx
  have hk : C.IsStableMapSet g S (D ⊓ ρ.ker : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] E)) := by
    rintro x ⟨hx, hx0⟩
    have hx1 : ∀ w ∈ W, x w = 0 := fun w hw => LinearMap.congr_fun (show ρ x = 0 from hx0) ⟨w, hw⟩
    refine ⟨fun i => ⟨?_, ?_⟩, fun σ hσ => ⟨?_, ?_⟩⟩
    · exact hDk (C.q i) LinearMap.id (fun y hy => (so.la.2.2 y hy).1 i) x hx
    · show ρ _ = 0
      ext w
      simp [hρ, hx1 w.1 w.2]
    · exact hDk _ _ (fun y hy => (so.la.2.2 y hy).2 σ (hSI hσ)) x hx
    · show ρ _ = 0
      ext w
      simp [hρ, hx1 _ (hW σ (Or.inr (hSI hσ)) w.1 w.2)]
  rcases hs _ inf_le_left hk with h | h
  · right
    have hjD : ∀ i, j i ∈ D := fun i => by
      have := hj i
      rw [← hD] at this
      exact this
    have hli' : LinearIndependent ℚ_[p] (ρ ∘ j) := by
      refine hli.map (Disjoint.mono_left ?_ (disjoint_iff.2 h))
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hjD i
    let g' : G → End ℚ_[p] W := fun σ =>
      if hσ : σ ∈ C.H then (g σ).restrict (fun x hx => hW σ (Or.inl hσ) x hx) else 0
    have hle := C.rb W g' _ (ρ ∘ j) (fun σ hσ => ⟨?_, fun i => ?_⟩) hli'
    · apply Submodule.eq_top_of_finrank_eq
      have := W.finrank_le
      omega
    · have hi : Injective (g' σ) := by
        intro a b hab
        simp only [g', dif_pos hσ] at hab
        exact Subtype.ext ((hb σ hσ).1 (congrArg Subtype.val hab))
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    · ext w
      simp only [g', dif_pos hσ]
      exact LinearMap.congr_fun (hj i σ hσ) w.1
  · left
    rw [eq_bot_iff]
    intro w hw
    refine hz w fun x hx => ?_
    have hx' : x ∈ D ⊓ ρ.ker := by rw [h]; exact Submodule.subset_span hx
    exact LinearMap.congr_fun (show ρ x = 0 from hx'.2) ⟨w, hw⟩
end ProPGrothendieck.AbsoluteGenusZero.N
