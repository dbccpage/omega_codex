import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.UniversalProperty
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.ProPCompletion.Main

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem dbl_core (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g m : ℕ) (α β : Fin g → F) (x : Fin (m + 1) → F)
    (hF : ProP p F) (hM : MarkSys p α β x) (G : ℕ) (hG : G = g + m + g) :
    ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : IsTopologicalGroup D) (_ : CompactSpace D)
      (_ : T2Space D) (_ : TotallyDisconnectedSpace D) (A B : Fin G → (⊤ : Subgroup D))
      (i i' : F →* D) (r : D →* F) (t : Fin (m + 1) → D) (c0 : Fin (m + 1)), Dbl p x A B i i' r t c0 ∧
      (m + 1 = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j)))) := by
  subst hG
  obtain ⟨D, _, _, _, _, _, _, A, B, hDp, hS⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.ProPCompletion₂.co_exS p (g + m + g) (by have := hM.2.1; omega)
  set vA : Fin (g + m + g) → D := fun j => (A j : D) with hvA
  set vB : Fin (g + m + g) → D := fun j => (B j : D) with hvB
  have hrel : (List.ofFn fun j => vA j * vB j * (vA j)⁻¹ * (vB j)⁻¹).prod = 1 := by
    have h := congrArg (⊤ : Subgroup D).subtype hS.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at h
    simpa [hvA, hvB, Function.comp_def] using h
  have hlim : ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
      [T2Space P] [TotallyDisconnectedSpace P], ProP p P → ∀ a b : Fin (g + m + g) → P,
      (List.ofFn fun j => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1 →
      ∃ t : D →* P, Continuous t ∧ (∀ j, t (vA j) = a j) ∧ ∀ j, t (vB j) = b j :=
    fun P _ _ _ _ _ _ hP a b h => dbl_surfLim p A B hS P hP a b h
  have huniq : ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
      [T2Space P] [TotallyDisconnectedSpace P], ProP p P → ∀ t₁ t₂ : D →* P, Continuous t₁ →
      Continuous t₂ → (∀ j, t₁ (vA j) = t₂ (vA j)) → (∀ j, t₁ (vB j) = t₂ (vB j)) → t₁ = t₂ :=
    fun P _ _ _ _ _ _ hP t₁ t₂ h₁ h₂ ha hb => dbl_surfUniq p A B hS P hP t₁ t₂ h₁ h₂ ha hb
  obtain ⟨i, hic, hiα, hiβ, hix⟩ := dbl_markLim p α β x hM D hDp _ _ _ (dbl_rel_i vA vB)
  obtain ⟨i', hi'c, hi'α, hi'β, hi'x⟩ := dbl_markLim p α β x hM D hDp _ _ _ (dbl_rel_i' vA vB hrel)
  obtain ⟨r, hrc, hri, hri', -⟩ := dbl_hExists p α β x vA vB i i' hM hiα hiβ hix hi'α hi'β hi'x
    hic hi'c F hF (hlim F hF) (MonoidHom.id F) (MonoidHom.id F) (fun _ => 1) continuous_id
    continuous_id rfl (fun c => by simp)
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    A, B, i, i', r, dbl_tt vA vB, Fin.last m,
    ⟨hDp, hS, hic, hi'c, hrc, hri, hri', dbl_tt_last vA vB, fun c => ?_, ?_, ?_⟩, ?_⟩
  · rw [hix, hi'x, dbl_xi']
    group
  · intro P _ _ _ _ _ _ hP u u' τ hu hu' hτ hc
    obtain ⟨h, hh, h1, h2, h3⟩ := dbl_hExists p α β x vA vB i i' hM hiα hiβ hix hi'α hi'β hi'x
      hic hi'c P hP (hlim P hP) u u' τ hu hu' hτ hc
    refine ⟨h, ⟨hh, h1, h2, h3⟩, fun h' hh' => ?_⟩
    exact dbl_hUniq α β x vA vB i i' hiα hiβ hix hi'α hi'β (huniq P hP) h' h hh'.1 hh
      (fun z => by rw [hh'.2.1, h1]) (fun z => by rw [hh'.2.2.1, h2])
      (fun c => by rw [hh'.2.2.2, h3])
  · intro l l' hl hl' h1 h2
    have hl0 : ∀ a b, l (a * b) = l a + l b := fun a b => hl.2 a (Subgroup.mem_top a) b (Subgroup.mem_top b)
    have hl0' : ∀ a b, l' (a * b) = l' a + l' b :=
      fun a b => hl'.2 a (Subgroup.mem_top a) b (Subgroup.mem_top b)
    have e := dbl_form vA vB l l' hl0 hl0'
      (fun k => ⟨by have := h1 (α k); rw [hiα] at this; exact this,
        by have := h1 (β k); rw [hiβ] at this; exact this⟩)
      (fun k => ⟨by have := h2 (β k); rw [hi'β] at this; exact this,
        by have := h2 (α k); rw [hi'α] at this; exact this⟩)
      (fun j => by have := h1 (x j.castSucc); rw [hix, dbl_xi_cs] at this; exact this)
    simp only [hix]
    exact e
  · intro hm1 l l' hl hl' hli'
    have e := intersection_form_eq_sum_left vA vB (by omega) l l'
      (fun k => ⟨by have := hli' (β k); rw [hi'β] at this; exact this,
        by have := hli' (α k); rw [hi'α] at this; exact this⟩)
    simp only [hiα, hiβ]
    exact e

theorem dbl_main : ExistsSurfaceDouble p := by
  intro F _ _ _ _ _ _ g n α β x hF hM
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
  exact dbl_core p F g m α β x hF hM _ (by omega)

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
