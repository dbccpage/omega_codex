import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)

theorem markSys_of_isProPPuncturedSphereGroup {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {n : ℕ} {x : Fin n → Q}
    (h : ProPGrothendieck.IsProPPuncturedSphereGroup p x) : MarkSys p (g := 0) Fin.elim0 Fin.elim0 x := by
  obtain ⟨h3, h1, h⟩ := h
  refine ⟨by omega, by omega, by simpa [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel] using h1, fun P _ _ hP a b ξ hr => ?_⟩
  have hr' : (List.ofFn ξ).prod = 1 := by simpa [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel] using hr
  obtain ⟨t, ht, hu⟩ := h P hP ξ hr'
  exact ⟨t, ⟨ht.1, fun i => i.elim0, fun i => i.elim0, congrFun ht.2⟩, fun s hs => hu s ⟨hs.1, funext hs.2.2.2⟩⟩

theorem exists_conj_map_of_ker_eq_range {Q E G : Type} [Group Q] [Group E] [Group G] {j : Q →* E} {π : E →* G} (h : π.ker = j.range) (e : E) :
    ∃ k : Q → Q, ∀ y, j (k y) = e * j y * e⁻¹ := by
  have : ∀ y, ∃ z, j z = e * j y * e⁻¹ := fun y => by
    have hy : j y ∈ π.ker := h ▸ ⟨y, rfl⟩
    have : e * j y * e⁻¹ ∈ π.ker := (MonoidHom.normal_ker π).conj_mem _ hy e
    rw [h] at this
    exact this
  choose k hk using this
  exact ⟨k, hk⟩

theorem existsMemberAllMovingTypes_of_curvesToAllDimensions (cu : CurvesToAllDimensions) (fn : ExistsMemberOverCurve) (ml0 : SurfaceActionLimitTower.PuncturedLineExamples) : ExistsMemberAllMovingTypes := by
  intro p hp r k d hh h0 hd H
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    refine ml0 p k hp.out hh (h0 rfl) ?_
    intro q _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ n x j π u h1 hn h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 e1 e2 s
    subst e1 e2
    refine cu q K Ω Q E F D 0 n Fin.elim0 Fin.elim0 x j π u h1 h2 (markSys_of_isProPPuncturedSphereGroup h3) h4 h5 h6 h7 h8 h9 h10 h11 (.inl ⟨rfl, hn, fun i hi => ?_⟩) d hd H
    obtain ⟨e, t, a, he, ha, hc⟩ := s i hi
    obtain ⟨κ, hκ⟩ := exists_conj_map_of_ker_eq_range h9 e
    exact ⟨κ, ⟨e, he, hκ⟩, t, a, ha, fun c => ⟨h6 ((hκ _).trans (hc c).1), (hc c).2⟩⟩
  · refine fn p r k hp.out hh hr ?_
    intro q _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g n a b x j π u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 e1 e2 e3 s
    subst e1 e2 e3
    exact cu q K Ω Q E F D g n a b x j π u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 s d hd H
end ProPGrothendieck.MarkedSurfaceGroups
