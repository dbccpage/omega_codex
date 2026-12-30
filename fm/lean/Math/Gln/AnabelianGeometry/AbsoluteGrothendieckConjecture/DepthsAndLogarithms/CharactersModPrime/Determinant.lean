import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.CharactersModPrime.CharacterExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.ProcyclicCriterion

namespace AbsoluteGrothendieck.ConfigurationProductFibres.K
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing AbsoluteGrothendieck.ConfigurationProductFibres
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_det_ne_zero_of_independent_characters {F : Type} [Group F] {G : Subgroup F} {l l' : F → ZMod p}
    (hind : ∀ s s' : ZMod p, (∀ x ∈ G, s * l x + s' * l' x = 0) → s = 0 ∧ s' = 0) :
    ∃ x ∈ G, ∃ y ∈ G, l x * l' y ≠ l y * l' x := by
  by_contra hc
  push Not at hc
  have h0 : ∃ x0 ∈ G, l x0 ≠ 0 ∨ l' x0 ≠ 0 := by
    by_contra h
    push Not at h
    have := hind 1 0 (fun x hx => by simp [(h x hx).1])
    exact one_ne_zero this.1
  obtain ⟨x0, hx0, hne⟩ := h0
  have := hind (l' x0) (-l x0) (fun x hx => by
    have := hc x hx x0 hx0
    linear_combination this)
  rcases hne with h | h
  · exact h (neg_eq_zero.mp this.2)
  · exact h this.1

theorem nonProcyclicIndependentCharacters_holds : NonProcyclicIndependentCharacters p := by
  intro F _ _ _ _ _ _ g a b N hP hS hN hnc
  have hTwo : hasTwoIndependentHomsZMod p N := by
    by_contra h
    exact hnc (AbsoluteGrothendieck.ProcyclicUniformWeights.ProcyclicCriterion.procyclicOfNoTwoHoms_holds p F hP N hN h)
  obtain ⟨l, l', hl, hl', hind⟩ := hTwo
  obtain ⟨U, hUo, hNU, hext⟩ := exists_open_subgroup_extend_characters p N (fun b : Bool => bif b then l else l')
    (fun b => by cases b <;> assumption)
  obtain ⟨m, hm, hme⟩ := hext true
  obtain ⟨m', hm', hme'⟩ := hext false
  simp only [cond_true, cond_false] at hme hme'
  obtain ⟨gu, au, bu, hSU⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP ⟨g, a, b, hS⟩ U hUo
  obtain ⟨M, hM, hMe⟩ := exists_padicHom_lift_of_homP p hSU hm
  obtain ⟨M', hM', hMe'⟩ := exists_padicHom_lift_of_homP p hSU hm'
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_det_ne_zero_of_independent_characters p hind
  refine ⟨U, M, M', x, y, hUo, hNU, hM, hM', hx, hy, fun h => hxy ?_⟩
  have := congrArg PadicInt.toZMod h
  rw [map_mul, map_mul, hMe x (hNU hx), hMe y (hNU hy), hMe' x (hNU hx), hMe' y (hNU hy),
    hme x hx, hme y hy, hme' x hx, hme' y hy] at this
  exact this

end
end AbsoluteGrothendieck.ConfigurationProductFibres.K
