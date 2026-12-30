import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.RankValue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.Conclusion

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
open scoped Classical
theorem t0_j : T0J := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 K
  have ke := fun U l o => (deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U l o).2
  have uv := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5
  obtain ⟨O₀, -, c₀⟩ := exists_characteristic_le_of_proPSurfaceGroup h2 h3 ⊤
  generalize κ.range = G at *
  have ba : ∀ W : Subgroup Q, IsOpen (W : Set Q) → ∃ (n : ℕ) (l : Fin n → Q → ℤ_[p]), isDirectionBasis W l := fun W o => let ⟨_, _, _, u⟩ := uv W o; exists_finite_spanning_padic_homs h2 u
  have : ∀ U : Subgroup Q, ∃ (r : K →* MulAut U) (ω : Pt p U), U ≤ U₀ → IsOpen (U : Set Q) → K ≤ HomologyTrivialStabilizer p G U → rs K U = Set.range (t0n r) ∧ isPointPreservingMonoid p (Set.range (t0n r)) ∧ (∀ k y, (r k y).1 = k.1 y) ∧ IsGenericPointOf Set.univ ω := fun U => by
    by_cases H : U ≤ U₀ ∧ IsOpen (U : Set Q) ∧ K ≤ HomologyTrivialStabilizer p G U
    · obtain ⟨N, l, c⟩ := exists_characteristic_le_of_proPSurfaceGroup h2 h3 ⟨U, H.2.1⟩
      obtain ⟨r, e, k⟩ := (ke U H.1 H.2.1 N l c).2.2 K H.2.2
      obtain ⟨_, _, _, u⟩ := uv U H.2.1
      obtain ⟨ω, o⟩ := exists_general_point_univ (fv_holds₂ (ub_of_uv h2 u))
      refine ⟨r, ω, fun _ _ _ => ⟨e.trans (t0_rn r).symm, ?_, fun y => (k y).2.1, o⟩⟩
      rw [t0_rn]
      exact ⟨⟨1, by simp⟩, by rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩; exact ⟨k * k', by simp⟩, by rintro _ ⟨y, rfl⟩; exact ⟨r y, rfl, (k y).1, (k y).2.2⟩⟩
    · exact ⟨1, 1, fun a b c => (H ⟨a, b, c⟩).elim⟩
  choose r ω k using this
  refine ⟨fun W U => classRank (r U) (ω U) W, fun U l o n => ?_⟩
  obtain ⟨e, hr, c, gp⟩ := k U l o n
  obtain ⟨_, _, _, u⟩ := uv U o
  obtain ⟨_, _, hU⟩ := ba U o
  rw [e]
  refine ⟨fun _ _ => t0_mc h1 h2 u hr gp hU rfl, fun W w => ?_⟩
  have oW := Subgroup.isOpen_mono w o
  obtain ⟨_, _, hW⟩ := ba W oW
  refine ⟨fun W' w' => ?_, stepClass_imp_stepClass_offThinSet h1 h2 u hr gp w hW hU, fun O h n' => ?_⟩
  · have := ((h3_fd (fv_holds₂ (ub_of_uv h2 u))).choose_spec (ω U)).1
    have z := isStableSubmodule_coboundaries_cocycles hr gp.2.1
    obtain ⟨_, _, ρ, I, q⟩ := t0_y z.1 z.2.1 z.2.2
    exact (t0_v I q _).le.trans ((dimOfCharacterType_le_and_eq_case (fun _ => rfl) fun _ => .imp fun _ => .imp fun _ s => ⟨s.1, h3_r2 w w' oW s.2.1, s.2.2⟩).1.trans (t0_v I q _).ge)
  · obtain ⟨e', hr', c', gp'⟩ := k O (h.2.1.trans l) h.1 n'
    obtain ⟨_, _, _, u'⟩ := uv O h.1
    have m1 := t0_m1 h1 h2 u' u hr' hr h gp w hW fun y z => Subtype.ext ((c y _).trans (c' y z).symm)
    have m2 := t0_m2 h1 h2 u' u hr' h gp w hW gp' e'
    exact ⟨m1.trans m2.1, fun q => m2.2 (q.trans m1)⟩
theorem t0_of (_ : BoundedFunctionRingProperties) (_ : SpansStabiliseUniformly) (c0 : C0) (ie : RanksWithAlgebraicConstants) : T0 := t0_fn (pureChains_of_ranksWithAlgebraicConstants c0 ie) t0_j
end ProPGrothendieck.VirtuallySolubleAction
