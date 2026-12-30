import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.CocycleRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.SubfamilyReduction

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology Classical
theorem irreducibleLayersOfThisForm_of_lemmas (h2 : H2) (h3 : H3) (h4 : H4') (hO : NoOrthogonalSplitting) (h6 : MotivicMarkedExtensions.IrreducibleMotivesCurve.H6') (g7 : G7) (h7 : MotivicMarkedExtensions.IrreducibleMotivesCurve.G8') : MotivicMarkedExtensions.IrreducibleMotivesCurve.IrreducibleLayersOfThisForm := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ sf i0 c0 E _ _ _ _ κ cκ sm U₀ inn cr P le cP nP nd ns
  replace h2 := h2 p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  replace h3 := h3 p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  replace h4 := h4 p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  replace hO := hO p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  replace h6 := h6 p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  replace h7 := h7 p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  replace g7 := g7 p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  have ke := (deepGroupProperties_holds p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm U₀ inn cr U₀ le_rfl cr.1).2
  have rk : ∀ U : Subgroup Q, IsOpen (U : Set Q) → IsDomain (Br p U) ∧ HoldsOffThinSet fun ψ : Pt p U => Module.finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = 2 * (g - 1) * U.index + 1 := fun U o => by
    obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ sf i0 c0 U o
    exact ⟨(boundedRingNoetherianFactorial_holds p U (fv_holds₂ (ub_of_uv hQ u))).2.1.1, th_rk p2 hQ sf u⟩
  generalize κ.range = G at *
  obtain ⟨N, n1, n2⟩ := exists_characteristic_le_of_proPSurfaceGroup hQ sf ⊤
  obtain ⟨U₁, l1, Y, m, c1, pe, ym, tt⟩ := h3 _ inn (cr_inf₂ n2 cr)
  obtain ⟨U₂, l2, c2, a2⟩ := h4 U₁ inn c1 Y m pe ym tt
  replace pe := isPersistentOfRank_mul_relIndex pe l2
  replace ym : IsCommutatorFamily G U₂ Y := fun U l => ym U (l.trans l2)
  generalize m * U₂.relIndex U₁ = n at pe
  obtain rfl | z := hO U₂ inn c2 P le cP nP nd Y n pe ym (fun U l o => th_tt (a2 U l o).1) Y n pe a2 (.inl rfl)
  · obtain ⟨K, kl, d, ki, k⟩ := h2 U₂ inn c2 P le cP nP nd Y pe ym
    refine absurd ⟨K, kl, d, ki, fun s hs => ?_⟩ ns
    have m := kl (dr_le_self d hs)
    exact (mem_nn_iff.1 ((ke U₂ ((l2.trans l1).trans inf_le_right) c2).1 (mem_nn_iff.2 ⟨m, fun y => ⟨fun o => by simpa using c2.2 _ (cP _ (le (inv_mem m))) _ o, c2.2 _ (cP _ (le m)) y⟩, k s hs⟩))).2.2
  have e : n = 2 * (g - 1) * U₂.index := by
    obtain ⟨_, r⟩ := rk U₂ c2.1
    obtain ⟨ψ, -, -, e1, e2, e3⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain z (Th_and_of_isDomain r (pe.2 U₂ le_rfl c2.1)))
    rw [e1, e2, Subgroup.relIndex_self, mul_one] at e3
    omega
  have az : ∀ U ≤ U₂, IsOpen (U : Set Q) → A2 (p := p) (U := U) G U₂ ContinuousTwistedCocycles := fun U l o => by
    obtain ⟨_, r⟩ := rk U o
    obtain ⟨O, d, co, st⟩ := (pe.1.2 U l o).1.2
    refine ev_mono₃ (a2 U l o).1 fun N t => holdsOffThinSubset_mono (Th_and_of_isDomain t (Th_and_of_isDomain r (pe.2 U l o))) fun ψ _ c ⟨e1, e2, e3⟩ => ?_
    have := Module.finite_of_finrank_eq_succ e2
    rwa [Submodule.eq_of_le_of_finrank_eq (st O le_rfl d le_rfl co ψ c).2.1 (by rw [e2, e3, e, mul_assoc _ U₂.index, mul_comm U₂.index, Subgroup.relIndex_mul_index l])] at e1
  obtain ⟨U₃, l3, c3, fk, ph, id⟩ := h6 U₂ inn c2 P le cP nP nd az
  obtain ⟨W, w, e⟩ := h7_sub (p := p) U₃
  have a3 := th_a2 (az U₃ l3 c3.1) l3 c3.1
  obtain ⟨O, l4, c4, ir⟩ := h7 U₃ inn c3 W w e a3 (g7 U₃ inn c3 W w e a3 ph id)
  exact ⟨O, c4, MotivicMarkedExtensions.IrreducibleMotivesCurve.layer_trans fk l4, ir⟩
end ProPGrothendieck.VirtuallySolubleAction
