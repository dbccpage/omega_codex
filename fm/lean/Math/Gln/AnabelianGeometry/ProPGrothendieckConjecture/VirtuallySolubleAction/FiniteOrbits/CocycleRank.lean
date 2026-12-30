import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G : Subgroup (MulAut Q)} {U O W : Subgroup Q} {g : ℕ} {a b : Fin g → Q}
theorem th_ne (h : IsProPSurfaceGroup p a b) : HoldsOffThinSet fun ψ : Pt p Q => ψ ≠ 1 := by
  obtain ⟨l, cl, h1, -⟩ := FinitelyGeneratedFields.et_ex h (fun _ => 1) fun _ => 0
  let i : Fin g := ⟨0, by have := h.1; omega⟩
  have t : Filter.Tendsto ((p : ℤ_[p]) ^ ·) Filter.atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt))
  refine ⟨(fun ψ => ψ (a i)) - fun ψ => ψ 1, sub_mem (character_apply_mem_boundedFunctions _) (character_apply_mem_boundedFunctions _), ⟨(zC p).toMonoidHom.comp ((PadicInt.addChar_of_value_at_one _ t).toMonoidHom.comp l), trivial,
    ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp ((PadicInt.continuous_addChar_of_value_at_one t).comp (continuous_toAdd.comp cl)), ?_⟩, fun ψ _ _ n e => n (by simp [e])⟩
  simp [h1, hp.1.ne_zero]
theorem isPersistentOfRank_mul_relIndex {M : ∀ U : Subgroup Q, Fa p U} {m : ℕ} (h : IsPersistentOfRank G U M m) (l : O ≤ U) : IsPersistentOfRank G O M (m * O.relIndex U) :=
  ⟨⟨fun W w o k ⟨k', a, b⟩ => h.1.1 W (w.trans l) o k ⟨k', Subgroup.map_mono l a, b⟩, fun W w => h.1.2 W (w.trans l)⟩, fun W w o => by
    rw [mul_assoc, mul_comm (O.relIndex U), Subgroup.relIndex_mul_relIndex _ _ _ w l]; exact h.2 W (w.trans l) o⟩
theorem th_tt {M : Fa p W} (h : A2 G U M) : HoldsForSimpleQuotients G U M := ev_mono₃ h fun _ t => holdsOffThinSubset_mono t fun _ _ _ o S' => o S' _ le_rfl
variable [IsTopologicalGroup Q]
theorem th_a2 {M : Fa p O} (h : A2 G U M) (l : O ≤ U) (o : IsOpen (O : Set Q)) : A2 G O M := ev_mono₃ h fun N t => holdsOffThinSubset_mono t fun ψ _ _ r S' S s c => by
  obtain ⟨l₁, l₂, h1, h2, k⟩ := r S' S s c
  obtain ⟨m₁, g1, e1⟩ := exists_extension_of_additive_on_open o (fun y : O => l₁ y) (h1.1.comp continuous_subtype_val) fun s t => h1.2.2 _ (l s.2) _ (l t.2)
  obtain ⟨m₂, g2, e2⟩ := exists_extension_of_additive_on_open o (fun y : O => l₂ y) (h2.1.comp continuous_subtype_val) fun s t => h2.2.2 _ (l s.2) _ (l t.2)
  exact ⟨m₁, m₂, g1, g2, fun x y w => k x y (by rwa [show (x • l₁ + y • l₂) ∘ ((↑) : O → Q) = (x • m₁ + y • m₂) ∘ (↑) from funext fun z => by simp [e1, e2]])⟩
variable [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem exists_characteristic_le_of_proPSurfaceGroup (hQ : ProP p Q) (h : IsProPSurfaceGroup p a b) (O : OpenSubgroup Q) : ∃ N ≤ O.toSubgroup, IsOpenCharacteristicSubgroup N := by
  have := Subgroup.finiteIndex_of_finite_quotient (H := O.toSubgroup)
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ O.isClosed)
  have := QuotientGroup.discreteTopology o
  let H := {t : Q →* Q ⧸ O.toSubgroup.normalCore // IsLocallyConstant t}
  have : Finite H := Finite.of_injective (fun t : H => t.1 ∘ Sum.elim a b) fun t t' e => Subtype.ext (MonoidHom.ext
    (SurfaceGroupOuterActions.M.mk_dense hQ h (t.1.eqLocus t'.1) (isClosed_eq t.2.continuous t'.2.continuous) (congrFun e)))
  exact ⟨⨅ t : H, t.1.ker, fun u m => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff u).1
    (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩)),
    by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => q.2 {1}, fun κ c u m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp κ.toMonoidHom, t.2.comp_continuous c⟩⟩
variable [T2Space Q]
theorem th_rk (p2 : p ≠ 2) (hQ : ProP p Q) (sf : IsProPSurfaceGroup p a b) {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x χ) :
    HoldsOffThinSet fun ψ : Pt p O => Module.finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = 2 * (g - 1) * O.index + 1 := holdsOffThinSubset_mono (th_ne u.2.1) fun ψ _ c n => by
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := p2, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out hQ, sf := sf }
  have e : h = O.index * (g - 1) + 1 := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).2 h (fun i => x i) ⟨u.1, x, fun _ => rfl, u.2.1⟩).1
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u)
  have e' : (E ψ).toMonoidHom.comp χ = ψ := MonoidHom.ext (k ψ c).2
  have r := (cocycles_eq_g3Z_and_finrank p2 hQ u (k ψ c).1 (by rwa [e'])).2
  rw [e'] at r
  rw [r, mul_assoc, mul_comm (g - 1)]
  omega
end
theorem th_of (h2 : H2) (h3 : H3) (h4 : H4') (hO : NoOrthogonalSplitting) (h6 : H6) (h7 : H7) : IrreducibleLayersOfNotSoluble := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ sf i0 c0 E _ _ _ _ κ cκ sm U₀ inn cr P le cP nP nd ns V
  replace h2 := h2 p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  replace h3 := h3 p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  replace h4 := h4 p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  replace hO := hO p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  replace h6 := h6 p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  replace h7 := h7 p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm
  have ke := (deepGroupProperties_holds p Q g a b G₀ p2 hQ sf i0 c0 E κ cκ sm U₀ inn cr U₀ le_rfl cr.1).2
  have rk : ∀ U : Subgroup Q, IsOpen (U : Set Q) → IsDomain (Br p U) ∧ HoldsOffThinSet fun ψ : Pt p U => Module.finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = 2 * (g - 1) * U.index + 1 := fun U o => by
    obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ sf i0 c0 U o
    exact ⟨(boundedRingNoetherianFactorial_holds p U (fv_holds₂ (ub_of_uv hQ u))).2.1.1, th_rk p2 hQ sf u⟩
  generalize κ.range = G at *
  obtain ⟨N, n1, n2⟩ := exists_characteristic_le_of_proPSurfaceGroup hQ sf V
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
  obtain ⟨U₃, l3, c3, ph, id⟩ := h6 U₂ inn c2 P le cP nP nd az
  obtain ⟨O, l4, c4, ir⟩ := h7 U₃ inn c3 (th_a2 (az U₃ l3 c3.1) l3 c3.1) ph id
  exact ⟨⟨O, c4.1⟩, (((l4.trans l3).trans l2).trans l1).trans (inf_le_left.trans n1), c4.2, ir⟩
end ProPGrothendieck.VirtuallySolubleAction
