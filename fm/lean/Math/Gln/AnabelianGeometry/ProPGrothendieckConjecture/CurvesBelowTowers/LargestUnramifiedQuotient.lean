import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.UnramifiedSurfaceGroups

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ClosedSurfaceTowers AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
variable {p : ℕ} [Fact p.Prime]
theorem genus_le_of_surjective_surfaceGroup {E F : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {g g' : ℕ} {α β : Fin g → F} {α' β' : Fin g' → E} (h : CurveSurfaceGroup.Pre p α β (nil F))
    (h' : CurveSurfaceGroup.Pre p α' β' (nil E)) (q : E →* F) (hq : Continuous q) (hs : Function.Surjective q) : g ≤ g' := by
  obtain ⟨u, hu, -⟩ := exists_injective_surfaceRelationSolutions h h' q hq hs _ as_zmodp
  have h1 := Nat.card_le_card_of_injective u hu
  rw [card_surfaceRelationSolutions, card_surfaceRelationSolutions, ← pow_add, ← pow_add, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at h1
  omega
omit [Fact p.Prime] in
theorem presentation_of_isProPSurfaceGroup {F : Type} [Group F] [TopologicalSpace F] {g : ℕ} {a b : Fin g → F} (h : IsProPSurfaceGroup p a b) : CurveSurfaceGroup.Pre p a b (nil F) := by
  refine ⟨by rw [rel_nil_eq_prod_commutators]; exact h.2.1, fun P _ _ hP α β ξ hr => ?_⟩
  rw [rel_nil_eq_prod_commutators] at hr
  obtain ⟨t, ⟨h0, ha, hb⟩, hu⟩ := h.2.2 P hP α β hr
  exact ⟨t, ⟨h0, congrFun ha, congrFun hb, fun c => c.elim0⟩, fun t1 ⟨k0, ka, kb, _⟩ => hu t1 ⟨k0, funext ka, funext kb⟩⟩
theorem genus_eq_iff_ker_le_unramifiedKernel {k M Ω F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω] [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    (hι : Nonempty (k →+* PadicAlgCl p)) {n g : ℕ} (hn : IsFunctionFieldOfGenus k M n) {a b : Fin g → F} (hS : CurveSurfaceGroup.Pre p a b (nil F))
    (π : (Ω ≃ₐ[M] Ω) →* F) (hc : Continuous π) (hs : Function.Surjective π)
    (hin : ∀ γ, FixesMaxProPUnramifiedExtension p (∅ : Finset (Place k M)) γ → π γ = 1) :
    g = n ↔ ∀ γ, π γ = 1 → FixesMaxProPUnramifiedExtension p (∅ : Finset (Place k M)) γ := by
  obtain ⟨_, _, _, rfl⟩ := hn
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨-, ⟨E, _, _, _, _, _, _, π0, hπ⟩, -⟩ := curveGroupExists_holds p k M Ω ∅
  obtain ⟨α, β, x, h'⟩ := pk p k M Ω E π0 ∅ hι hπ
  change Fin 0 → E at x
  obtain rfl : x = nil E := Subsingleton.elim _ _
  replace h' : CurveSurfaceGroup.Pre p α β (nil E) := h'
  obtain ⟨q, hq, hqπ⟩ := as_lift π0 π hπ.1 hπ.2.1 hc fun γ h => hin γ ((hπ.2.2 γ).1 h)
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨δ, rfl⟩ := hs y
    exact ⟨π0 δ, hqπ δ⟩
  refine ⟨fun hg γ hγ N hN hO he hI => ?_, fun hk => le_antisymm (genus_le_of_surjective_surfaceGroup hS h' q hq hqs) ?_⟩
  · subst hg
    have : Finite ((Ω ≃ₐ[M] Ω) ⧸ N) := N.quotient_finite_of_isOpen hO
    have : DiscreteTopology ((Ω ≃ₐ[M] Ω) ⧸ N) := QuotientGroup.discreteTopology hO
    have hP : IsPGroup p ((Ω ≃ₐ[M] Ω) ⧸ N) := by
      obtain ⟨e, he⟩ := he
      exact IsPGroup.of_card (n := e) he
    obtain ⟨t0, ht0, ht0π⟩ := as_lift π0 (QuotientGroup.mk' N) hπ.1 hπ.2.1 QuotientGroup.continuous_mk fun δ h =>
      (QuotientGroup.eq_one_iff δ).2 ((hπ.2.2 δ).1 h N hN hO he hI)
    obtain ⟨u, hu, hut⟩ := exists_injective_surfaceRelationSolutions hS h' q hq hqs _ hP
    obtain ⟨r, hr⟩ := Finite.injective_iff_surjective.1 hu ⟨(fun i => t0 (α i), fun i => t0 (β i)), by
      have := as_rel_map t0 α β (nil E)
      rw [h'.1, map_one, rel_nil_eq_prod_commutators] at this
      rw [rel_nil_eq_prod_commutators]
      exact this.symm⟩
    obtain ⟨t, k0, ka, kb⟩ := hut r
    rw [hr] at ka kb
    have e := locallyConstant_hom_ext_of_generators h' hP (t.comp q) t0 (k0.comp_continuous hq) ((IsLocallyConstant.iff_continuous _).2 ht0) ka kb
      (fun c => c.elim0)
    have h1 := ht0π γ
    rw [← e, MonoidHom.comp_apply, hqπ, hγ, map_one] at h1
    exact (QuotientGroup.eq_one_iff γ).1 h1.symm
  · obtain ⟨r, hr, hrπ⟩ := as_lift π π0 hc hs hπ.1 fun γ h => (hπ.2.2 γ).2 (hk γ h)
    refine genus_le_of_surjective_surfaceGroup h' hS r hr fun y => ?_
    obtain ⟨δ, rfl⟩ := hπ.2.1 y
    exact ⟨π δ, hrπ δ⟩

theorem genusOverAlgebraicClosure_of_groupComparison (hBRG : CurvesBelowTowersStatements.CurveTowerComparison) (hREP : CurvesBelowTowersStatements.QuotientHasTower) : GenusOverAlgebraicClosure := by
  intro p _ K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h _ hC hS hQ _ _ hι T e hT
  obtain ⟨⟨n, hn⟩, hA, -, -, ψ, S, hψ, -, -, hS0, hN⟩ := hBRG p K Ω L ∅ ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, Set.finite_empty⟩
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => (hS0 V).1 hV
  obtain ⟨hf, hu⟩ := (hREP p K Ω L C hC Q h hQ).2 T e hT
  have hg : ∀ m, IsFunctionFieldOfGenus (algebraicClosure K Ω) (fx (algebraicClosure K Ω) T.af ⊤) m ↔ m = n := by
    let φ := ((IntermediateField.equivMap (fx (algebraicClosure K Ω) T.af ⊤) e).trans (IntermediateField.equivOfEq hf)).symm
    exact (genusBasicProperties_holds _ _ _ n hn).1 (RingEquiv.refl _) φ.toRingEquiv φ.commutes
  have key : MaxProPUnramifiedKernel L ∅ p ≤ h.ker → (g = n ↔ h.ker ≤ MaxProPUnramifiedKernel L ∅ p) := fun hle => by
    rw [genus_eq_iff_ker_le_unramifiedKernel hι hn (presentation_of_isProPSurfaceGroup hS) (h.comp ψ.toMonoidHom) (hQ.1.comp hψ) (hQ.2.1.comp ψ.surjective)
      fun γ hγ => hle ((hN γ).2 hγ)]
    refine ⟨fun H s hs => ?_, fun H γ hγ => (hN γ).1 (H hγ)⟩
    obtain ⟨γ, rfl⟩ := ψ.surjective s
    exact (hN γ).2 (H γ hs)
  exact ⟨fun H => le_antisymm ((key (hu.1 H.2)).1 ((hg g).1 H.1)) (hu.1 H.2),
    fun H => ⟨(hg g).2 ((key H.ge).2 H.le), hu.2 H.ge⟩⟩
end ProPGrothendieck
