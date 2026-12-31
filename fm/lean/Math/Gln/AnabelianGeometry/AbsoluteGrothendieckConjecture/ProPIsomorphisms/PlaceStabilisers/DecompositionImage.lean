import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.GroupAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.ProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.UnramifiedRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_cyc_conj_iff₄ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (x t y : F) :
    y ∈ Cyc (t * x * t⁻¹) ↔ t⁻¹ * y * t ∈ Cyc x := by
  constructor
  · intro h
    simpa [mul_assoc] using GM.cyc_conj_mem t⁻¹ h
  · intro h
    simpa [mul_assoc] using GM.cyc_conj_mem t h

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {π : (Ω ≃ₐ[M] Ω) →* F} {ε : ℕ → k} {V : Place k M}

theorem mem_cyc_iff_exists_inertia (hP : Pow_Cut p) (hc : Continuous π) (hF : ProP p F) (hε : Eps p ε) {O : ValuationSubring Ω}
    {γ : Ω ≃ₐ[M] Ω} (hγ : NuO p ε V O γ) (y : F) : y ∈ Cyc (π γ) ↔ ∃ δ : Ω ≃ₐ[M] Ω, Ine V O δ ∧ π δ = y := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsGalois M Ω := inferInstance
  have hp : p.Prime := Fact.out
  constructor
  · intro hy
    have h1 : IsClosed ((valuationRingStabiliser O : Subgroup (Ω ≃ₐ[M] Ω)) : Set (Ω ≃ₐ[M] Ω)) := by
      have : ((valuationRingStabiliser O : Subgroup (Ω ≃ₐ[M] Ω)) : Set (Ω ≃ₐ[M] Ω)) =
          ⋂ z : Ω, {σ : Ω ≃ₐ[M] Ω | ¬ (z ∈ O ↔ σ z ∈ O)}ᶜ := by
        ext σ
        simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq, not_not]
        rfl
      rw [this]
      exact isClosed_iInter fun z => (open_eval (F := M) z fun w => ¬ (z ∈ O ↔ w ∈ O)).isClosed_compl
    have h2 : Cyc (π γ) ≤ (valuationRingStabiliser O).map π :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨γ, hγ.1.2, rfl⟩) (hc.isClosedMap _ h1)
    obtain ⟨δ, h3, h4⟩ := h2 hy
    exact ⟨δ, ⟨hγ.1.1, h3⟩, h4⟩
  · rintro ⟨δ, hδ, rfl⟩
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed M
    refine mem_closure_iff.2 fun W hW hyW => ?_
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (hW.preimage (continuous_const.mul continuous_id : Continuous fun v : F => π δ * v)) (by simpa using hyW)
    have hn : N.toSubgroup.Normal := N.isNormal'
    obtain ⟨e, he⟩ := hF N.toSubgroup N.isOpen' hn
    have hq : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : Finite (F ⧸ N.toSubgroup) := Nat.finite_of_card_ne_zero (by
      rw [← Subgroup.index_eq_card, he]; exact hq.ne)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) (Nat.pos_of_ne_zero hq.ne)
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_pow hq.ne] at hr
      exact ht.1 ((algebraMap M Ω).injective (by rw [← hr, map_zero]))
    have hpr : IsPrimitiveRoot (algebraMap M Ω (algebraMap k M (ε e))) (p ^ e) :=
      ((hε e).1.map_of_injective (algebraMap k M).injective).map_of_injective (algebraMap M Ω).injective
    obtain ⟨m, -, hm⟩ := hpr.eq_pow_of_pow_eq_one (ξ := δ r / r) (by
      rw [div_pow, ← map_pow, hr, δ.commutes, div_self]
      rw [← hr]
      exact pow_ne_zero _ hr0)
    have h5 := (hP k M Ω ε V hε).2.2 O γ δ t e m r (F ⧸ N.toSubgroup) ((QuotientGroup.mk' N.toSubgroup).comp π)
      hγ hδ ht (by rw [← Subgroup.index_eq_card, he])
      (as_lc_of_ker _ (N.toSubgroup.comap π) (N.isOpen'.preimage hc) fun v hv =>
        (QuotientGroup.eq_one_iff _).2 hv) hr (by rw [hm, div_mul_cancel₀ _ hr0])
    rw [← map_pow] at h5
    have h6 : (π δ)⁻¹ * π (γ ^ m) ∈ N.toSubgroup := QuotientGroup.eq.1 h5
    refine ⟨π γ ^ m, ?_, Subgroup.npow_mem_zpowers _ _⟩
    simpa using hN h6

theorem canonicalGenerator_conj_of_mem_iff {O O' : ValuationSubring Ω} {γ g : Ω ≃ₐ[M] Ω} (hγ : NuO p ε V O γ)
    (hg : ∀ z : Ω, z ∈ O ↔ g z ∈ O') : NuO p ε V O' (g * γ * g⁻¹) := by
  have hi : ∀ z : Ω, g (g⁻¹ z) = z := fun z => g.apply_symm_apply z
  refine ⟨⟨?_, fun z => ?_⟩, fun t e r ht hr => ?_⟩
  · rw [← hγ.1.1]
    ext m
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hg, g.commutes]
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hg, ← hγ.1.2, hg, hi]
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hγ.2 t e (g⁻¹ r) ht (by rw [← map_pow, hr, AlgEquiv.commutes]),
      map_mul, g.commutes, hi]

theorem exists_mem_cyc_conj_iff_exists_inertia (hP : Pow_Cut p) (hc : Continuous π) (hF : ProP p F) (hε : Eps p ε) {x : F}
    (hx : ∃ γ : Ω ≃ₐ[M] Ω, IsCanonicalGeneratorAt₂ p ε V γ ∧ IsConj (π γ) x) {O : ValuationSubring Ω}
    (hO : O.comap (algebraMap M Ω) = V.1) :
    ∃ t : F, ∀ y : F, y ∈ Cyc (t * x * t⁻¹) ↔ ∃ δ : Ω ≃ₐ[M] Ω, Ine V O δ ∧ π δ = y := by
  obtain ⟨γ, ⟨O0, h0⟩, h1⟩ := hx
  obtain ⟨g, hg⟩ := (hP k M Ω ε V hε).2.1 O0 O h0.1.1 hO
  obtain ⟨u, rfl⟩ := isConj_iff.1 h1
  refine ⟨π g * u⁻¹, fun y => ?_⟩
  rw [← mem_cyc_iff_exists_inertia hP hc hF hε (canonicalGenerator_conj_of_mem_iff h0 hg) y, map_mul, map_mul, map_inv]
  congr 2
  group

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
