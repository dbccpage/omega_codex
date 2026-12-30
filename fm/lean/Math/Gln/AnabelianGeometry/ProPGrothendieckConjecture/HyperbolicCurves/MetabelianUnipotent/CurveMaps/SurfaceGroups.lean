import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.DegreeOne
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.MarkedLine
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem additive_eq_zero_of_surface_generators [CompactSpace Q] {g : ℕ} {a b : Fin g → Q} {x : Fin 0 → Q} (hP : ProP p Q) (h : CurveSurfaceGroup.Pre p a b x) {m : Q → Qb p} (c : Continuous m)
    (d : ∀ x y, m (x * y) = m x + m y) (z : m ∘ Sum.elim a b = 0) : m = 0 := funext fun u => by_contra fun n => by
  let μ : Q →* Multiplicative (Qb p) := .mk' (fun x => Multiplicative.ofAdd (m x)) d
  let B := IsUltrametricDist.ball_openAddSubgroup (Qb p) (norm_pos_iff.2 n)
  let N := (AddSubgroup.toSubgroup B.toAddSubgroup).comap μ
  have hN : ∀ y, y ∈ N ↔ ‖m y‖ < ‖m u‖ := fun y => mem_ball_zero_iff
  have o : IsOpen (N : Set Q) := B.isOpen.preimage c
  have : Finite (Q ⧸ N) := Subgroup.quotient_finite_of_isOpen _ o
  obtain ⟨e, he⟩ := hP N o inferInstance
  have : DiscreteTopology (Q ⧸ N) := QuotientGroup.discreteTopology o
  have k : ∀ i, QuotientGroup.mk' N (Sum.elim a b i) = 1 := fun i => (QuotientGroup.eq_one_iff _).2 ((hN _).2 (by
    rw [show m _ = 0 from congrFun z i, norm_zero]; exact norm_pos_iff.2 n))
  have := ClosedSurfaceTowers.Cv.locallyConstant_hom_ext_of_generators h (IsPGroup.of_card he) (QuotientGroup.mk' N) 1 ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) (IsLocallyConstant.const _)
    (fun i => k (.inl i)) (fun i => k (.inr i)) fun i => i.elim0
  exact lt_irrefl _ ((hN u).1 ((QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun this u)))
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_surface_group_six_le_genus [T2Space Q] (hp : p ≠ 2) {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* Q} (G : IsProPCurveGroup p ∅ k) (m : Fin 12 → Q → Qb p) (li : LinearIndependent (Qb p) m)
    (c : ∀ i, Continuous (m i)) (d : ∀ i x y, m i (x * y) = m i x + m i y) : ∃ (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q) (g : ℕ) (a b : Fin g → Q),
      (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ IsProPSurfaceGroup p a b ∧ Nonempty (NodalCurveWithGroup p Q g) ∧ 6 ≤ g := by
  have := G.1.2.2.2.1
  obtain ⟨_, _, hP⟩ := compact_totallyDisconnected_proP_of_qt M (C := ∅) ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M ∅ p⟩
  have hQ := exists_index_openSubgroup_eq_pow_of_proP Fact.out hP
  have : CharZero (algebraicClosure (Qb p) X.Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) X.Ω) := IsAlgClosure.isAlgClosed (Qb p)
  obtain ⟨gn, hA, -, -, ψ, S, hψ, -, -, hS, hN⟩ := geometricGroup_comparison p (Qb p) X.Ω M ∅ G.1
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => (hS V).1 hV
  obtain ⟨g, a, b, x, h⟩ := exists_presentation_of_curveSurfaceGroup_empty (π := k.comp ψ.toMonoidHom) ⟨(IsAlgClosed.lift : _ →ₐ[Qb p] Qb p).toRingHom⟩ gn
    ⟨G.2.1.comp hψ, G.2.2.1.comp ψ.surjective, fun γ => by rw [← hN, ← G.2.2.2]; rfl⟩
  have hg : 6 ≤ g := by
    have := (Fintype.linearIndependent_iff (v := fun i => m i ∘ Sum.elim a b).2 fun t e => Fintype.linearIndependent_iff.1 li t (additive_eq_zero_of_surface_generators hP h
      (by rw [Finset.sum_fn]; exact continuous_finsetSum _ fun i _ => (c i).const_smul (t i)) (fun x y => by simp [d, mul_add, Finset.sum_add_distrib])
      (funext fun j => by simpa using congrFun e j))).fintype_card_le_finrank
    simp at this
    omega
  have s := isProPSurfaceGroup_of_presentation_no_punctures (by omega) h
  obtain ⟨S, -⟩ := curveRestriction_T0 p { Q := Q, g := g, a := a, b := b, odd := hp, pro := hQ, sf := s } X M k G
  exact ⟨‹_›, ‹_›, g, a, b, hQ, s, ⟨S⟩, hg⟩
theorem exists_Sy_top (Y : ClosedProPSurfaceGroup p) : ∃ x : Ix Y.g → Y.Q, Y.IsSurfaceSystemOf ⊤ x := by
  obtain ⟨h, x, s⟩ := (weightCriterion_sy_holds p Y ⊤).1 isOpen_univ
  have e := ((weightCriterion_sy_holds p Y ⊤).2 h x s).1
  have := Y.sf.1
  obtain rfl : h = Y.g := by rw [Subgroup.index_top] at e; omega
  exact ⟨x, s⟩
theorem additive_apply_isUnipotentPointProduct {k : Type} [Field k] [TopologicalSpace k] {a b c : MetabelianPolynomialFunctions k Q →ₐ[k] k} (h : IsUnipotentPointProduct a b c) {l : MetabelianPolynomialFunctions k Q} (d : Ad' l) : c l = a l + b l := by
  simpa using h l 2 ![l, 1] ![1, l] fun x y => by simpa using d x y
theorem exists_Cu_of_Gh (hp : p ≠ 2) [T2Space Q] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* Q} (G : IsProPCurveGroup p ∅ k) : ∃ A : Cu X Q, A.J = X.PointwiseFixingSubgroup M ∧ InducesGroupMap A.J A.π .refl k :=
  let ⟨_, _, t, B, π, mp, i⟩ := existsUnramifiedContinuousMap_holds p X hp M ∅ Q k G
  ⟨⟨t, B, _, π, mp⟩, rfl, i⟩
theorem isProPSurfaceGroup_six_le_genus [T2Space Q] (hp : p ≠ 2) {X : ClosedCurveField p} {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] {M M' : IntermediateField (Qb p) X.Ω}
    {k : ProPGrothendieck.Ge M →* P} {k' : ProPGrothendieck.Ge M' →* Q} (G : IsProPCurveGroup p ∅ k) (G' : IsProPCurveGroup p ∅ k') {φ : P → MetabelianPolynomialFunctions (Qb p) Q →ₐ[Qb p] Qb p} (l12 : ∃ l : Fin 12 → MetabelianPolynomialFunctions (Qb p) Q, LinearIndependent (Qb p) l ∧ ∀ i, Ad' (l i))
    (mu : ∀ x y, IsUnipotentPointProduct (φ x) (φ y) (φ (x * y))) (c : ∀ f, Continuous (φ · f)) (ij : ∀ l, Ad' l → (∀ x, φ x l = 0) → l = 0) :
    (∃ (_ : CompactSpace P) (_ : TotallyDisconnectedSpace P) (g : ℕ) (a b : Fin g → P), (∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e) ∧ IsProPSurfaceGroup p a b ∧ Nonempty (NodalCurveWithGroup p P g) ∧ 6 ≤ g) ∧
    ∃ (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q) (g : ℕ) (a b : Fin g → Q), (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ IsProPSurfaceGroup p a b ∧ Nonempty (NodalCurveWithGroup p Q g) ∧ 6 ≤ g := by
  obtain ⟨l, li, d⟩ := l12
  refine ⟨exists_surface_group_six_le_genus hp G (fun i x => φ x (l i)) (Fintype.linearIndependent_iff.2 fun t e => Fintype.linearIndependent_iff.1 li t (ij _ (fun x y => ?_) fun x => ?_))
    (fun i => c _) fun i x y => additive_apply_isUnipotentPointProduct (mu x y) (d i), exists_surface_group_six_le_genus hp G' (fun i => (l i).1) (li.map' (MetabelianPolynomialFunctions (Qb p) Q).val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective))
    (fun i => Po_continuous _) d⟩
  · simp [d _ x y, mul_add, Finset.sum_add_distrib]
  · simpa using congrFun e x
end ProPGrothendieck.HyperbolicCurves
