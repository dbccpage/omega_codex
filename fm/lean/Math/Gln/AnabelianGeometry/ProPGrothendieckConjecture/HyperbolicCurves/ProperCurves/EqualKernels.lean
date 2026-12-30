import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.FormAsLinearMap
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.TrivialOnHomomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.ConjugationGraph.Units
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SurfaceGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
section
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.MarkedLine
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_presentation_of_curveSurfaceGroup_empty {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω]
    (hι : Nonempty (k →+* Qb p)) (hM : ∃ g, IsFunctionFieldOfGenus k M g) {π : (Ω ≃ₐ[M] Ω) →* Q} (h : CurveSurfaceGroup.Grp p (∅ : Finset (Place k M)) π) :
    ∃ (g : ℕ) (a b : Fin g → Q) (x : Fin 0 → Q), CurveSurfaceGroup.Pre p a b x := by
  obtain ⟨_, _, _, _, -⟩ := hM
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  exact ⟨_, pk p k M Ω Q π ∅ hι h⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem isProPSurfaceGroup_of_complete_curve (hp : p ≠ 2) {X : ClosedCurveField p} {A : Cu X Q} (tg : A.IsProPGroupOfCurve₂) (na : A.CurveMapAuxCondition) (nc : ∀ V, ¬ A.IsCuspPlace V) :
    ∃ (g : ℕ) (a b : Fin g → Q), (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ IsProPSurfaceGroup p a b ∧ Nonempty (NodalCurveWithGroup p Q g) := by
  obtain ⟨M, C, k, G, hJ, hI⟩ := tg
  obtain ⟨u, -, v, -, ab⟩ := na
  have e : k.ker = MaxProPUnramifiedKernel M ∅ p := G.2.2.2.trans (by_contra fun n => let ⟨V, c⟩ := exists_cusp_of_nu_ne G hJ hI n; nc V c)
  have cv : Cv M ∅ := ⟨G.1.1, G.1.2.1, G.1.2.2.1, G.1.2.2.2.1, Set.finite_empty⟩
  have := G.1.2.2.2.1
  obtain ⟨-, -, hP⟩ := compact_totallyDisconnected_proP_of_qt M (C := C) ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M C p⟩
  have hQ := exists_index_openSubgroup_eq_pow_of_proP Fact.out hP
  have : CharZero (algebraicClosure (Qb p) X.Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) X.Ω) := IsAlgClosure.isAlgClosed (Qb p)
  obtain ⟨gn, hA, -, -, ψ, S, hψ, -, -, hS, hN⟩ := geometricGroup_comparison p (Qb p) X.Ω M ∅ cv
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => (hS V).1 hV
  obtain ⟨g, a, b, x, h⟩ := exists_presentation_of_curveSurfaceGroup_empty (π := k.comp ψ.toMonoidHom) ⟨(IsAlgClosed.lift : _ →ₐ[Qb p] Qb p).toRingHom⟩ gn
    ⟨G.2.1.comp hψ, G.2.2.1.comp ψ.surjective, fun γ => by rw [← hN, ← e]; rfl⟩
  have hg : 2 ≤ g := by
    by_contra l
    exact ab (comm_of_genus_le_one_of_punctures_trivial hP h (by omega) (fun c => c.elim0) _ _)
  have s := isProPSurfaceGroup_of_presentation_no_punctures hg h
  obtain ⟨S, -⟩ := curveRestriction_T0 p { Q := Q, g := g, a := a, b := b, odd := hp, pro := hQ, sf := s } X M k ⟨cv, G.2.1, G.2.2.1, e⟩
  exact ⟨g, a, b, hQ, s, ⟨S⟩⟩
end
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
theorem exists_enumeratesComplementOfPair {h : ℕ} (i : Ix h) : ∃ (r : ℕ) (e : Fin r → Ix h), EnumeratesComplementOfPair₂ i e :=
  ⟨_, Subtype.val ∘ (Fintype.equivFin {j : Ix h // j ≠ i ∧ j ≠ i.swap}).symm, Subtype.val_injective.comp (Equiv.injective _), fun j => by
    rw [(Equiv.surjective _).range_comp, Subtype.range_coe_subtype]; rfl⟩
variable {p : ℕ} [Fact p.Prime]
theorem holdsOffThinTorsionSet_and₂ {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} (d : IsDomain (AnalyticFunctionAlgebra₂ p O)) {R S : CharacterSpace₂ p O → Prop} (a : HoldsOffThinTorsionSet R) (b : HoldsOffThinTorsionSet S) : HoldsOffThinTorsionSet fun ζ => R ζ ∧ S ζ := by
  obtain ⟨δ, d1, d2, d3⟩ := a
  obtain ⟨ε, e1, e2, e3⟩ := b
  refine ⟨δ * ε, mul_mem d1 e1, fun c => ?_, fun ζ t h => ⟨d3 ζ t (left_ne_zero_of_mul h), e3 ζ t (right_ne_zero_of_mul h)⟩⟩
  rcases mul_eq_zero.1 (show (⟨δ, d1⟩ * ⟨ε, e1⟩ : AnalyticFunctionAlgebra₂ p O) = 0 from Subtype.ext c) with h | h
  · exact d2 (congrArg Subtype.val h)
  · exact e2 (congrArg Subtype.val h)
variable {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {A A₁ : Cu X Y.Q}
include S
theorem exists_rank_two_of_equal_kernels (qe : CharacterDiscOfFreeGroup) (qc : AnalyticAlgebraDomainProperties) (cq : KernelValuesFinrank) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (O : OpenSubgroup Y.Q) (ch : SubgroupLayerCondition O.toSubgroup) (n : O.toSubgroup ≠ ⊤)
    (H : HoldsOffThinTorsionSet fun ζ : CharacterSpace₂ p O.toSubgroup => A.HaveEqualCocycleKernels O.toSubgroup A₁ ζ.1) : ∃ K : OpenSubgroup Y.Q, A₁.HasRank₂ K.toSubgroup 2 := by
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  have h3 : 3 ≤ h := by
    have a := ((systemsCocyclesSecondHomology_holds p Y O).2 h x sx).1
    have b := Y.sf.1
    have c := mt Subgroup.index_eq_one.1 n
    obtain ⟨e, d⟩ := Y.pro O
    have d' : O.toSubgroup.index ≠ 0 := d ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have := Nat.mul_le_mul (show 2 ≤ O.toSubgroup.index by omega) (show 1 ≤ Y.g - 1 by omega)
    omega
  obtain ⟨ζ, ⟨m, tr⟩, ek⟩ : ∃ ζ : CharacterSpace₂ p O.toSubgroup, Tr ζ ∧ A.HaveEqualCocycleKernels O.toSubgroup A₁ ζ.1 := by
    by_contra k
    obtain ⟨δ, a, b, c⟩ := H
    exact (qc p Y S O h x sx ch).2.1 ⟨δ, a, b, fun ζ t d => k ⟨ζ, t, c ζ t d⟩⟩
  let f := (A.KernelCocycleValues O x ζ.1).mkQ.comp (LinearMap.ker (formLinearMap (ζ.1 ∘ x - 1))).subtype
  have d1 := f.finrank_range_add_finrank_ker
  have d2 := q3_dim (ζ.1 ∘ x - 1)
  have d3 : Module.finrank ℂ_[p] (LinearMap.ker f) ≤ h := by
    rw [← Submodule.finrank_map_subtype_eq]
    refine (Submodule.finrank_mono ?_).trans (cq p Y S O h x sx ch X A tg nc ζ ⟨m, tr⟩).le
    rintro _ ⟨w, u, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).1 u
  obtain ⟨v, li⟩ := exists_linearIndependent_of_le_finrank (R := ℂ_[p]) (M := LinearMap.range f) (n := 2) (by omega)
  choose w hw using fun i => (v i).2
  choose c c1 c2 _ using fun i => ((qe p Y S O h x sx ch).2.2 ζ.1 (w i).1 ζ.2.1).2 (w i).2
  obtain ⟨K, hK⟩ := d1_ker O ζ.2.1 tr
  have z := fun i => d1_mono (N := K.toSubgroup) (ψ' := 1) (fun u hu => (hK u hu).1) (c1 i) fun u hu => (hK u hu).2.symm
  refine ⟨K.toOpenSubgroup, c, z, Fintype.linearIndependent_iff.2 fun a u => Fintype.linearIndependent_iff.1 li a (Subtype.ext ?_)⟩
  have e : ∀ i, A₁.bz 1 (c i) = A₁.bz ζ.1 (c i) := fun i =>
    ((co_holds p X Y.odd _ _ _ _ _ A₁.mp K.toOpenSubgroup).2 _ _ (z i)).1 ζ.1 _ (fun u hu => (hK u hu).2.symm) fun _ _ => rfl
  obtain ⟨s1, s2⟩ := q3_sum Y.odd A₁ O.isOpen ζ.2.1 a c c1 .univ
  simp only [e] at u
  have : f (∑ i, a i • w i) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, s1, funext fun j => by simp [← c2], (ek _ s1).2 (s2.trans u)⟩)
  simpa [← hw] using this
theorem exists_deeper_layer_rank_one_kernel_le (qe : CharacterDiscOfFreeGroup) (qc : AnalyticAlgebraDomainProperties) (cq : KernelValuesFinrank) (pq : RankTwoKernelComparison) (tg : A.IsProPGroupOfCurve₂) (na : A.CurveMapAuxCondition) (nc : ∀ V, ¬ A.IsCuspPlace V)
    (H : ∀ N : OpenSubgroup Y.Q, ∃ O : OpenSubgroup Y.Q, O ≤ N ∧ SubgroupLayerCondition O.toSubgroup ∧ HoldsOffThinTorsionSet fun ζ : CharacterSpace₂ p O.toSubgroup => A.HaveEqualCocycleKernels O.toSubgroup A₁ ζ.1) (N : OpenSubgroup Y.Q) :
    ∃ O : OpenSubgroup Y.Q, O ≤ N ∧ A₁.HasRank₂ O.toSubgroup 1 ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → A.bz 1 l = 0 → A₁.bz 1 l = 0 := by
  obtain ⟨K, l, z, li⟩ : ∃ K : OpenSubgroup Y.Q, A₁.HasRank₂ K.toSubgroup 2 := by
    obtain ⟨s, -, s', -, ne⟩ := na
    have n : A.π s ≠ 1 := fun e => ne (by rw [e, one_mul, mul_one])
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {A.π s}ᶜ) isOpen_compl_singleton n.symm
    obtain ⟨O, le, ch, t⟩ := H U.toOpenSubgroup
    exact exists_rank_two_of_equal_kernels S qe qc cq tg nc O ch (fun e => hU (a := A.π s) (le (show A.π s ∈ O.toSubgroup from e ▸ trivial)) rfl) t
  obtain ⟨L, pq⟩ := pq p X Y S A tg nc
  obtain ⟨O, le, ch, t⟩ := H (N ⊓ K ⊓ L)
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  have z' := fun i => d1_mono (N := O.toSubgroup) (fun u hu => (le hu).1.2) (z i) fun _ _ => rfl
  exact ⟨O, fun u hu => (le hu).1.1, ⟨l ∘ Fin.succ, fun _ => z' _, li.comp _ (Fin.succ_injective _)⟩, pq O (fun u hu => (le hu).2) h x sx ch A₁ ⟨l, z', li⟩ t⟩
end ProPGrothendieck.HyperbolicCurves
