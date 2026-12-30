import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.TargetCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.PlaceBelow

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.CurvesOverTowers ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.CurvesBelowTowersStatements IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem finite_places_up_to_geometric_group {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (fg : L.FG) (C : Set (ValuationSubring L)) (one : Algebra.trdeg K L = 1) (fin : C.Finite) :
    ∃ T : Set (ValuationSubring Ω), T.Finite ∧ ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∈ C → ∃ g ∈ Ge L, ∃ W ∈ T, ∀ x, g x ∈ W ↔ x ∈ V := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨-, -, f⟩ := exists_genus_and_finite_places_above L one fg
  let r := fun V : ValuationSubring Ω => V.comap (algebraMap (GeometricFunctionField L) Ω)
  have al : Algebra.IsAlgebraic (GeometricFunctionField L) Ω := by
    let _ := (geometricFunctionFieldInclusion L).toAlgebra
    have : IsScalarTower L (GeometricFunctionField L) Ω := .of_algebraMap_eq fun _ => rfl
    exact .tower_top (K := L) _
  refine ⟨_, (f C fin).image fun P => Function.invFun r P.1, fun V v m => ?_⟩
  obtain ⟨g, e⟩ := exists_algEquiv_of_valuation_comap_eq (GeometricFunctionField L) al V _ (Function.invFun_eq (f := r) ⟨V, rfl⟩).symm
  exact ⟨.ofRingEquiv (f := g.toRingEquiv) fun x => g.commutes (geometricFunctionFieldInclusion L x), (mem_Ge_iff_fixes_algebraic _ _).2 fun x a => g.commutes (algebraMap (algebraicClosure K Ω) _ ⟨x, mem_algebraicClosure_iff.2 a⟩), _, ⟨placeBelowValuationSubring L v, m, rfl⟩, e⟩
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {k : Type} [Field k] [Algebra ℚ_[p] k] [Algebra k X.Ω] [IsScalarTower ℚ_[p] k X.Ω] [Algebra.IsAlgebraic ℚ_[p] k]
  {M : IntermediateField k X.Ω} {C : Set (ValuationSubring M)} {D : Type} [Group D] [TopologicalSpace D] {𝓘 : Set (Set D)} {h : Ge M →* D}
theorem exists_curve_of_marked_group (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C h) : ∃ W : CurveWithCusps X, (restrictScalarsToAutOnGe M).range = W.J ∧ W.C = {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ V.comap (algebraMap M X.Ω) ∈ C} ∧ W.IsHyperbolic₂ ∧ (∀ u, h u = 1 ↔ restrictScalarsToAutOnGe M u ∈ CurvesOverTowers.K.ProPQuotientKernel₂ W) ∧
    (∀ U : Subgroup D, IsOpen (U : Set D) → W.IsCoveringGroup ((U.comap h).map (restrictScalarsToAutOnGe M))) ∧ (∀ g, W.NormalisesGroupAndCusps (restrictScalarsToAut M g)) ∧ ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → V ∉ W.C → ∀ u, restrictScalarsToAutOnGe M u • V = V → h u = 1 := by
  obtain ⟨⟨fg, td, -, al, fC⟩, hc, hs, hk, ⟨x, y, n⟩, -⟩ := mc
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M C hp.out] at hk n
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨T, fT, hT⟩ : ∃ T : Set X.ValuationRings, T.Finite ∧ ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants k V → V.comap (algebraMap M X.Ω) ∈ C → ∃ g ∈ Ge M, ∃ W ∈ T, ∀ x, g x ∈ W ↔ x ∈ V :=
    finite_places_up_to_geometric_group M fg C td fC
  obtain ⟨S, hS⟩ := fg
  have jr : (restrictScalarsToAutOnGe M).range = X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) := hS ▸ range_adjoin_eq_Fx_union_Cs (K := k) (S : Set X.Ω)
  have tr : ∃ t ∈ (S : Set X.Ω), Transcendental (Qb p) t := by_contra fun o => by
    have := isAlgebraic_adjoin (K := k) (S := (S : Set X.Ω)) fun x m => (isAlgebraic_iff_mem_Cs.2 (isAlgebraic_Qb_iff_mem_Cs.1 (not_not.1 fun t => o ⟨x, m, t⟩))).isIntegral
    rw [hS] at this
    exact zero_ne_one ((trdeg_eq_zero (R := k) (A := M)).symm.trans td)
  let W : CurveWithCusps X := ⟨X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃), {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ V.comap (algebraMap M X.Ω) ∈ C}, ⟨S, S.finite_toSet, rfl, tr⟩,
    fun V v => ⟨v.1, fun s m => ⟨Pl_smul_valuationSubring v.1 s, by
      obtain ⟨u, rfl⟩ := jr.ge m
      rw [show (restrictScalarsToAutOnGe M u • V).comap (algebraMap M X.Ω) = V.comap (algebraMap M X.Ω) from
        ValuationSubring.ext _ _ fun x => (iff_of_eq (congrArg (· ∈ restrictScalarsToAutOnGe M u • V) (u.1.commutes x).symm)).trans apply_mem_smul_valuationSubring_iff]
      exact v.2⟩⟩,
    T, fT, fun V v => by
      obtain ⟨g, a, W', b, c⟩ := hT V (Pl_iff_Pl_padic.2 v.1) v.2
      exact ⟨restrictScalarsToAutOnGe M ⟨g, a⟩, jr.le ⟨_, rfl⟩, (smul_valuationSubring_eq_iff₂ (s := restrictScalarsToAutOnGe M ⟨g, a⟩)).2 c ▸ b⟩⟩
  have m := fun (U : Subgroup (Ge M)) s => Subgroup.mem_map_iff_mem (K := U) (x := s) (restrictScalarsToAutOnGe_injective M)
  have op : ∀ U : Subgroup (Ge M), IsOpen (U : Set (Ge M)) → MaxProPUnramifiedKernel M C p ≤ U → W.IsCoveringGroup (U.map (restrictScalarsToAutOnGe M)) := fun U u2 u4 => by
    refine ⟨(U.map_le_range _).trans jr.le, ?_, fun V v c s k e => ?_⟩
    · obtain ⟨W', w, k⟩ := (mem_nhds_subtype _ _ _).1 (u2.mem_nhds U.one_mem)
      obtain ⟨T, k'⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 w
      refine (Gm_and (go_geo W).2 (Q := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, T.finite_toSet, fun s m => Fx_le_Fx_of_subset Set.subset_union_left m⟩).imp fun R a => ⟨a.1, fun s o => ?_⟩
      obtain ⟨s, rfl⟩ := jr.ge (a.2 s o).1
      exact (m U s).2 (k (k' _ (mem_Fx_iff_forall_apply_eq.1 (a.2 _ o).2)))
    obtain ⟨s, rfl⟩ := jr.ge k
    exact (m U s).2 (u4 (Subgroup.mem_sInf.2 fun _ a => a.2.2.2 V (Pl_iff_Pl_padic.2 v) (fun o => c ⟨v, o⟩) s ((inertia_iff_restrictScalarsToAutOnGe_smul_eq v s).2 e)))
  have up : ∀ U : Subgroup (Ge M), U.Normal → (∃ e, U.index = p ^ e) → ((U.map (restrictScalarsToAutOnGe M)).subgroupOf W.J).Normal ∧ ∃ e, (U.map (restrictScalarsToAutOnGe M)).relIndex W.J = p ^ e := fun U u1 u3 => by
    refine ⟨⟨fun s k g => ?_⟩, ?_⟩
    · obtain ⟨u, a, b⟩ := k
      obtain ⟨v, c⟩ := jr.ge g.2
      exact ⟨_, u1.conj_mem u a v, by rw [map_mul, map_mul, map_inv, b, c]; rfl⟩
    · rw [show W.J = (restrictScalarsToAutOnGe M).range from jr.symm, MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ (restrictScalarsToAutOnGe_injective M), Subgroup.relIndex_top_right]
      exact u3
  have nm : ∀ g : X.Ω ≃ₐ[M] X.Ω, W.NormalisesGroupAndCusps (restrictScalarsToAut M g) := by
    have := Ge_normal₃ M
    have a : ∀ (g : X.Ω ≃ₐ[M] X.Ω) s, s ∈ W.J → restrictScalarsToAut M g * s * (restrictScalarsToAut M g)⁻¹ ∈ W.J := fun g s m => by
      obtain ⟨u, rfl⟩ := jr.ge m
      exact jr.le ⟨MulAut.conjNormal g u, by rw [← map_inv]; rfl⟩
    have b : ∀ (g : X.Ω ≃ₐ[M] X.Ω) V, V ∈ W.C → restrictScalarsToAut M g • V ∈ W.C := fun g V v => ⟨Pl_smul_valuationSubring v.1 _, by
      rw [show (restrictScalarsToAut M g • V).comap (algebraMap M X.Ω) = V.comap (algebraMap M X.Ω) from
        ValuationSubring.ext _ _ fun x => (iff_of_eq (congrArg (· ∈ restrictScalarsToAut M g • V) (g.commutes x).symm)).trans apply_mem_smul_valuationSubring_iff]
      exact v.2⟩
    exact fun g => ⟨fun s => ⟨fun m => by simpa [mul_assoc] using a g⁻¹ _ m, a g s⟩, fun V => ⟨fun m => by simpa using b g⁻¹ _ m, b g V⟩⟩
  refine ⟨W, jr, rfl, ?_, fun u => ?_, fun U o => op _ (o.preimage hc) (hk.ge.trans (Subgroup.ker_le_comap h U)), nm, fun V v c u e =>
    hk.ge (Subgroup.mem_sInf.2 fun _ a => a.2.2.2 V (Pl_iff_Pl_padic.2 v) (fun o => c ⟨v, o⟩) u ((inertia_iff_restrictScalarsToAutOnGe_smul_eq v u).2 e))⟩
  · obtain ⟨U, ⟨u1, u2, u3, u4⟩, c⟩ : ∃ U ∈ _, _ ∉ U := by_contra fun o => n (Subgroup.mem_sInf.2 fun U m => by_contra fun k => o ⟨U, m, k⟩)
    exact CurvesOverTowers.K.Hy_of_commutator_not_mem W (op U u2 (sInf_le ⟨u1, u2, u3, u4⟩)) (up U u1 u3).1 (jr.le ⟨x, rfl⟩) (jr.le ⟨y, rfl⟩) fun k => c ((m U _).1 (by simpa using k))
  rw [← MonoidHom.mem_ker, hk]
  exact ⟨fun hu => Subgroup.mem_sInf.2 fun H ⟨o, r, e, i⟩ => Subgroup.mem_sInf.1 hu (H.comap (restrictScalarsToAutOnGe M))
    ⟨⟨fun u m g => by simpa using (show _ ∈ H from r.conj_mem ⟨_, jr.le ⟨u, rfl⟩⟩ m ⟨_, jr.le ⟨g, rfl⟩⟩)⟩, isOpen_comap_restrictScalarsToAutOnGe o.2.1, ⟨e, by rw [Subgroup.index_comap, jr]; exact i⟩,
      fun V v c u k => o.2.2 V (Pl_iff_Pl_padic.1 v) (fun o => c o.2) _ (jr.le ⟨u, rfl⟩) ((inertia_iff_restrictScalarsToAutOnGe_smul_eq (Pl_iff_Pl_padic.1 v) u).1 k)⟩,
    fun hs => Subgroup.mem_sInf.2 fun U ⟨u1, u2, u3, u4⟩ => (m U u).1 (Subgroup.mem_sInf.1 hs _ ⟨op U u2 (sInf_le ⟨u1, u2, u3, u4⟩), up U u1 u3⟩)⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
