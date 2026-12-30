import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernelStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Forms.ProPGroup

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.K
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves IntermediateField
open scoped Pointwise
theorem exists_functionField_maxProPUnramifiedKernel {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} (_p2 : p ≠ 2) (D : CurveWithCusps X) : ∃ M : IntermediateField (Qb p) X.Ω, (restrictScalarsToAutOnGe M).range = D.J ∧ D.J = X.PointwiseFixingSubgroup M ∧ Cv M (diC M D) ∧ (∀ g, D.NormalisesGroupAndCusps (restrictScalarsToAut M g)) ∧ ∀ u, restrictScalarsToAutOnGe M u ∈ ProPQuotientKernel₂ D ↔ u ∈ MaxProPUnramifiedKernel M (diC M D) p := by
  obtain ⟨S, f, j, u, u1, u2⟩ := D.lv
  lift S to Finset X.Ω using f
  obtain ⟨c1, c2, c3, c4, -⟩ := isCurve_adjoin_of_transcendental X.dim S (Set.empty_subset _) u1 u2
  have j' := (range_adjoin_eq_Fx_union_Cs (K := Qb p) (S : Set X.Ω)).trans j.symm
  have e : D.J = X.PointwiseFixingSubgroup (adjoin (Qb p) (S : Set X.Ω)) := le_antisymm (fun s m => by
    obtain ⟨w, rfl⟩ := j'.ge m
    exact mem_Fx_iff_forall_apply_eq.2 fun z o => w.1.commutes ⟨z, o⟩) ((Fx_le_Fx_of_subset (Set.union_subset (subset_adjoin _ _) (t := X.ConstantField₃) fun _ ⟨z, a⟩ => a ▸ IntermediateField.algebraMap_mem _ z)).trans j.ge)
  generalize adjoin (Qb p) (S : Set X.Ω) = M at *
  have nm : ∀ g, D.NormalisesGroupAndCusps (restrictScalarsToAut M g) := fun g => geometric_le_curveStabilizer D (e.ge (mem_Fx_iff_forall_apply_eq.2 fun z o => g.commutes ⟨z, o⟩))
  refine ⟨M, j', e, ⟨c1, c2, c3, c4, finite_comap_cusps j'⟩, nm, fun u => ⟨fun m => Subgroup.mem_sInf.2 fun U ⟨a, b, c, d⟩ => (Subgroup.mem_map_iff_mem (restrictScalarsToAutOnGe_injective M)).1 (Subgroup.mem_sInf.1 m _ ⟨⟨(U.map_le_range _).trans j'.le, ?_, fun V v o s t w => ?_⟩, ⟨?_⟩, ?_⟩),
    fun m => Subgroup.mem_sInf.2 fun H ⟨a, b, _, c⟩ => unramified_kernel_le_comap_of_relIndex_prime_pow j' nm a b c ((proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out).ge m)⟩⟩
  · obtain ⟨W, w1, w2⟩ := isOpen_induced_iff.1 b
    obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset W).1 (w1.mem_nhds (w2.ge (one_mem _)))
    refine ⟨T ∪ S, T.finite_toSet.union S.finite_toSet, fun s t => ?_⟩
    obtain ⟨v, rfl⟩ := j'.ge (j.ge (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_right) t))
    exact ⟨v, w2.le (hT _ fun z o => mem_Fx_iff_forall_apply_eq.1 t z (.inl (.inl o))), rfl⟩
  · obtain ⟨s, rfl⟩ := j'.ge t
    exact ⟨s, d V (Pl_iff_Pl_padic.2 v) (mt (comap_mem_cusps_iff nm V).1 o) s ((inertia_iff_restrictScalarsToAutOnGe_smul_eq v s).2 w), rfl⟩
  · rintro ⟨_, _⟩ ⟨v, o, rfl⟩ ⟨g, t⟩
    obtain ⟨g, rfl⟩ := j'.ge t
    exact ⟨_, a.conj_mem v o g, by simp⟩
  rwa [← j', ← Subgroup.index_comap, Subgroup.comap_map_eq_self_of_injective (restrictScalarsToAutOnGe_injective M)]
end ProPGrothendieck.CurvesOverTowers.K
