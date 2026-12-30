import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem fg_of_gn {M : IntermediateField (Qb p) X.Ω} {n : ℕ} (h : IsFunctionFieldOfGenus (Qb p) M n) : M.FG := by
  obtain ⟨_, _, _, -⟩ := h
  have : Algebra.EssFiniteType (Qb p) (RatFunc (Qb p)) := fg_top_iff.1 (RatFunc.adjoin_X (K := Qb p) ▸ fg_adjoin_of_finite (Set.finite_singleton _))
  exact essFiniteType_iff.1 (.comp (Qb p) (RatFunc (Qb p)) M)
theorem gm_mem_fx_of_fg {M : IntermediateField (Qb p) X.Ω} (h : M.FG) : AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup M) := by
  obtain ⟨S, rfl⟩ := h
  exact ⟨S, S.finite_toSet, fun s hs => by rwa [Fx_adjoin_Qb_eq_Fx_union_Cs]⟩
theorem fx_le_fx_insert_Cs_of_mem {M : IntermediateField (Qb p) X.Ω} {t : X.Ω} (h : t ∈ M) : X.PointwiseFixingSubgroup M ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) :=
  pointwiseFixer_antitone (by rintro x (rfl | ⟨a, rfl⟩); exacts [h, M.algebraMap_mem a])
theorem ramificationIndex_eq_index_inertia (cg : InertiaGeneration) (hp : p ≠ 2) {M L : IntermediateField (Qb p) X.Ω} {t u : X.Ω} {V : X.ValuationRings} (ht : t ∈ M) (tr : Transcendental (Qb p) t) (hM : M.FG) (hL : L.FG) (l : M ≤ L)
    (v : IsPlaceTrivialOnConstants ℚ_[p] V) (hu : IsUniformiserIn X M V u) : ∃ w e, IsUniformiserIn X L V w ∧ V.valuation u = V.valuation w ^ e ∧
    (X.PointwiseFixingSubgroup L ⊓ MulAction.stabilizer _ V).relIndex (X.PointwiseFixingSubgroup M ⊓ MulAction.stabilizer _ V) = e ∧ ∀ r, r ^ e = u → ∀ s ∈ X.PointwiseFixingSubgroup M, s • V = V → s r = r → s ∈ X.PointwiseFixingSubgroup L := by
  obtain ⟨⟨w, hw⟩, -, h⟩ := cg p X hp L t (l ht) tr (gm_mem_fx_of_fg hL) V v
  obtain ⟨w0, h1, h2⟩ := h w hw
  obtain ⟨u0, -, h3⟩ := (cg p X hp M t ht tr (gm_mem_fx_of_fg hM) V v).2.2 u hu
  obtain ⟨k, hk⟩ := h1 u (l hu.1) u0
  have k0 : 0 < k := by
    have := hu.2.1
    rwa [hk, zpow_lt_one_iff_right_of_lt_one₀ (by simpa [zero_lt_iff] using w0) hw.2.1] at this
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le k0.le
  rw [zpow_natCast] at hk
  obtain ⟨h4, h5⟩ := (h2 u (l hu.1) e hk).2 (by omega)
  have h6 := Subgroup.relIndex_eq_one.1 ((h3 u hu.1 1 (pow_one _).symm).2 one_ne_zero).1
  refine ⟨w, e, hw, hk, ?_, fun r hr s hs e => (h5 r hr s (fx_le_fx_insert_Cs_of_mem hu.1 hs) e).2⟩
  rwa [le_antisymm h6 (inf_le_inf_right _ (fx_le_fx_insert_Cs_of_mem hu.1))] at h4
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (S : NodalCurveWithGroup p Q g) (v : Fin (S.r + 1))
def curveGroupMap : S.X.PointwiseFixingSubgroup (S.M v) →* Q := MonoidHom.mk' (fun s => S.π v s) fun a b => S.mul v a a.2 b b.2
theorem curveGroupMap_one : S.π v 1 = 1 := (curveGroupMap S v).map_one
theorem gm_mem_J₂ (N : OpenSubgroup Q) : AutomorphismCondition S.X (· ∈ S.J N v) := by
  obtain ⟨A, hA, h⟩ := gm_mem_fx_of_fg (fg_of_gn (S.curveCondition v).2)
  obtain ⟨A', hA', h'⟩ := S.con v N
  refine ⟨A ∪ A', hA.union hA', fun s hs => ?_⟩
  have := h s (pointwiseFixer_antitone (Set.union_subset_union_left _ Set.subset_union_left) hs)
  exact ⟨this, h' s (by rw [Fx_union_eq_inf]; exact ⟨pointwiseFixer_antitone (Set.subset_union_right.trans Set.subset_union_left) hs, this⟩)⟩
theorem exists_fg_fixedField_fx_eq_J (km : KummerCocyclesFixedFields) (hp : p ≠ 2) (N : OpenSubgroup Q) : ∃ L : IntermediateField (Qb p) S.X.Ω, L.FG ∧ S.M v ≤ L ∧ (S.X.PointwiseFixingSubgroup L : Set _) = S.J N v ∧ ∀ x, x ∈ L ↔ ∀ s ∈ S.X.PointwiseFixingSubgroup L, s x = x := by
  have e : ((N.toSubgroup.comap (curveGroupMap S v)).map (S.X.PointwiseFixingSubgroup (S.M v)).subtype : Set _) = S.J N v :=
    Set.ext fun s => ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩, fun h => ⟨⟨s, h.1⟩, h.2, rfl⟩⟩
  obtain ⟨A, hA, h⟩ := gm_mem_J₂ S v N
  obtain ⟨-, L, h1, h2, h3, -⟩ := (km p S.X hp).2.2 S.t _ S.tr ((Subgroup.map_subtype_le _).trans (fx_le_fx_insert_Cs_of_mem (S.curveCondition v).1)) ⟨A, hA, fun s hs => e.ge (h s hs)⟩
  refine ⟨L, h1, fun x hx => h3.ge fun s hs => mem_Fx_iff_forall_apply_eq.1 (e.le hs).1 x hx, by rw [h2, e], fun x => ?_⟩
  rw [h2]
  exact Set.ext_iff.1 h3 x
theorem pi_eq_one_of_smul_eq_of_not_mk {W : S.X.ValuationRings} (w : IsPlaceTrivialOnConstants ℚ_[p] W) (m : ¬ S.IsMarkedPlaceAtVertex v W) {s : S.X.Au} (hs : s ∈ S.X.PointwiseFixingSubgroup (S.M v)) (e : s • W = W) : S.π v s = 1 :=
  (S.ker v ⟨s, hs⟩).2 fun _ _ _ _ h => h W w (fun b hb a ha k => m ⟨b, hb, a, ha, k⟩) _ e
theorem not_mk_of_mem_PP_compl {W : S.X.ValuationRings} (w : W ∈ S.X.PP S.t S.Bᶜ) : ¬ S.IsMarkedPlaceAtVertex v W := by
  rintro ⟨b, -, s, hs, rfl⟩
  exact w.2.2 (smul_mem_PP_of_mem_Fx_insert_Cs (fx_le_fx_insert_Cs_of_mem (S.curveCondition v).1 hs) (S.marking₂ b).1).2.2
end
theorem curve_group_map_of_inertiaGeneration : W0 → KummerCocyclesFixedFields → InertiaGeneration → LayerRepresentations := by
  intro _ km cg p _ _ hp
  refine ⟨0, fun Q _ _ _ _ _ g h S O x _ _ _ v N _ => ?_⟩
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_fg_fixedField_fx_eq_J S v km hp N.toOpenSubgroup
  have hJ : ∀ s, s ∈ S.X.PointwiseFixingSubgroup L ↔ s ∈ S.X.PointwiseFixingSubgroup (S.M v) ∧ S.π v s ∈ N := fun s => Set.ext_iff.1 h3 s
  refine ⟨L, h2, h3, h4, fun W u w m hu => ?_, fun n ρ f c r1 rm => ⟨⟨S.tr, S.fin.1, (fx_le_fx_insert_Cs_of_mem (h2 (S.curveCondition v).1)).trans (pointwiseFixer_antitone (Set.subset_insert _ _)), by simp [curveGroupMap_one, r1],
    fun s hs s' hs' => ?_, fun ε hε => ?_, fun W w s hs e => ?_⟩, fun W w m s hs e => pi_eq_one_of_smul_eq_of_not_mk S v w m hs e⟩⟩
  · obtain ⟨u', e, a1, a2, a3, -⟩ := ramificationIndex_eq_index_inertia cg hp (S.curveCondition v).1 S.tr (fg_of_gn (S.curveCondition v).2) h1 h2 w hu
    obtain rfl : e = 1 := a3.symm.trans (Subgroup.relIndex_eq_one.2 fun s hs => ⟨(hJ s).2 ⟨hs.1, by rw [pi_eq_one_of_smul_eq_of_not_mk S v w m hs.1 hs.2]; exact one_mem _⟩, hs.2⟩)
    rw [pow_one] at a2
    exact ⟨h2 hu.1, hu.2.1, a2 ▸ a1.2.2⟩
  · have a := (hJ s).1 hs
    have a' := (hJ s').1 hs'
    beta_reduce
    rw [← rm _ (N.isNormal'.conj_mem _ a.2 f) _ (N.isNormal'.conj_mem _ a'.2 f), S.mul v s a.1 s' a'.1]
    congr 1
    group
  · have c1 : ContinuousAt ρ 1 := c.continuousAt (N.toOpenSubgroup.isOpen.mem_nhds (one_mem N))
    have : ∀ᶠ a in nhds (1 : Q), a ∈ N ∧ ∀ i j, ‖(ρ a - 1) i j‖ < ε := by
      refine .and (N.toOpenSubgroup.isOpen.mem_nhds (one_mem N)) (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
      have : ContinuousAt (fun a => ‖(ρ a - 1) i j‖) 1 := (((continuous_apply_apply i j).continuousAt.comp c1).sub continuousAt_const).norm
      exact this.eventually_lt continuousAt_const (by simpa [r1] using hε)
    obtain ⟨U, hU, o, u1⟩ := mem_nhds_iff.1 this
    obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o u1
    obtain ⟨A, hA, k⟩ := gm_mem_J₂ S v K.toOpenSubgroup
    exact ⟨A, hA, fun s hs => ⟨(hJ s).2 ⟨(k s hs).1, (hU (hK (k s hs).2)).1⟩, fun i j => ((hU (hK (K.isNormal'.conj_mem _ (k s hs).2 f))).2 i j).le⟩⟩
  · have a := S.et v W w s hs e
    have b := pi_eq_one_of_smul_eq_of_not_mk S v w.1 (not_mk_of_mem_PP_compl S v w) a e
    exact ⟨(hJ s).2 ⟨a, b ▸ one_mem _⟩, by simp [b, r1]⟩
end ProPGrothendieck.PadicSimpsonCocycles
