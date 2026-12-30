import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.SemilinearMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Points
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (κ : E →* MulAut Q) (r : E → padicAbsGaloisGroup p) (S : Subgroup E)
theorem eventually_nhds_one_subgroup_iff (R : E → Prop) : (∀ᶠ e : S in 𝓝 1, e ∈ Set.univ → R e) ↔ ∀ᶠ e in 𝓝 (1 : E), e ∈ (S : Set E) → R e := by
  rw [nhds_subtype, eventually_comap]
  exact eventually_congr (.of_forall fun e => ⟨fun h m => h ⟨e, m⟩ rfl trivial, fun h a o _ => o ▸ h (o ▸ a.2)⟩)
theorem exists_openSubgroup_subgroup_iff [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] (R : E → Prop) :
    (∃ U : OpenSubgroup S, ∀ e ∈ U, e ∈ Set.univ → R e) ↔ ∃ U : OpenSubgroup E, ∀ e ∈ U, e ∈ (S : Set E) → R e := by
  refine ⟨fun ⟨U, h⟩ => ?_, fun ⟨U, h⟩ => ⟨U.comap S.subtype continuous_subtype_val, fun e m _ => h e m e.2⟩⟩
  obtain ⟨O, o, e⟩ := isOpen_induced_iff.1 U.isOpen
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o (e.ge U.toSubgroup.one_mem)
  exact ⟨N.toOpenSubgroup, fun a m s => h ⟨a, s⟩ (e.le (n m)) trivial⟩
theorem Wg_subtype_iff : HasWeightsZeroOneAlong p (κ.comp S.subtype ·) (fun e : S => r e) Set.univ ↔ HasWeightsZeroOneAlong p (κ ·) r S :=
  forall₃_congr fun O _ _ => iff_of_eq (congrArg (_ ∈ Submodule.span ℂ_[p] ·) (Set.ext fun ψ => and_congr_right' (and_congr_right' (exists_congr fun m => and_congr_right'
    (eventually_nhds_one_subgroup_iff S fun e => ∀ u v : O, (v : Q) = κ e u → ψ v = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ m * r e • ψ u)))))
theorem weightOne_comp_subtype_iff : W1 p (κ.comp S.subtype) (fun e : S => r e) Set.univ ↔ W1 p κ r S :=
  exists_congr fun ψ => and_congr_right' (and_congr_right' (eventually_nhds_one_subgroup_iff S fun e => ∀ u, ψ (κ e u) = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • ψ u))
omit [TopologicalSpace E] in
theorem Fc_subtype_iff (P : Set ℕ) (𝓘 : Set (Set Q)) : ActsAsOnCurve p (κ.comp S.subtype) (fun e : S => r e) Set.univ P 𝓘 ↔ ActsAsOnCurve p κ r S P 𝓘 :=
  exists_congr fun _ => and_congr_right' (iff_of_eq (congrArg _ (funext₂ fun _ _ => propext ⟨fun ⟨e, _, h⟩ => ⟨e, e.2, h⟩, fun ⟨e, m, h⟩ => ⟨⟨e, m⟩, trivial, h⟩⟩)))
variable [IsTopologicalGroup Q]
omit [TopologicalSpace E] [IsTopologicalGroup Q] in
theorem marksRaisedToCyclotomicPower_comp_subtype {n : ℕ} {x : Fin n → Q} (h : MarksRaisedToCyclotomicPower p κ r x) : MarksRaisedToCyclotomicPower p (κ.comp S.subtype) (fun e : S => r e) x := fun e => h e
omit [TopologicalSpace E] [IsTopologicalGroup Q] in
theorem Ma_codRestrict {n : ℕ} {x : Fin n → Q} {j : Q →* E} (hj : ∀ q, j q ∈ S) {Ω : Type} [Monoid Ω] {π : E → Ω → Ω} (h : ActsOnMarksAsRootsOfUnity x j π) : ActsOnMarksAsRootsOfUnity x (j.codRestrict S hj) fun e : S => π e :=
  fun e c => let ⟨f, y, a, b⟩ := h e c; ⟨f, y, Subtype.ext a, b⟩
omit [Fact p.Prime] in
theorem Np_of_codRestrict {n : ℕ} {x : Fin n → Q} {j : Q →* E} (hj : ∀ q, j q ∈ S) (h : NoFiniteProPOrbitOffMarks p x (j.codRestrict S hj)) : NoFiniteProPOrbitOffMarks p x j := fun y a b c U =>
  let ⟨e, m, o⟩ := h y a b c (U.comap S.subtype continuous_subtype_val); ⟨e, m, fun q ⟨z, u, v⟩ => o q ⟨z, u, Subtype.ext v⟩⟩
theorem Nc_of_codRestrict {n : ℕ} {x : Fin (n + 1) → Q} {j : Q →* E} (hj : ∀ q, j q ∈ S) (h : NoFiniteOrbitOffMarks x (j.codRestrict S hj)) : NoFiniteOrbitOffMarks x j := fun y a b U =>
  let ⟨e, m, o⟩ := h y a b (U.comap S.subtype continuous_subtype_val); ⟨e, m, fun q ⟨z, u, v⟩ => o q ⟨z, u, Subtype.ext v⟩⟩
variable {κ} in
theorem forall_openSubgroup_conj_notMem_iff_not_finiteOrbit {j : Q →* E} (i : Function.Injective j) (c : ∀ e q, j (κ e q) = e * j q * e⁻¹) (y : Q) :
    (∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, e * j y * e⁻¹ ∉ (ProcyclicUniformWeights.Cyc (q * y * q⁻¹)).map j) ↔ ¬ HasFiniteOrbitUnder κ Set.univ y := by
  simp only [HasFiniteOrbitUnder, ← c, Subgroup.mem_map_iff_mem i, Set.mem_univ, forall_const, not_exists, not_forall, exists_prop]
variable [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]
theorem Fo_subtype_iff (z : Q) : HasFiniteOrbitUnder (κ.comp S.subtype) Set.univ z ↔ HasFiniteOrbitUnder κ S z := exists_openSubgroup_subgroup_iff S fun e => ∃ q, κ e z ∈ ProcyclicUniformWeights.Cyc (q * z * q⁻¹)
variable {κ} in
theorem Nc_codRestrict_iff_no_finite_orbit {n : ℕ} {x : Fin (n + 1) → Q} {j : Q →* E} (hj : ∀ q, j q ∈ S) (i : Function.Injective j) (c : ∀ e q, j (κ e q) = e * j q * e⁻¹) :
    NoFiniteOrbitOffMarks x (j.codRestrict S hj) ↔ ∀ y, ProcyclicUniformWeights.MaxCyc y → y ∉ CuspedSurfaceGroupWeights.Cusp x → ¬ HasFiniteOrbitUnder κ S y :=
  forall₃_congr fun y _ _ => (forall_openSubgroup_conj_notMem_iff_not_finiteOrbit (κ := κ.comp S.subtype) (fun _ _ e => i (congrArg Subtype.val e)) (fun e q => Subtype.ext (c e q)) y).trans (not_congr (Fo_subtype_iff κ S y))
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem classFixedByOpenPart_comp_subtype_iff (N C : Subgroup Q) : ClassFixedByOpenPart (κ.comp S.subtype) Set.univ N C ↔ ClassFixedByOpenPart κ S N C := exists_openSubgroup_subgroup_iff S fun e => ∃ w ∈ N, LevelTreeComparison.cj w C = C.map (κ e).toMonoidHom
end
theorem isOpen_image_inter_of_isOpen_map {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] {f : G →* H} (c : Continuous f)
    {A : Subgroup G} (a : IsClosed (A : Set G)) (o : IsOpen (A.map f : Set H)) {U : Set G} (u : IsOpen U) : IsOpen (f '' (A ∩ U)) := by
  have := isCompact_iff_compactSpace.1 a.isCompact
  have : CompactSpace A := this
  have c' : Continuous (f.subgroupMap A) := (c.comp continuous_subtype_val).subtype_mk _
  convert o.isOpenMap_subtype_val _ ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (c'.isClosedMap.isQuotientMap c' (f.subgroupMap_surjective A))).isOpenMap _ (u.preimage continuous_subtype_val)) using 1
  ext y
  exact ⟨fun ⟨x, m, e⟩ => ⟨_, ⟨⟨x, m.1⟩, m.2, rfl⟩, e⟩, fun ⟨_, ⟨x, m, rfl⟩, e⟩ => ⟨x, ⟨x.2, m⟩, e⟩⟩
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : HigherBaseExtension Z) {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (π : E →* (W.Ω ≃ₐ[W.F] W.Ω))
def BxS (x : RationalPoints₂ (Qb p) W.t) : Subgroup E := ((W.De x).map W.π).comap π
omit [TopologicalSpace E] in
theorem coe_decompositionSubgroup_eq_preimage (x) : (BxS W π x : Set E) = DecompositionPreimage W π x := rfl
variable {W π} {ρ : (W.Ω ≃ₐ[W.F] W.Ω) →* padicAbsGaloisGroup p} {j : Q →* E} {κ : E →* MulAut Q} (u : IsUnramifiedOverBaseCovering W π ρ j κ) (x : RationalPoints₂ (Qb p) W.t)
include u
theorem continuous_constants_restriction : Continuous ρ := (W.con.1.isClosedMap.isQuotientMap W.con.1 W.con.2.1).continuous_iff.2 (Z.con.2.2.congr fun e => (DFunLike.congr_fun u.1 e).symm)
theorem proj_comp_incl_eq_one (q : Q) : π (j q) = 1 := u.2.2.2.2.2.1.ge ⟨q, rfl⟩
theorem incl_mem_decompositionSubgroup (q : Q) : j q ∈ BxS W π x := ⟨1, one_mem _, (map_one _).trans (proj_comp_incl_eq_one u q).symm⟩
theorem isClosed_decompositionSubgroup₃ : IsClosed (BxS W π x : Set E) := (W.con.1.isClosedMap _ (decompositionGroupConj_of_rationalPointProperties pts_holds₂ p Y Z W x).1.1).preimage u.2.2.2.1
theorem compactSpace_decompositionSubgroup [CompactSpace E] : CompactSpace (BxS W π x) := isCompact_iff_compactSpace.1 (isClosed_decompositionSubgroup₃ u x).isCompact
theorem localConverse_totallyDisconnectedSpace [CompactSpace Q] [TotallyDisconnectedSpace Q] [IsTopologicalGroup E] [T2Space E] : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.2.1
theorem isOpen_range_decompositionSubgroup : IsOpen (((ρ.comp π).comp (BxS W π x).subtype).range : Set (padicAbsGaloisGroup p)) := by
  obtain ⟨a, -, o, -⟩ := (decompositionGroupConj_of_rationalPointProperties pts_holds₂ p Y Z W x).1
  convert isOpen_image_inter_of_isOpen_map Z.con.2.2 a o (u.2.2.2.2.1.preimage W.con.1) using 1
  ext σ
  refine ⟨?_, fun ⟨g, ⟨m, e, h⟩, k⟩ => ⟨⟨e, g, m, h.symm⟩, (congrArg ρ h).trans ((DFunLike.congr_fun u.1 g).trans k)⟩⟩
  rintro ⟨⟨e, g, m, h⟩, rfl⟩
  exact ⟨g, ⟨m, e, h.symm⟩, (DFunLike.congr_fun u.1 g).symm.trans (congrArg ρ h)⟩
theorem action_incl_eq_conj (q : Q) : κ (j q) = MulAut.conj q := MulEquiv.ext fun y => u.2.2.1 (by rw [u.2.2.2.2.2.2.1]; simp)
theorem exists_action_eq_conj_of_restrict_eq_one (e : E) (m : e ∈ BxS W π x) (h : ρ (π e) = 1) : ∃ q, κ e = MulAut.conj q := by
  obtain ⟨q, k⟩ := u.2.2.2.2.2.2.2 x e m h
  rw [map_mul, action_incl_eq_conj u] at k
  exact ⟨q⁻¹, by rw [map_inv]; exact eq_inv_of_mul_eq_one_right k⟩
theorem apply_pointGroup_of_AA [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {T} (h : AA T) :
    T p Q (BxS W π x) (j.codRestrict _ (incl_mem_decompositionSubgroup u x)) (κ.comp (BxS W π x).subtype) fun e => (ρ ∘ π) e :=
  have := localConverse_totallyDisconnectedSpace u
  have := compactSpace_decompositionSubgroup u x
  h p Q _ _ _ ((ρ.comp π).comp (BxS W π x).subtype) Y.odd (u.2.1.subtype_mk _) (fun _ _ e => u.2.2.1 (congrArg Subtype.val e)) (((continuous_constants_restriction u).comp u.2.2.2.1).comp continuous_subtype_val)
    (isOpen_range_decompositionSubgroup u x) (MonoidHom.ext fun q => (congrArg ρ (proj_comp_incl_eq_one u q)).trans (map_one ρ)) (fun e q => Subtype.ext (u.2.2.2.2.2.2.1 e q)) fun e => exists_action_eq_conj_of_restrict_eq_one u x e e.2
theorem local_converse_at_point [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (h : ProfiniteCurveActionConsequence) {g n} {a b : Fin g → Q} {y : Fin n → Q}
    (pa : IsHyperbolicProfinitePresentation a b y) (ma : ActsOnMarksAsRootsOfUnity y j ((ρ ∘ π) ·)) (fc : ActsAsOnCurve p κ (ρ ∘ π) (DecompositionPreimage W π x) Set.univ (MarkInertiaGroups y)) : HasWeightsZeroOneAlong p (κ ·) (ρ ∘ π) (DecompositionPreimage W π x) ∧ W1 p κ (ρ ∘ π) (DecompositionPreimage W π x) ∧ NoFiniteProPOrbitOffMarks p y j :=
  let ⟨c, d, e⟩ := apply_pointGroup_of_AA u x h g n a b y pa (Ma_codRestrict (BxS W π x) (incl_mem_decompositionSubgroup u x) ma) ((Fc_subtype_iff κ (ρ ∘ π) (BxS W π x) _ _).2 fc)
  ⟨(Wg_subtype_iff κ (ρ ∘ π) (BxS W π x)).1 c, (weightOne_comp_subtype_iff κ (ρ ∘ π) (BxS W π x)).1 d, Np_of_codRestrict (BxS W π x) (incl_mem_decompositionSubgroup u x) e⟩
end
end ProPGrothendieck.MarkedSurfaceGroups
