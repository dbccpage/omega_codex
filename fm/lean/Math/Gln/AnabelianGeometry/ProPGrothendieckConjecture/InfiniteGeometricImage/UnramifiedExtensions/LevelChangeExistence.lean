import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.Fibres
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.Inertia

noncomputable section
namespace ProPGrothendieck.SO.W
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR
theorem relIndex_map_subgroupOf_ne_zero {E X : Type} [Group E] [Group X] (f : E →* X) (Γ R : Subgroup E) [R.FiniteIndex] : ((Γ.subgroupOf R).map (f.comp R.subtype)).relIndex (Γ.map f) ≠ 0 := by
  rw [← Subgroup.map_map, Subgroup.subgroupOf_map_subtype, ← Subgroup.relIndex_comap]
  exact ne_zero_of_dvd_ne_zero (by rw [Subgroup.inf_relIndex_left]; exact (R.subgroupOf Γ).index_ne_zero_of_finite) (Subgroup.relIndex_dvd_of_le_left Γ (Subgroup.le_comap_map f _))
theorem kl_ex {p : ℕ} [Fact p.Prime] {Q E K k : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [Field K] [Field k] [Algebra K k] {A : Finset k} [Algebra.IsAlgebraic (adjoin K (A : Set k)) k] {j : Q →* E} {π : E →* (k ≃ₐ[adjoin K (A : Set k)] k)} {κ : E →* MulAut Q} {Γ} (cj : Continuous j)
    (ij : Function.Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹) (ov : S.HasOpenGeometricImage A π Γ) (kπ : π.ker ⊓ Γ = j.range) (ie : ∀ d ∈ Γ, S.IsInertiaAtClosedPoint A (π d) → κ d ∈ MulAut.conj.range) (hp : p ≠ 2) {P 𝓘} (hP : p ∈ P) (rf : IsHyperbolicCurveGroup p P 𝓘) (kp : TowerLevels₃.IsStableUnderAction κ (⋃₀ 𝓘))
    (l : ProPLevel p (⋃₀ 𝓘)) (α : E →* MulAut l.Y.Q) (cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup) (a : ∀ e c, l.In (κ e) c ↔ c = α e) (f : MulAut.conj.range.relIndex (Γ.map α) = 0) : ∃ (R : OpenSubgroup E) (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G)
      (_ : T2Space G) (m : R.toSubgroup →* G) (j1 : l.Y.Q →* G) (κ1 : G →* MulAut l.Y.Q) (Γ1 : Subgroup G), IsOpenQuotientMap m ∧ (∃ π1, Continuous j1 ∧ Function.Injective j1 ∧ (∀ e q, j1 (κ1 e q) = e * j1 q * e⁻¹) ∧ S.HasOpenGeometricImage (K := K) A π1 Γ1 ∧
        π1.ker ⊓ Γ1 = j1.range ∧ ∀ d ∈ Γ1, S.IsInertiaAtClosedPoint A (π1 d) → κ1 d ∈ MulAut.conj.range) ∧ MulAut.conj.range.relIndex (Γ1.map κ1) = 0 ∧ (∀ e, κ1 (m e) = α e) ∧ Γ1 = (Γ.subgroupOf R.toSubgroup).map m := by
  obtain ⟨tg, zc⟩ : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q) ∧ ∀ d : Q, (∀ v, d * v = v * d) → d = 1 := by
    obtain ⟨Ω₀, _, _, _, M, C, h, mc⟩ := rf
    obtain ⟨-, _, _, _, _, T₀, -, ty, -⟩ := exists_tower_placeStabilizers_eq (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp hP ⟨.id _⟩ ⟨Ω₀, _, _, ‹_›, M, C, Algebra.ofId _ _, h, mc, fun _ _ _ _ => False.elim⟩
    exact tg_top_and_center_trivial_of_ty ty
  obtain ⟨cπ, oπ, cΓ, nΓ, ge, ix⟩ := ov
  have ck : ∀ e, Continuous (κ e) := fun e => (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding cj ij hκ).comp (.prodMk_right e)
  have ko : TowerLevels₃.IsStableUnderAction κ l.O := fun e => cr.2 _ (ck e)
  obtain ⟨N, n1, n2, n3⟩ := exists_characteristic_openNormal_central_le tg zc l.O
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  obtain ⟨R, hR⟩ := exists_openSubgroup_inner_mod j κ kj (fun x => (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (Continuous.congr (by fun_prop) fun e => (hκ e x).symm)) N (fun e => n3 _ (ck e)) l.O.toSubgroup
  have jR : ∀ q, j q ∈ R ↔ q ∈ l.O := fun q => (hR _).trans ⟨fun ⟨o, a, b⟩ => by
    have := n1 (q⁻¹ * o) fun x => show _ ∈ N.toOpenSubgroup by simpa [kj, mul_assoc] using N.isNormal'.conj_mem _ (b x) q⁻¹
    show _ ∈ l.O.toOpenSubgroup
    simpa using l.O.mul_mem a (l.O.inv_mem this), fun a => ⟨q, a, fun x => by simp [kj]⟩⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  let j' : l.O.toSubgroup →* R.toSubgroup := (j.comp l.O.toSubgroup.subtype).codRestrict _ fun u => (jR _).2 u.2
  have cj' : Continuous j' := (cj.comp continuous_subtype_val).subtype_mk _
  let Z := l.q.ker.map j'
  have : Z.Normal := ⟨by
    rintro _ ⟨u, hu, rfl⟩ e
    exact ⟨_, level_map_eq_one_of_level_eq_one l l (κ e).toMonoidHom (ck e) (kp e) (ko e) u hu, Subtype.ext (hκ _ _)⟩⟩
  have : IsClosed (Z : Set R.toSubgroup) := ((isClosed_singleton.preimage l.con).isCompact.image cj').isClosed
  let m := QuotientGroup.mk' Z
  have cm' : Continuous m := continuous_quotient_mk'
  obtain ⟨j1, h1⟩ : ∃ j1 : l.Y.Q →* R.toSubgroup ⧸ Z, ∀ u, j1 (l.q u) = m (j' u) :=
    ⟨l.q.liftOfSurjective l.sur ⟨m.comp j', fun u hu => (QuotientGroup.eq_one_iff _).2 ⟨u, hu, rfl⟩⟩, fun u => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u⟩
  have pj : ∀ q, π (j q) = 1 := fun q => (kπ.ge ⟨q, rfl⟩).1
  let π1 : R.toSubgroup ⧸ Z →* _ := QuotientGroup.lift Z (π.comp R.toSubgroup.subtype) (by rintro _ ⟨u, -, rfl⟩; exact pj _)
  have i1 : Function.Injective j1 := (injective_iff_map_eq_one _).2 fun y hy => by
    obtain ⟨u, rfl⟩ := l.sur y
    obtain ⟨v, a, b⟩ := (QuotientGroup.eq_one_iff _).1 ((h1 u).symm.trans hy)
    exact (Subtype.ext (ij (congrArg Subtype.val b)) : v = u) ▸ a
  have ms := QuotientGroup.mk'_surjective Z
  have k1 : π1.ker ⊓ (Γ.subgroupOf R.toSubgroup).map m = j1.range := le_antisymm (by
      rintro _ ⟨hy, e, o, rfl⟩
      obtain ⟨q, a⟩ := kπ.le ⟨hy, o⟩
      exact ⟨l.q ⟨q, (jR q).1 (a ▸ e.2)⟩, (h1 _).trans (congrArg m (Subtype.ext a))⟩) (by
    rintro _ ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := l.sur y
    rw [h1]; exact ⟨pj _, _, (kπ.ge ⟨u, rfl⟩).2, rfl⟩)
  have n4 := (nΓ.subgroupOf R.toSubgroup).map m ms
  have : j1.range.Normal := k1 ▸ inferInstance
  let φ := MonoidHom.ofInjective i1
  obtain ⟨κ1, h2⟩ : ∃ κ1 : R.toSubgroup ⧸ Z →* MulAut l.Y.Q, ∀ e q, j1 (κ1 e q) = e * j1 q * e⁻¹ :=
    ⟨(MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))⟩
  have inn : ∀ e : R.toSubgroup, l.In (κ e) (κ1 (m e)) := fun e u v hv => i1 (by
    rw [h2, h1, h1, ← map_inv, ← map_mul, ← map_mul]; exact congrArg m (Subtype.ext ((congrArg j hv).trans (hκ _ _))))
  have o1 : IsOpen (π1.range : Set (k ≃ₐ[adjoin K (A : Set k)] k)) := by
    have := Subgroup.finiteIndex_of_finite_quotient (H := R.toSubgroup)
    have : (R.toSubgroup.map π.rangeRestrict).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero this.1 (Subgroup.index_map_dvd _ π.rangeRestrict_surjective)⟩
    convert oπ.isOpenMap_subtype_val _ (Subgroup.isOpen_of_isClosed_of_finiteIndex (R.toSubgroup.map π.rangeRestrict) (R.isClosed.isCompact.image (cπ.subtype_mk _)).isClosed) using 1
    ext s
    exact ⟨fun ⟨y, a⟩ => by obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z y; exact ⟨_, ⟨e, e.2, rfl⟩, a⟩, by rintro ⟨_, ⟨e, a, rfl⟩, rfl⟩; exact ⟨m ⟨e, a⟩, rfl⟩⟩
  have := Subgroup.finiteIndex_of_finite_quotient (H := R.toSubgroup)
  have km : ∀ e, κ1 (m e) = α e := fun e => DFunLike.coe_injective ((a _ _).1 (inn e))
  refine ⟨R, R.toSubgroup ⧸ Z, _, _, inferInstance, inferInstance, inferInstance, m, j1, κ1, _, QuotientGroup.isOpenQuotientMap_mk, ⟨π1, (l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2 ((cm'.comp cj').congr fun u => (h1 u).symm), i1, h2,
    ⟨(QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 (cπ.comp continuous_subtype_val), o1, cm'.isClosedMap _ (cΓ.preimage continuous_subtype_val), n4, by rintro _ ⟨_, ⟨e, o, rfl⟩, rfl⟩; exact ge ⟨e, o, rfl⟩,
      Subgroup.map_map _ π1 m ▸ Subgroup.relIndex_ne_zero_trans (relIndex_map_subgroupOf_ne_zero π Γ R.toSubgroup) ix⟩, k1, ?_⟩, by_contra fun o => Subgroup.relIndex_ne_zero_trans o (by
        rw [Subgroup.map_map, show κ1.comp m = α.comp R.toSubgroup.subtype from MonoidHom.ext km]; exact relIndex_map_subgroupOf_ne_zero α Γ _) f, km, rfl⟩
  rintro _ ⟨e, o, rfl⟩ i
  obtain ⟨q, w⟩ := ie e o i
  have v := (jR q).1 ((hR _).2 (by rw [kj, w]; exact (hR _).1 e.2))
  exact ⟨l.q ⟨q, v⟩, MulEquiv.ext (l.sur.forall.2 fun u => Eq.trans (by simp) (inn e u ((⟨q, v⟩ : l.O.toSubgroup) * u * (⟨q, v⟩ : l.O.toSubgroup)⁻¹) (DFunLike.congr_fun w u.1 :)))⟩
end ProPGrothendieck.SO.W
