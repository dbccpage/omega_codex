import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.OpenSubgroupType.FreeProfiniteGroup

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.OpenSubgroupType
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.CurveGroupType
noncomputable section

theorem exists_unique_coset_representatives {G : Type} [Group G] (V : Subgroup G) [Finite (G ⧸ V)] (M : ℕ) (hM : M = V.index) :
    ∃ tb : Fin M → G, ∀ f : G, ∃! b : Fin M, f * (tb b)⁻¹ ∈ V := by
  subst hM
  let e : (G ⧸ V) ≃ Fin V.index := Finite.equivFin _
  refine ⟨fun b => (e.symm b).out⁻¹, fun f => ?_⟩
  have k : ∀ b : Fin V.index, f * ((e.symm b).out⁻¹)⁻¹ ∈ V ↔ b = e (QuotientGroup.mk f⁻¹) := fun b => by
    rw [← e.symm_apply_eq, eq_comm, ← QuotientGroup.out_eq' (e.symm b), QuotientGroup.eq, QuotientGroup.out_eq']
    simp
  exact ⟨_, (k _).2 rfl, fun b hb => (k b).1 hb⟩

variable {Ft : Type} [Group Ft] [TopologicalSpace Ft] [IsTopologicalGroup Ft]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]

theorem cusp_list_comap_of_representatives (r : Ft →* F) (hr : Continuous r) (x : Fin 1 → Ft) (hx : r (x 0) = 1) (U : Subgroup F) {M : ℕ}
    (tb : Fin M → Ft) (h : ∀ f : Ft, ∃! b : Fin M, f * (tb b)⁻¹ ∈ U.comap r) :
    ListsCuspDoubleCosets x (U.comap r) (fun _ : Fin M => 0) tb := by
  intro c f
  obtain rfl : c = 0 := Subsingleton.elim c 0
  have hk : Cyc (x 0) ≤ r.ker := Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hx)
    (isClosed_singleton.preimage hr)
  obtain ⟨b, h1, h2⟩ := h f
  refine ⟨b, ⟨rfl, _, h1, 1, Subgroup.one_mem _, by simp⟩, ?_⟩
  rintro b' ⟨-, u, hu, z, hz, rfl⟩
  refine h2 b' ?_
  have : r z = 1 := hk hz
  have hu' : r u ∈ U := hu
  simpa [this] using hu'

omit [TopologicalSpace Ft] [IsTopologicalGroup Ft] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] in
theorem cusp_comap_eq_conj (r : Ft →* F) (x t : Ft) (hx : r x = 1) (U : Subgroup F) : cu (U.comap r) t x = t * x * t⁻¹ := by
  unfold cu
  rw [Subgroup.relIndex_eq_one.2 ((Subgroup.zpowers_le).2 (by simp [hx])), pow_one]

theorem kill_subgroupComap_of_conj_classes [CompactSpace Ft] (r : Ft →* F) (x : Ft) (hK : Kill (Set.range fun _ : Fin 1 => x) r) (U : Subgroup F)
    (hU : IsOpen (U : Set F)) (Z : Set (U.comap r)) (h1 : ∀ z ∈ Z, r z = 1)
    (h2 : ∀ f : Ft, ∃ z ∈ Z, ∃ u : U.comap r, f * x * f⁻¹ = u * z * (u : Ft)⁻¹) : Kill Z (r.subgroupComap U) := by
  have hV : IsOpen (U.comap r : Set Ft) := hU.preimage hK.1
  refine ⟨(hK.1.comp continuous_subtype_val).subtype_mk _, r.subgroupComap_surjective_of_surjective U hK.2.1,
    fun z hz => Subtype.ext (h1 z hz), fun P _ _ t t1 t2 f hf => ?_⟩
  let W : Subgroup Ft := t.ker.map (U.comap r).subtype
  have hW : IsOpen (W : Set Ft) := hV.isOpenMap_subtype_val _ (t1.isOpen_fiber 1)
  have : Finite (Ft ⧸ W) := Subgroup.quotient_finite_of_isOpen _ hW
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hN : IsOpen (W.normalCore : Set Ft) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (W.normalCore_isClosed (W.isClosed_of_isOpen hW))
  have : DiscreteTopology (Ft ⧸ W.normalCore) := QuotientGroup.discreteTopology hN
  have hπ : IsLocallyConstant (QuotientGroup.mk' W.normalCore) :=
    (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have hx : x ∈ W.normalCore := fun s => by
    obtain ⟨z, hz, u, e⟩ := h2 s
    refine ⟨u * z * u⁻¹, ?_, e.symm⟩
    simp [t2 z hz]
  have := hK.2.2.2 _ _ hπ (by rintro _ ⟨c, rfl⟩; exact (QuotientGroup.eq_one_iff x).2 hx) f (congrArg Subtype.val hf)
  obtain ⟨y, y1, y2⟩ := W.normalCore_le ((QuotientGroup.eq_one_iff (f : Ft)).1 this)
  obtain rfl : y = f := Subtype.ext y2
  exact y1

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.OpenSubgroupType
