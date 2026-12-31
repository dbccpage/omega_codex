import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.TowerMaps.PPowerRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem al_empty_iff_isAlgebraic (X : Fd) (x : X.Ω) : X.IsAlgebraicOverAdjoin ∅ x ↔ IsAlgebraic X.L x := by
  rw [Fd.IsAlgebraicOverAdjoin, Finset.coe_empty, adjoin_empty]
  exact ⟨fun h => h.restrictScalars X.L, fun h => h.tower_top _⟩
theorem top_has_open_image (X : Fd) : X.HasOpenImageInClosureGroup ∅ ⊤ := by
  classical
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have : IsGalois X.L X.kb := {}
  have : Algebra.EssFiniteType X.L X.F := essFiniteType_iff.2 X.fg
  have := finite_of_isAlgebraic_of_essFiniteType X.L (algebraicClosure X.L X.F) X.F
  let b := Module.finBasis X.L (algebraicClosure X.L X.F)
  refine ⟨Finset.univ.image fun i => (b i).1.1, fun x hx => ?_, fun σ _ h => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact (al_empty_iff_isAlgebraic X _).2 (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 (b i).2))
  have e : σ.toLinearMap ∘ₗ (X.F.val.comp (algebraicClosure X.L X.F).val).toLinearMap = (X.F.val.comp (algebraicClosure X.L X.F).val).toLinearMap :=
    b.ext fun i => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨g, hg⟩ := HyperbolicCurves.n4_gal (restrictRestrictAlgEquivMapHom X.L X.kb X.F X.Ω).range (isCompact_range (FinitelyGeneratedFields.gh_cont X.kb X.F)).isClosed (σ.restrictNormal X.kb) fun z hz => by
    obtain ⟨y, hy⟩ : z.1 ∈ (⊥ : IntermediateField X.F X.Ω) := (InfiniteGalois.mem_bot_iff_fixed _).2 fun φ =>
      (restrictRestrictAlgEquivMapHom_apply X.kb X.F φ z).symm.trans (congrArg Subtype.val (hz _ ⟨φ, rfl⟩))
    have hy' : y.1 = z.1 := hy
    refine Subtype.ext ((σ.restrictNormal_commutes X.kb z).trans ?_)
    have := LinearMap.congr_fun e ⟨y, mem_algebraicClosure_iff.2 (isAlgebraic_iff.2 (hy' ▸ mem_algebraicClosure_iff.1 z.2))⟩
    exact (congrArg σ hy'.symm).trans (Eq.trans this hy')
  refine ⟨g, trivial, fun x hx => ?_⟩
  let z : X.kb := ⟨x, mem_algebraicClosure_iff.2 ((al_empty_iff_isAlgebraic X x).1 hx)⟩
  exact (restrictRestrictAlgEquivMapHom_apply X.kb X.F g z).symm.trans (hg ▸ σ.restrictNormal_commutes X.kb z)
theorem haveTowerConstantFields_symm {p n : ℕ} [Fact p.Prime] {X Y : Fd} (h : HaveTowerConstantFields p n X Y) : HaveTowerConstantFields p n Y X :=
  ⟨h.2.1, h.1, h.2.2.imp And.symm fun u => ⟨u.2.1, u.1, u.2.2.2, u.2.2.1⟩⟩
theorem exists_vv_empty (ex : ValuationRefinementAndExistence) (X : Fd) : ∃ V j, ∃ t : Fin j → X.Ω, X.IsTranscendenceBasisValuation ∅ V t := by
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 X.tr).transcendental
  obtain ⟨U, V, h⟩ := ex.2 X x.1 fun u => hx (isAlgebraic_iff.2 u)
  obtain ⟨W, j, t, -, u⟩ := ex.1 X U V _ _ h ∅ (Finset.empty_subset _)
  exact ⟨W, j, t, u⟩
theorem map_mem_geometric_of_dim_le (kn : NormalSubgroupsOfOpenImage) (vd : InertiaMapsToGeometricGroup) (bi : GenericFibreGroupsFiniteIndex) (bk : GenericFibreGroupImage) {p n : ℕ} [Fact p.Prime] {X Y : Fd} (α : X.G ≃ₜ* Y.G) (h : HaveTowerConstantFields p n X Y) (d : Y.d ≤ X.d) : ∀ g ∈ Ge X.F, α g ∈ Ge Y.F := by
  classical
  let N := (Ge Y.F).comap α.toMulEquiv.toMonoidHom
  have : Finite (Ge X.F ⧸ N.subgroupOf (Ge X.F)) := Subgroup.index_ne_zero_iff_finite.1 (bi X N (bk p n X Y α h fun V j t u => (vd p n X Y α h d V j t u).2))
  have := Fintype.ofFinite (Ge X.F ⧸ N.subgroupOf (Ge X.F))
  have n1 := Ge_normal₃ X.F
  have n2 := Ge_normal₃ Y.F
  by_contra o
  obtain ⟨a, b⟩ := ((kn p n Y ⊤ ((Ge X.F).comap α.symm.toMulEquiv.toMonoidHom) ⟨h.2.1, h.2.2.imp And.right fun u => u.2.1⟩ isClosed_univ (top_has_open_image Y)).2 le_top ((isClosed_Ge X.F).preimage α.symm.continuous) inferInstance
    fun l => o fun g m => l (show α.symm (α g) ∈ Ge X.F by simpa using m)).2 (Finset.univ.image fun c : Ge X.F ⧸ N.subgroupOf (Ge X.F) => α c.out.1) (fun y m => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 m
      show α.symm (α _) ∈ Ge X.F
      simp) fun y m => Subgroup.le_topologicalClosure _ (by
      obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf (Ge X.F)) ⟨α.symm y, m⟩
      have e' : y = α (Quotient.out (QuotientGroup.mk (s := N.subgroupOf (Ge X.F)) ⟨α.symm y, m⟩)).1 * (α u.1.1)⁻¹ := by rw [e]; simp
      rw [e']
      exact mul_mem (Subgroup.mem_sup_right (Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))))) (Subgroup.mem_sup_left (inv_mem u.2)))
  exact h.2.2.elim (fun u => a u.2) fun u => u.2.2.2 b
theorem statement_of_hypotheses (ex : ValuationRefinementAndExistence) (kn : NormalSubgroupsOfOpenImage) (vd : InertiaMapsToGeometricGroup) (bi : GenericFibreGroupsFiniteIndex) (bk : GenericFibreGroupImage) : DK := by
  intro p n _ X Y α h
  have e : X.d = Y.d := by
    obtain ⟨V, j, t, u⟩ := exists_vv_empty ex X
    obtain ⟨W, k, s, w⟩ := exists_vv_empty ex Y
    exact (le_total Y.d X.d).elim (fun d => (vd p n X Y α h d V j t u).1) fun d => (vd p n Y X α.symm (haveTowerConstantFields_symm h) d W k s w).1.symm
  exact ⟨fun g => ⟨fun m => by simpa using map_mem_geometric_of_dim_le kn vd bi bk α.symm (haveTowerConstantFields_symm h) e.le _ m, map_mem_geometric_of_dim_le kn vd bi bk α h e.ge g⟩, e⟩
end ProPGrothendieck.Birational₂
