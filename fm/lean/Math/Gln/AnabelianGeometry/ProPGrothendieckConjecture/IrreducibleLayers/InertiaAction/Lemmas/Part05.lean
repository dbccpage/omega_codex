import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.FaithfulQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.RestrictScalarsAutomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointTransitivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.RescaledMark
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Torsion.OpenSubgroupShape
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.FiniteExtensionRestriction

noncomputable section
namespace ProPGrothendieck.IR.J2
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.CuspidalExtension Multiplicative
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension mem_nhds_one_iff_exists_finset_fixing fg_st)
open AbsoluteGrothendieck.L0 (Qb)
theorem fg_of (bk : MarkedExtensions₂.UnramifiedCharacters₃) (gf : MarkedExtensions₂.SmallActionsFinitelyGenerated) : ProPGrothendieck.IR.J2.FaithfulQuotientFinitelyGenerated := by
  intro p hp Y Z W X m ⟨mc, ms, mk, ⟨φ, hφ⟩, _⟩ _ fo
  classical
  have kc : IsClosed (Z.pr.ker : Set Z.E) := isClosed_singleton.preimage Z.con.2.2
  have hG : X.IsGeometricSubgroup (GeometricImageCharacterKernel Z X m) := ⟨have := Z.pr.normal_ker.map m ms; inferInstance, (kc.isCompact.image mc).isClosed.inter (isClosed_singleton.preimage (X.ct.comp X.M.π.continuous)),
    φ.surjective.forall.2 fun q => ⟨⟨_, (Z.inn 1 q).2, hφ q⟩, (congrArg X.χ (Mx_proj_comp_j _ _)).trans (map_one _)⟩, fun d h => h.2⟩
  have eD : ((GeometricImageCharacterKernel Z X m).map X.M.π.toMonoidHom).comap X.M.π.toMonoidHom = GeometricImageCharacterKernel Z X m := Subgroup.comap_map_eq_self fun e h => by
    obtain ⟨q, rfl⟩ := (X.M.ex e).1 h
    exact hG.2.2.1 q
  refine ⟨hG, eD ▸ gf p _ _ X _ (eD.symm ▸ hG) fun V => ?_⟩
  obtain ⟨ρ, ρc, hρ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift W.π (X.M.π.toMonoidHom.comp m) W.con.1 W.con.2.1 (X.M.π.continuous.comp mc) fun e h => by
    obtain ⟨q, rfl⟩ := W.con.2.2.le h
    exact (congrArg X.M.π (hφ q)).trans (Mx_proj_comp_j _ _)
  obtain ⟨O, hO, hV⟩ := isOpen_induced_iff.1 V.isOpen
  have h1 : (1 : X.B) ∈ O := hV.ge V.one_mem
  obtain ⟨T, hT⟩ := (mem_nhds_one_iff_exists_finset_fixing _).1 (((hO.inter ((OrbifoldSurfaceGroup.to_op (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)).isClosed.isOpen_compl.preimage
    ((Units.continuous_val.comp X.ct).sub (continuous_const (y := 1))))).preimage ρc).mem_nhds (x := 1) (by simpa using h1))
  let M : IntermediateField (Qb p) W.Ω := IntermediateField.adjoin _ ((Finset.univ.image W.t ∪ W.S ∪ T : Finset W.Ω) : Set W.Ω)
  have hM : ∀ a, a ∈ Set.range W.t ∨ a ∈ W.S ∨ a ∈ T → a ∈ M := fun a h => IntermediateField.subset_adjoin _ _ (by simpa using h)
  have hF : ∀ x, algebraMap W.F W.Ω x ∈ M := fun x => (Subfield.closure_le (t := M.toSubfield)).2 (by
    rintro _ ((h | h) | ⟨c, rfl⟩)
    exacts [hM _ (.inl h), hM _ (.inr (.inl h)), M.algebraMap_mem _]) (W.gen.le ⟨x, rfl⟩)
  let _ : Algebra W.F M := ((algebraMap W.F W.Ω).codRestrict M hF).toAlgebra
  have : IsScalarTower W.F M W.Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic M W.Ω := .tower_top (K := W.F) M
  let r : (W.Ω ≃ₐ[M] W.Ω) →* (W.Ω ≃ₐ[W.F] W.Ω) := AlgEquiv.restrictScalarsHom W.F
  have rc : Continuous r := continuous_of_continuousAt_one _ fun N hN => by
    rw [map_one] at hN
    obtain ⟨T, hT⟩ := (mem_nhds_one_iff_exists_finset_fixing N).1 hN
    exact (mem_nhds_one_iff_exists_finset_fixing _).2 ⟨T, fun s hs => hT _ hs⟩
  have rT : ∀ s, ∀ t ∈ T, r s t = t := fun s t h => s.commutes ⟨t, hM t (.inr (.inr h))⟩
  have lf : ∀ s, ∃ e, W.π e = r s ∧ Z.pr e = 1 := fun s => (W.con.2.1 (r s)).imp fun e h => ⟨h, AlgEquiv.ext fun c => (algebraMap (Qb p) W.Ω).injective
    ((W.pr e c).symm.trans ((DFunLike.congr_fun h _).trans (s.commutes ⟨_, M.algebraMap_mem c⟩)))⟩
  let K := (GeometricImageCharacterKernel Z X m).comap m ⊓ Z.pr.ker
  have : CompactSpace K := isCompact_iff_compactSpace.1 ((hG.2.1.preimage mc).inter kc).isCompact
  have : CompactSpace ((GeometricImageCharacterKernel Z X m).map X.M.π.toMonoidHom) := isCompact_iff_compactSpace.1 (hG.2.1.isCompact.image X.M.π.continuous)
  let ψ : K →* (GeometricImageCharacterKernel Z X m).map X.M.π.toMonoidHom := ((X.M.π.toMonoidHom.comp m).comp K.subtype).codRestrict _ fun e => ⟨_, e.2.1, rfl⟩
  have ψo : IsOpenMap ψ := ψ.isOpenMap_of_sigmaCompact (by rintro ⟨_, _, h, rfl⟩; obtain ⟨e, a, rfl⟩ := h.1; exact ⟨⟨e, h, a⟩, rfl⟩)
    (((X.M.π.continuous.comp mc).comp continuous_subtype_val).subtype_mk _)
  let f : (W.Ω ≃ₐ[M] W.Ω) →* (GeometricImageCharacterKernel Z X m).map X.M.π.toMonoidHom := (ρ.comp r).codRestrict _ fun s => by
    obtain ⟨e, a, b⟩ := lf s
    have k := (hT _ (rT s)).2
    rw [← a, hρ] at k
    exact ⟨m e, ⟨⟨e, b, rfl⟩, OrbifoldSurfaceGroup.padicUnit_eq_one_of_isOfFinOrder Y.odd _ (fo e b) (not_not.1 k)⟩, (hρ e).symm.trans (congrArg ρ a)⟩
  have fc : Continuous f := (ρc.comp rc).subtype_mk _
  have op : IsOpen (f.range : Set ((GeometricImageCharacterKernel Z X m).map X.M.π.toMonoidHom)) := by
    refine Subgroup.isOpen_of_mem_nhds (g := ψ 1) _ (Filter.mem_of_superset (ψo.image_mem_nhds (((isOpen_biInter_finset (s := T) fun t _ => fg_st (L := W.F) t).preimage
      (W.con.1.comp continuous_subtype_val)).mem_nhds (by simp))) ?_)
    rintro _ ⟨e, h, rfl⟩
    have hx : ∀ y ∈ M, W.π e y = y := fun y hy => by
      induction hy using IntermediateField.adjoin_induction with
      | mem y hy =>
        rcases Finset.mem_union.1 hy with hy | hy
        · obtain ⟨x, rfl⟩ := W.gen.ge (Subfield.subset_closure (.inl (show y ∈ Set.range W.t ∪ W.S by simpa using hy)))
          exact (W.π e).commutes x
        · exact Set.mem_iInter₂.1 h y hy
      | algebraMap c => rw [W.pr, show Z.pr e = 1 from e.2.2]; rfl
      | add y z _ _ a b => rw [map_add, a, b]
      | inv y _ a => rw [map_inv₀, a]
      | mul y z _ _ a b => rw [map_mul, a, b]
    exact ⟨{ (W.π e).toRingEquiv with commutes' := fun y => hx y y.2 }, Subtype.ext (hρ e)⟩
  refine ⟨⟨f.range, op⟩, by rintro _ ⟨s, rfl⟩; exact hV.le (hT _ (rT s)).1, ?_⟩
  have fin := bk p (Qb p) W.Ω M (Finset.univ.image W.t) (CoordinateIntegralClosure (Qb p) W.t).toSubring (Nat.cast_ne_zero.2 hp.out.ne_zero) ⟨_, rfl⟩ (fun a h => hM a (.inl (by simpa using h))) fun z => by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl
  refine Set.Finite.of_injOn (f := fun l : f.range →* Multiplicative (ZMod p) => l.comp f.rangeRestrict) ?_
    (fun l _ l' _ h => (MonoidHom.cancel_right f.rangeRestrict_surjective).1 h) fin
  refine fun l hl => ⟨hl.1.comp_continuous (fc.subtype_mk _), fun n hn s hs => ?_⟩
  obtain ⟨x, hx⟩ := exists_px_ker_eq_of_isMaximal (k := Qb p) (t := W.t) n (hm := hn)
  obtain ⟨e, a, b⟩ := lf s
  obtain ⟨q, hq⟩ := W.unr x e ((W.de x e).2 fun y z h => by
    have := (hx _).1 (hs y z (h.trans (DFunLike.congr_fun a _)))
    rw [b]
    exact sub_eq_zero.1 ((map_sub x z y).symm.trans this)) b
  have k : m (e * (Z.j q)⁻¹) = 1 := mk.ge ⟨MulEquiv.ext fun y => Z.con.2.1 (by
    have := (Z.inn e (q⁻¹ * y * q)).1
    rw [hq] at this
    rw [(Z.inn _ y).1]
    simpa [mul_assoc] using this.symm), by simp [b, (Z.inn 1 q).2]⟩
  rw [map_mul, map_inv, mul_inv_eq_one, hφ] at k
  refine hl.2 _ 1 ((map_one _).trans ?_) (map_one _)
  exact ((congrArg ρ a).symm.trans ((hρ e).trans ((congrArg X.M.π k).trans (Mx_proj_comp_j _ _)))).symm
end ProPGrothendieck.IR.J2
